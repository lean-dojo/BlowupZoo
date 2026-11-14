import Lean

/-!
# Book node exporter

The Lean half of the book's data pipeline; `tooling/export_atlas.py` is the Python half. It runs against the already
built tree, from the repository root, with

```
lake env lean --run <book>/tooling/ExportNodes.lean export <modules.txt> <phases.json> <out.json>
lake env lean --run <book>/tooling/ExportNodes.lean resolve <modules.txt> <names.txt> <out.json>
```

`modules.txt` lists the modules to import, one per line (`tooling/export_atlas.py` writes every
built module under `BoussinesqBlowup`, `EulerBlowup`, `AffineCore`, `Core`, `NavierStokes` and
`Euler`; `ComparatorChallenges` is left out because its reference statements reuse the solutions'
names).

`export` reads the curated node list, resolves every listed constant in the imported environment,
and writes one JSON record per constant: kind, pretty-printed signature, docstring, module,
declaration range, transitive axioms, and the project constants its type and value use directly.
The record's `file` is the module path; `export_atlas.py` turns it into the path in the checkout.
Next to `<out.json>`, `<out.json>.graph` lists
every project constant with its direct project uses. A name that does not resolve fails the export.

`resolve` is the cheap check behind `tooling/collect_links.py`: it reports which of the given
names exist, and for each missing name the constants whose last components match it.

`export_atlas.py` computes the dependencies between nodes from the graph, as in the Conway
refinement blueprint: from a node's direct uses it walks through unselected constants and stops at
selected ones. Only project constants (declared in a module under one of the six libraries,
whatever their namespace) are listed, because Mathlib and LeanPDE cannot reference project constants
and so cannot lead to a selected node.
-/

open Lean Meta

namespace SiteExport

/-- One curated node as written in `phases.json`. -/
structure NodeSpec where
  name : String
  phase : String
  title : Option String
  deriving Repr

/-- The parsed `phases.json`: modules to import and the flattened node list. -/
structure Spec where
  imports : Array Name
  nodes : Array NodeSpec

/-- Parse `phases.json`. Node entries may be bare strings or objects with `name` and optional
`title`. -/
def parseSpec (text : String) : Except String Spec := do
  let json ← Json.parse text
  let imports ← match json.getObjVal? "imports" with
    | .ok arr => do
        let items ← arr.getArr?
        items.mapM fun item => do return String.toName (← item.getStr?)
    | .error _ => pure #[]
  let phases ← (← json.getObjVal? "phases").getArr?
  let mut nodes : Array NodeSpec := #[]
  for phase in phases do
    let id ← (← phase.getObjVal? "id").getStr?
    let entries ← (← phase.getObjVal? "nodes").getArr?
    for entry in entries do
      match entry with
      | .str name =>
          nodes := nodes.push { name, phase := id, title := none }
      | .obj _ =>
          let name ← (← entry.getObjVal? "name").getStr?
          let title := match entry.getObjVal? "title" with
            | .ok t => t.getStr?.toOption
            | .error _ => none
          nodes := nodes.push { name, phase := id, title }
      | _ => throw s!"phase {id}: node entries must be strings or objects"
  return { imports, nodes }

/-- The project's top-level module roots. -/
def projectRoots : List Name :=
  [`BoussinesqBlowup, `EulerBlowup, `AffineCore, `Core, `NavierStokes, `Euler]

/-- Whether `c` is declared in one of the imported project modules. Constants outside the
project cannot depend on project constants, so the dependency walk never enters them. -/
def inProject (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx =>
      match env.header.moduleNames[idx.toNat]? with
      | some m => projectRoots.any (·.isPrefixOf m)
      | none => false
  | none => false

/-- Module that declares `c`, when it is an imported constant. -/
def moduleOf (env : Environment) (c : Name) : Option Name :=
  match env.getModuleIdxFor? c with
  | some idx => env.header.moduleNames[idx.toNat]?
  | none => none

/-- Constants used by the type of a declaration. -/
def typeUses (ci : ConstantInfo) : NameSet :=
  ci.type.getUsedConstantsAsSet

/-- Constants used by the value of a declaration, including theorem proofs, plus the constructors
of an inductive type (so that a structure depends on the types of its fields). -/
def valueUses (ci : ConstantInfo) : NameSet :=
  match ci.value? (allowOpaque := true) with
  | some v => v.getUsedConstantsAsSet
  | none =>
    match ci with
    | .inductInfo val => NameSet.ofList val.ctors
    | _ => {}

/-- For every module index, whether the module belongs to the project. -/
def projectModuleMask (env : Environment) : Array Bool :=
  env.header.moduleNames.map fun m => projectRoots.any (·.isPrefixOf m)

/-- Whether `c` is a project constant, using the precomputed module mask. -/
def inProjectMask (env : Environment) (mask : Array Bool) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx => mask[idx.toNat]?.getD false
  | none => false

/-- The project constants among `uses`, sorted. -/
def projectOnly (env : Environment) (mask : Array Bool) (uses : NameSet) : Array Name :=
  (uses.toArray.filter (inProjectMask env mask ·)).qsort Name.lt

/-- One line of the graph dump: the constant, a tab, and its direct project uses. -/
def graphLine (env : Environment) (mask : Array Bool) (c : Name) (ci : ConstantInfo) : String :=
  let uses := projectOnly env mask ((typeUses ci).union (valueUses ci))
  uses.foldl (init := c.toString ++ "\t") fun acc d => acc ++ d.toString ++ " "

/--
Write the project's constant graph, one constant per line, for `tooling/export_atlas.py`, which
computes the dependencies between selected nodes from it. Walking 77k proof terms in the
interpreter took over twenty minutes, so the Lean side only collects direct uses, and does it in
parallel chunks.
-/
def writeGraph (env : Environment) (path : String) : IO Nat := do
  let mask := projectModuleMask env
  let consts : Array (Name × ConstantInfo) := env.constants.map₁.fold (init := #[]) fun acc n ci =>
    if inProjectMask env mask n then acc.push (n, ci) else acc
  let chunks := 96
  let size := (consts.size + chunks - 1) / chunks
  let tasks := (List.range chunks).map fun i =>
    Task.spawn fun _ =>
      (consts.extract (i * size) ((i + 1) * size)).foldl (init := "") fun acc (n, ci) =>
        acc ++ graphLine env mask n ci ++ "\n"
  let h ← IO.FS.Handle.mk path .write
  for t in tasks do
    h.putStr t.get
  return consts.size

/-- The site's kind vocabulary for a constant. -/
def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : String :=
  let isInst := (instanceExtension.getState env).instanceNames.contains n
  match ci with
  | .thmInfo _ => "theorem"
  | .defnInfo _ => if isInst then "instance" else "def"
  | .opaqueInfo _ => "def"
  | .inductInfo _ =>
      if isClass env n then "class" else if isStructure env n then "structure" else "inductive"
  | .axiomInfo _ => "axiom"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "def"
  | .quotInfo _ => "def"

/-- Pretty-print the signature with names shortened relative to the declaration's own namespace,
which is how the statement reads in its source file. -/
def prettySignature (n : Name) : MetaM String := do
  let fmt ← withTheReader Core.Context (fun c => { c with currNamespace := n.getPrefix })
    (PrettyPrinter.ppSignature n)
  return fmt.fmt.pretty 96

/-- Export one node. Fails only if the constant vanished between the existence check and here. -/
def nodeJson (spec : NodeSpec) : MetaM Json := do
  let env ← getEnv
  let n := spec.name.toName
  let some ci := env.find? n | throwError "constant {n} disappeared"
  let statement ← prettySignature n
  let doc := (← findDocString? env n).getD ""
  -- A structure field is exported as its projection function. Fields often carry no doc comment
  -- of their own, so we also report the structure and its docstring; the Python half uses them
  -- as a fallback when the field's own docstring is empty.
  let (parent, parentDoc) ← match env.getProjectionFnInfo? n with
    | some info =>
        match env.find? info.ctorName with
        | some (.ctorInfo c) => do
            let parentDoc := (← findDocString? env c.induct).getD ""
            pure (Json.str c.induct.toString, Json.str parentDoc)
        | _ => pure (Json.null, Json.null)
    | none => pure (Json.null, Json.null)
  let axioms ← Lean.collectAxioms n
  let (module, file) := match moduleOf env n with
    | some m => (m.toString, (m.toString.replace "." "/") ++ ".lean")
    | none => ("", "")
  let (line, endLine) := match ← findDeclarationRanges? n with
    | some r => (r.range.pos.line, r.range.endPos.line)
    | none => (0, 0)
  let mask := projectModuleMask env
  let typeDirect := projectOnly env mask (typeUses ci)
  let valueDirect := projectOnly env mask (valueUses ci)
  return Json.mkObj [
    ("name", n.toString),
    ("phase", spec.phase),
    ("title", match spec.title with | some t => .str t | none => .null),
    ("kind", kindOf env n ci),
    ("statement", statement),
    ("docstring", doc),
    ("module", module),
    ("file", file),
    ("line", line),
    ("endLine", endLine),
    ("axioms", .arr <| (axioms.qsort Name.lt).map fun a => .str a.toString),
    ("typeUses", .arr (typeDirect.map fun d => .str d.toString)),
    ("valueUses", .arr (valueDirect.map fun d => .str d.toString)),
    ("structureParent", parent),
    ("structureDocstring", parentDoc)
  ]

/-- Report every curation error at once: names that do not resolve and names listed twice. -/
def checkNames (env : Environment) (nodes : Array NodeSpec) : IO Unit := do
  let mut missing : Array String := #[]
  let mut seen : Std.HashSet String := {}
  let mut duplicates : Array String := #[]
  for node in nodes do
    if seen.contains node.name then duplicates := duplicates.push node.name
    seen := seen.insert node.name
    if (env.find? node.name.toName).isNone then missing := missing.push node.name
  if !missing.isEmpty || !duplicates.isEmpty then
    let mut message := ""
    if !missing.isEmpty then
      message := message ++ s!"{missing.size} listed constants do not exist in the imported environment:\n"
      for m in missing do message := message ++ s!"  {m}\n"
    if !duplicates.isEmpty then
      message := message ++ s!"{duplicates.size} constants are listed more than once:\n"
      for d in duplicates do message := message ++ s!"  {d}\n"
    throw <| IO.userError message


/-- Names given to `resolve`, one per line. -/
def readLines (path : String) : IO (Array String) := do
  let text ← IO.FS.readFile path
  return (text.splitOn "\n").toArray.map (fun l => l.trimAscii.toString) |>.filter (· ≠ "")

/-- Import the listed modules. -/
unsafe def loadEnv (modulesPath : String) (extra : Array Name) : IO Environment := do
  let mods := (← readLines modulesPath).map String.toName ++ extra
  Lean.enableInitializersExecution
  importModules (loadExts := true) (mods.map fun m => { module := m }) {} 0

/-- For each missing name, the project constants whose trailing components equal it (or, when
there are none, whose last component equals its last component), at most eight of them. -/
def suggestions (env : Environment) (missing : Array String) : Array (String × Array String) := Id.run do
  if missing.isEmpty then return #[]
  let lastOf : Name → String := fun n => match n with | .str _ s => s | _ => ""
  let lasts : Std.HashSet String := missing.foldl (init := {}) fun s m => s.insert (lastOf m.toName)
  let byLast : Std.HashMap String (Array Name) := env.constants.map₁.fold (init := {}) fun acc n _ =>
    let last := lastOf n
    if lasts.contains last && !n.isInternal && inProject env n then
      acc.insert last ((acc.getD last #[]).push n)
    else acc
  let mut out := #[]
  for m in missing do
    let last := lastOf m.toName
    let cands := byLast.getD last #[]
    let suffix := cands.filter fun n => n.toString.endsWith ("." ++ m) || n.toString == m
    let pick := if suffix.isEmpty then cands else suffix
    out := out.push (m, ((pick.qsort Name.lt).toList.take 8).toArray.map (·.toString))
  return out

end SiteExport

open SiteExport in
unsafe def runResolve (modulesPath namesPath outPath : String) : IO UInt32 := do
  let names ← readLines namesPath
  let env ← loadEnv modulesPath #[]
  let found := names.filter fun n => (env.find? n.toName).isSome
  let missing := names.filter fun n => (env.find? n.toName).isNone
  let sugg := suggestions env missing
  let info : Array Json := found.map fun (n : String) =>
    let m : String := match moduleOf env n.toName with | some m => m.toString | none => ""
    Json.mkObj [("name", Json.str n), ("module", Json.str m)]
  let out := Json.mkObj [
    ("found", .arr info),
    ("missing", .arr <| sugg.map fun (n, s) =>
      Json.mkObj [("name", n), ("suggestions", .arr (s.map Json.str))])]
  IO.FS.writeFile outPath (out.pretty ++ "\n")
  IO.println s!"resolve: {found.size} found, {missing.size} missing"
  return 0

open SiteExport in
unsafe def runExport (modulesPath specPath outPath : String) : IO UInt32 := do
  let text ← IO.FS.readFile specPath
  let spec ← match parseSpec text with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"{specPath}: {e}"
  let env ← loadEnv modulesPath spec.imports
  checkNames env spec.nodes
  let opts := (Options.empty.setBool `pp.unicode.fun true).set `maxHeartbeats (0 : Nat)
  let ctx : Core.Context := { fileName := "<book-export>", fileMap := default, options := opts }
  let (records, _) ← (spec.nodes.mapM fun node => nodeJson node).run' {}
    |>.toIO ctx { env := env }
  let output := Json.mkObj [("nodes", .arr records)]
  if let some dir := (System.FilePath.mk outPath).parent then
    IO.FS.createDirAll dir
  IO.FS.writeFile outPath (output.pretty ++ "\n")
  let graphPath := outPath ++ ".graph"
  let count ← writeGraph env graphPath
  IO.println s!"book-export: wrote {records.size} nodes to {outPath} and {count} constants to {graphPath}"
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["export", m, s, o] => runExport m s o
  | ["resolve", m, n, o] => runResolve m n o
  | _ =>
    IO.eprintln "usage: lean --run ExportNodes.lean (export <modules.txt> <phases.json> <out.json> | resolve <modules.txt> <names.txt> <out.json>)"
    return 2
