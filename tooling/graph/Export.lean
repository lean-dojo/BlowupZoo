import Lean

/-!
# Declaration graph exporter

The Lean half of `tooling/graph`; `tooling/graph/proofgraph.py` is the Python half. It reads the
built tree and writes nothing into it. From the repository root:

```
lake env lean --run tooling/graph/Export.lean <modules.txt> <scope.txt> <roots.txt> <out-dir>
```

* `modules.txt`: the modules to import, one per line.
* `scope.txt`: module name prefixes, one per line. A constant is *in scope* when the module that
  declares it has one of these prefixes and is not a module of an `Original` library
  (`isOriginal`). Only constants in scope become nodes.
* `roots.txt`: names of theorems whose statements are also written as logical skeletons, one per
  line (text after the first blank on a line is ignored; a name listed twice counts once). Every
  root must be a constant in scope. If one is not, the exporter names the missing roots on
  standard error, writes nothing and exits with code 1.

It writes these tab-separated files into `<out-dir>`:

* `modules.tsv`: module index, module name, `1` when in scope, the indices of its direct imports.
* `decls.tsv`: one line per constant in scope, module by module in import order. Inside a module
  the order is the one of the stored module data, which is not the order of declaration, so the
  Python half sorts the graph itself. The columns are listed at `columns`, and the `README.md` of
  this folder says what each holds.
* `ext.tsv`: for each constant in scope, the indices of the constants out of scope (Mathlib, the
  core library, ...) that occur in its type or value; `extnames.tsv` names them.
* `ctor.tsv`: for each constant whose value applies the constructor of an in-scope structure to
  all its arguments, the in-scope constants of each field argument, and the in-scope constants of
  the value once those field arguments are removed. The Python half uses it to find what is used
  only to fill fields that nothing reads.
* `skeletons.tsv`: for each root, its statement with the in-scope definitions at proposition
  positions unfolded, written with `∀`, `∃`, `∧`, `∨`, `¬`, `→`, `↔` and the head constants of the
  remaining atoms. A binder that the rest of the statement mentions is written `∀[T]`; one that it
  does not mention is written as the left side of `→`, which is a hypothesis in most statements.

The value-use column of an inductive type lists its constructors and that of a recursor lists its
types, although neither has a value: the Python half wants a type and its constructors together.

For each constant the exporter records, separately for its type and its value, the in-scope
constants that occur in it in the order of their first occurrence, the number of constants out of
scope, the number of expression objects, and a *shape hash*: the hash of the term after the `k`-th
distinct in-scope constant is replaced by the `k`-th placeholder. Two terms have the same shape hash
when they are equal up to a renaming of in-scope constants. The converse can fail, because
`Expr.hash` has 32 bits and hashes a numeral by its low 64 bits; the Python half therefore also
compares sizes, counts and `litHash`, a hash of the numerals and strings of the term that depends
on every bit of every numeral. The type also gets a second shape hash from other
placeholders and one with the numerals set to zero.

Kernel projections `Expr.proj` of in-scope structures are recorded with their field index, those
of the type and those of the value in separate columns (`typeProjs`, `valueProjs`). They are
needed next to the lists of constants because `Expr.getUsedConstants` gives the name of the
structure for a kernel projection and not the projection function of the field: without them a
statement that mentions a field in this form would not be seen to mention it.
-/

open Lean

namespace GraphExport

/-- The lines of a text file without blank lines and `#` comments, trimmed. -/
def readLines (path : String) : IO (Array String) := do
  let text ← IO.FS.readFile path
  return (text.splitOn "\n").toArray.map (fun l => l.trimAscii.toString) |>.filter fun l =>
    l ≠ "" && !l.startsWith "#"

/-- Import the listed modules with their extensions and all private data. -/
unsafe def loadEnv (mods : Array Name) : IO Environment := do
  Lean.enableInitializersExecution
  importModules (loadExts := true) (mods.map fun m => { module := m }) {} 0

/-- The constants in scope with their module indices, in declaration order, and their indices. -/
structure Scope where
  env : Environment
  inScope : Array Bool
  consts : Array (Name × ConstantInfo × Nat)
  index : Std.HashMap Name Nat
  /-- The constants out of scope, numbered. -/
  extNames : Array Name
  extIndex : Std.HashMap Name Nat
  /-- The constants out of scope that belong to Lean's elaborator, parser or metaprogramming
  layers. -/
  extMeta : Std.HashSet Nat
  /-- The constructors of the structures in scope: index of the structure, number of parameters,
  number of fields. -/
  ctors : Std.HashMap Name (Nat × Nat × Nat)

/-- Whether an out-of-scope constant belongs to the layers that act when a file is elaborated:
syntax, parsers, macros, elaborators, and the monads and data they work with. -/
def isMetaName (n : Name) : Bool :=
  match n.components with
  | `Lean :: second :: _ =>
      [`Elab, `Parser, `Macro, `MacroM, `ParserDescr, `TrailingParserDescr, `Meta, `PrettyPrinter,
        `Syntax, `TSyntax, `Expr, `MVarId, `FVarId, `Environment, `CoreM, `Core, `MessageData,
        `Attribute, `KeyedDeclsAttribute, `Server, `Widget, `Json, `Unhygienic, `MonadQuotation,
        `Quote, `Options, `Exception].contains second
  | `Qq :: _ => true
  | _ => false

/-- Whether the second component of a module name is `Original`.
`<Level>/Original/` holds the original proofs of the steps that the default libraries replaced; it
restates the same declarations by design, so it is outside the duplicate analyses. -/
def isOriginal (m : Name) : Bool :=
  match m.components with
  | _ :: `Original :: _ => true
  | _ => false

/-- Collect the constants of the modules whose names have one of the given prefixes. A module of
an `Original` library (`isOriginal`) is never in scope. -/
def mkScope (env : Environment) (prefixes : Array Name) : Scope := Id.run do
  let inScope := env.header.moduleNames.map fun m => prefixes.any (·.isPrefixOf m) && !isOriginal m
  let mut consts := #[]
  let mut index : Std.HashMap Name Nat := {}
  let mut extNames := #[]
  let mut extIndex : Std.HashMap Name Nat := {}
  let mut extMeta : Std.HashSet Nat := {}
  for mi in [0:env.header.moduleData.size] do
    let data := env.header.moduleData[mi]!
    if inScope[mi]! then
      for cname in data.constNames, cinfo in data.constants do
        if !index.contains cname then
          index := index.insert cname consts.size
          consts := consts.push (cname, cinfo, mi)
    else
      for cname in data.constNames do
        if !extIndex.contains cname then
          if isMetaName cname then extMeta := extMeta.insert extNames.size
          extIndex := extIndex.insert cname extNames.size
          extNames := extNames.push cname
  let mut ctors : Std.HashMap Name (Nat × Nat × Nat) := {}
  for (cname, cinfo, _) in consts do
    if let .ctorInfo v := cinfo then
      if isStructure env v.induct then
        if let some si := index[v.induct]? then
          ctors := ctors.insert cname (si, v.numParams, v.numFields)
  return { env, inScope, consts, index, extNames, extIndex, extMeta, ctors }

/-- What the exporter records about one term. -/
structure TermStats where
  /-- In-scope constants in first-occurrence order. -/
  uses : Array Nat := #[]
  /-- Number of distinct constants out of scope. -/
  nExt : Nat := 0
  /-- Shape hashes: placeholders `A`, placeholders `B`, placeholders `A` with numerals zeroed. -/
  hA : UInt64 := 0
  hB : UInt64 := 0
  hN : UInt64 := 0
  /-- Number of expression objects. -/
  size : Nat := 0
  /-- Number of numeral nodes and the sum of their bit lengths. -/
  nLit : Nat := 0
  litBits : Nat := 0
  /-- Kernel projections of in-scope structures in the term: structure index and field index,
  each pair once, sorted. -/
  projs : Array (Nat × Nat) := #[]
  /-- The constants out of scope, as indices into `Scope.extNames`. -/
  ext : Array Nat := #[]
  /-- A hash of the set of numerals and strings of the term. -/
  litHash : UInt64 := 0
  /-- For the full applications of structure constructors in the term: structure index, field
  index, and the in-scope constants of that field argument. -/
  fieldArgs : Array (Nat × Nat × Array Nat) := #[]
  /-- The in-scope constants of the term once the field arguments above are removed; `none` when
  the term applies no structure constructor. -/
  rest : Option (Array Nat) := none
  /-- The term was too large to traverse (`maxShapeSize`). -/
  skipped : Bool := false

/-- Terms with more objects than this are not traversed: they get no shape hash, no record of
numerals, projections and field arguments, and the flag `H`, which the Python half reads as
"unknown". -/
def maxShapeSize : Nat := 3000000

/-- A hash of a numeral that depends on all of its bits: its bit length and its remainder modulo
the largest prime below `2 ^ 64` (`Nat`'s own `hash` reads the low 64 bits). One division, no
copy of the numeral. -/
def natFingerprint (v : Nat) : UInt64 :=
  mixHash (hash v.log2) (v % 18446744073709551557).toUInt64

/-- Analyse one term. For a type (`isType`) it also computes the second and the numeral-free
shape hash; for a value it also records the field arguments of structure constructors.

The traversals are `Expr.replace` with callbacks that write to references. Each result is stored
in a reference before the recorded data are read, so that the traversal has run by then. -/
unsafe def analyzeTerm (sc : Scope) (levelParams : List Name) (e : Expr) (isType : Bool) :
    IO TermStats := do
  let index := sc.index
  let e := if levelParams.isEmpty then e else
    e.instantiateLevelParams levelParams
      ((List.range levelParams.length).map fun i => Level.param (.num `_u i))
  let mut loc : Std.HashMap Name Nat := {}
  let mut uses := #[]
  let mut ext := #[]
  for c in e.getUsedConstants do
    match index[c]? with
    | some i => loc := loc.insert c uses.size; uses := uses.push i
    | none => if let some x := sc.extIndex[c]? then ext := ext.push x
  let size ← e.numObjs
  if size > maxShapeSize then
    return { uses, nExt := ext.size, ext, size, skipped := true }
  let lits ← IO.mkRef ((0, 0) : Nat × Nat)
  let litSet ← IO.mkRef ({} : Std.HashSet UInt64)
  let projs ← IO.mkRef ({} : Std.HashSet (Nat × Nat))
  let locA := loc
  -- The `k`-th in-scope constant becomes the `k`-th placeholder, with its universe arguments. A
  -- numeral of more than 64 bits becomes its fingerprint, so that the hash of the result depends
  -- on all its bits at its place. The structure name of a kernel projection is replaced too.
  let rec abstractA (x : Expr) : Option Expr :=
    match x with
    | .const n ls => (locA[n]?).map fun k => Expr.const (.num `_gA k) ls
    | .lit (.natVal v) => unsafeBaseIO do
        lits.modify fun (a, b) => (a + 1, b + v.log2 + 1)
        litSet.modify (·.insert (natFingerprint v))
        return if v < 18446744073709551616 then none
          else some (.lit (.natVal (natFingerprint v).toNat))
    | .lit (.strVal str) => unsafeBaseIO do
        litSet.modify (·.insert (mixHash 7 (hash str)))
        return none
    | .proj s i b =>
        match locA[s]? with
        | some k => unsafeBaseIO do
            if let some si := index[s]? then projs.modify (·.insert (si, i))
            return some (.proj (.num `_gA k) i (b.replace abstractA))
        | none => none
    | _ => none
  let eA ← (← IO.mkRef (e.replace abstractA)).get
  let (nLit, litBits) ← lits.get
  let litHash := (← litSet.get).fold (fun acc h => acc ^^^ h) 0
  let mut stats : TermStats :=
    { uses, nExt := ext.size, ext, size, hA := hash eA, nLit, litBits, litHash,
      projs := (← projs.get).toArray.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2) }
  if !isType && uses.any (fun i => sc.ctors.contains sc.consts[i]!.1) then
    -- Cut the field arguments out of every full application of a structure constructor, and
    -- record what each of them uses. An application inside a field argument is not cut again.
    let fieldArgs ← IO.mkRef (#[] : Array (Nat × Nat × Array Nat))
    let cut : Expr → Option Expr := fun x =>
      if !x.isApp then none else
      match x.getAppFn with
      | .const n _ =>
        match sc.ctors[n]? with
        | some (si, numParams, numFields) =>
          let args := x.getAppArgs
          if args.size != numParams + numFields then none else unsafeBaseIO do
            for i in [0:numFields] do
              let used := args[numParams + i]!.getUsedConstants.filterMap (index[·]?)
              fieldArgs.modify (·.push (si, i, used))
            return some (mkAppN x.getAppFn (args.extract 0 numParams))
        | none => none
      | _ => none
    let cutTerm ← (← IO.mkRef (e.replace cut)).get
    let rest := cutTerm.getUsedConstants.filterMap (index[·]?)
    stats := { stats with fieldArgs := ← fieldArgs.get, rest := some rest }
  if isType then
    let rec abstractB (x : Expr) : Option Expr :=
      match x with
      | .const n ls => (locA[n]?).map fun k => Expr.const (.num `_gB (3 * k + 1)) ls
      | .proj s i b =>
          (locA[s]?).map fun k => Expr.proj (.num `_gB (3 * k + 1)) i (b.replace abstractB)
      | _ => none
    let eB := e.replace abstractB
    let eN := eA.replace fun x =>
      match x with
      | .lit (.natVal _) => some (.lit (.natVal 0))
      | _ => none
    stats := { stats with hB := hash eB, hN := hash eN }
  return stats

/-- The first and last line of a declaration, or `(0, 0)` when Lean recorded no range. -/
def rangeOf (env : Environment) (n : Name) : Nat × Nat :=
  match declRangeExt.find? (level := .exported) env n <|>
      declRangeExt.find? (level := .server) env n with
  | some r => (r.range.pos.line, r.range.endPos.line)
  | none => (0, 0)

/-- One letter for the kind of a constant. -/
def kindOf : ConstantInfo → String
  | .thmInfo _ => "T" | .defnInfo _ => "D" | .opaqueInfo _ => "O" | .axiomInfo _ => "A"
  | .inductInfo _ => "I" | .ctorInfo _ => "C" | .recInfo _ => "R" | .quotInfo _ => "Q"

/-- Flags: `i` instance, `s` structure, `c` class, `p` projection function, `m` matcher,
`a` auxiliary recursor, `n` no-confusion, `x` internal name (a private declaration written by a
user is not internal), `u` not checked for safety or
termination (its `DefinitionSafety` is not `safe`), `M` uses a constant of Lean's elaboration
layers (`isMeta`), `H` has a type or value too large to traverse (`skipped`). -/
def flagsOf (env : Environment) (instances : NameSet) (n : Name) (ci : ConstantInfo)
    (isMeta skipped : Bool) : String :=
  let add (b : Bool) (c : String) (s : String) := if b then s ++ c else s
  let unsafeOrPartial := match ci with
    | .defnInfo v => v.safety != .safe
    | .opaqueInfo v => v.isUnsafe
    | _ => false
  "" |> add (instances.contains n) "i" |> add (isStructure env n) "s" |> add (isClass env n) "c"
    |> add (env.getProjectionFnInfo? n).isSome "p" |> add (Meta.isMatcherCore env n) "m"
    |> add (isAuxRecursor env n) "a" |> add (isNoConfusion env n) "n"
    |> add (privateToUserName n).isInternalDetail "x" |> add unsafeOrPartial "u" |> add isMeta "M"
    |> add skipped "H"
    |> fun s => if s == "" then "-" else s

/-- A list of natural numbers separated by blanks, or `-`. -/
def natList (xs : Array Nat) : String :=
  if xs.isEmpty then "-" else " ".intercalate (xs.toList.map toString)

/-- A list of kernel projections, each written `structure.field` with the two indices, separated
by blanks, or `-`. -/
def projList (ps : Array (Nat × Nat)) : String :=
  if ps.isEmpty then "-" else " ".intercalate (ps.toList.map fun (s, f) => s!"{s}.{f}")

/-- The column names of `decls.tsv`, in order. The Python half finds the columns by these names,
and its test compares this list with the one it expects. -/
def columns : List String :=
  ["idx", "name", "kind", "flags", "module", "line", "endLine", "typeSize", "valueSize",
    "typeExt", "valueExt", "typeShape", "typeShapeB", "typeShapeN", "valueShape", "nLit", "litBits",
    "typeUses", "valueUses", "typeProjs", "valueProjs", "extra", "typeLitHash", "valueLitHash"]

/-- The lines of `decls.tsv` and `ext.tsv` for the constant with index `i`, and its line of
`ctor.tsv` or the empty string. -/
unsafe def declLine (sc : Scope) (instances : NameSet) (i : Nat) (n : Name) (ci : ConstantInfo)
    (mi : Nat) : IO (String × String × String) := do
  let env := sc.env
  let t ← analyzeTerm sc ci.levelParams ci.type true
  let v ← match ci.value? (allowOpaque := true) with
    | some val => analyzeTerm sc ci.levelParams val false
    | none => pure {}
  let idxOf (names : List Name) : Array Nat := names.toArray.filterMap (sc.index[·]?)
  let (valueUses, extra) := match ci with
    | .inductInfo val =>
        (idxOf val.ctors, s!"ind:{val.numParams}:{val.numIndices}:{if val.isRec then 1 else 0}")
    | .ctorInfo val =>
        match sc.index[val.induct]? with
        | some induct => (#[], s!"ctor:{induct}:{val.cidx}:{val.numFields}")
        | none => (#[], "-")
    | .recInfo val => (idxOf val.all, "rec")
    | _ =>
      match env.getProjectionFnInfo? n with
      | some info =>
          let parent := match env.find? info.ctorName with
            | some (.ctorInfo c) => sc.index[c.induct]?
            | _ => none
          match parent with
          | some owner => (v.uses, s!"proj:{owner}:{info.i}")
          | none => (v.uses, "-")
      | none => (v.uses, "-")
  let (line, endLine) := rangeOf env n
  let isMeta := t.ext.any sc.extMeta.contains || v.ext.any sc.extMeta.contains
  let flags := flagsOf env instances n ci isMeta (t.skipped || v.skipped)
  let decl := s!"{i}\t{n}\t{kindOf ci}\t{flags}\t{mi}\t{line}\t" ++
    s!"{endLine}\t{t.size}\t{v.size}\t{t.nExt}\t{v.nExt}\t{t.hA}\t{t.hB}\t{t.hN}\t{v.hA}\t" ++
    s!"{t.nLit + v.nLit}\t{t.litBits + v.litBits}\t{natList t.uses}\t{natList valueUses}\t" ++
    s!"{projList t.projs}\t{projList v.projs}\t{extra}\t{t.litHash}\t{v.litHash}\n"
  let ctor := match v.rest with
    | some rest =>
        let fields := v.fieldArgs.toList.map fun (s, f, used) => s!"{s}.{f}={natList used}"
        s!"{i}\t{natList rest}\t{";".intercalate fields}\n"
    | none => ""
  return (decl, s!"{natList t.ext}\t{natList v.ext}\n", ctor)

/-- Write `decls.tsv`, `ext.tsv` and `ctor.tsv`, in index order. The constants are processed in chunks, `width`
chunks at a time, so that the memory in use stays bounded whatever the number of worker threads.
Returns the number of constants. -/
unsafe def writeDecls (sc : Scope) (dir : String) (chunk : Nat := 2000) (width : Nat := 8) :
    IO Nat := do
  let instances : NameSet := (Meta.instanceExtension.getState sc.env).instanceNames.foldl
    (fun acc n _ => acc.insert n) {}
  let n := sc.consts.size
  let hDecls ← IO.FS.Handle.mk s!"{dir}/decls.tsv" .write
  let hExt ← IO.FS.Handle.mk s!"{dir}/ext.tsv" .write
  let hCtor ← IO.FS.Handle.mk s!"{dir}/ctor.tsv" .write
  hDecls.putStr ("\t".intercalate columns ++ "\n")
  hExt.putStr "typeExt\tvalueExt\n"
  hCtor.putStr "idx\trest\tfieldArgs\n"
  let chunks := (n + chunk - 1) / chunk
  for batch in [0:(chunks + width - 1) / width] do
    let mut tasks := #[]
    for c in [batch * width:min chunks ((batch + 1) * width)] do
      let start := c * chunk
      let task ← IO.asTask do
        let mut decls := ""
        let mut exts := ""
        let mut ctors := ""
        for i in [start:min n (start + chunk)] do
          let (name, ci, mi) := sc.consts[i]!
          let (d, x, c) ← declLine sc instances i name ci mi
          decls := decls ++ d
          exts := exts ++ x
          ctors := ctors ++ c
        return (decls, exts, ctors)
      tasks := tasks.push task
    for task in tasks do
      let (decls, exts, ctors) ← IO.ofExcept task.get
      hDecls.putStr decls
      hExt.putStr exts
      hCtor.putStr ctors
  hDecls.flush
  hExt.flush
  hCtor.flush
  let mut names := "idx\tname\n"
  for i in [0:sc.extNames.size] do
    names := names ++ s!"{i}\t{sc.extNames[i]!}\n"
  IO.FS.writeFile s!"{dir}/extnames.tsv" names
  return n

/-- Write `modules.tsv`. -/
def writeModules (sc : Scope) (path : String) : IO Unit := do
  let names := sc.env.header.moduleNames
  let mut idx : Std.HashMap Name Nat := {}
  for mi in [0:names.size] do idx := idx.insert names[mi]! mi
  let mut out := "idx\tmodule\tinScope\timports\n"
  for mi in [0:names.size] do
    let imports := sc.env.header.moduleData[mi]!.imports.filterMap fun i => idx[i.module]?
    out := out ++ s!"{mi}\t{names[mi]!}\t{if sc.inScope[mi]! then 1 else 0}\t{natList imports}\n"
  IO.FS.writeFile path out

/-- The head constant of a term, or a short tag for the other heads. -/
def headName (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => n.toString
  | .sort _ => "Sort"
  | .forallE .. => "Π"
  | .lam .. => "λ"
  | .bvar _ => "var"
  | .lit _ => "lit"
  | .proj s i _ => s!"{s}.{i}"
  | _ => "?"

/-- The logical skeleton of a statement. In-scope definitions at proposition positions are
unfolded up to `fuel` times along each branch; a dependent `∀` binder prints the head of its type,
a non-dependent one is printed as a hypothesis. The output stops growing after `budget` atoms. -/
partial def skeleton (sc : Scope) (fuel : Nat) (e : Expr) : StateM Nat String := do
  if (← get) == 0 then return "…"
  let e := e.headBeta
  match e with
  | .mdata _ b => skeleton sc fuel b
  | .letE _ _ v b _ => skeleton sc fuel (b.instantiate1 v)
  | .forallE _ d b _ =>
      if b.hasLooseBVar 0 then
        return s!"∀[{headName d}] {← skeleton sc fuel b}"
      else
        return s!"({← skeleton sc fuel d}) → {← skeleton sc fuel b}"
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let binary (op : String) : StateM Nat String := do
      return s!"({← skeleton sc fuel args[0]!} {op} {← skeleton sc fuel args[1]!})"
    match fn with
    | .const ``Exists _ =>
        if h : args.size = 2 then
          match args[1] with
          | .lam _ d b _ => return s!"∃[{headName d}] {← skeleton sc fuel b}"
          | p => return s!"∃ {← skeleton sc fuel p}"
        else return "Exists"
    | .const ``And _ => if args.size == 2 then binary "∧" else return "And"
    | .const ``Or _ => if args.size == 2 then binary "∨" else return "Or"
    | .const ``Iff _ => if args.size == 2 then binary "↔" else return "Iff"
    | .const ``Not _ =>
        if args.size == 1 then return s!"¬{← skeleton sc fuel args[0]!}" else return "Not"
    | .const n ls =>
        let unfolded : Option Expr := do
          if fuel == 0 then none
          let _ ← sc.index[n]?
          match sc.env.find? n with
          | some (.defnInfo v) =>
              if v.levelParams.length == ls.length then
                some ((v.value.instantiateLevelParams v.levelParams ls).beta args)
              else none
          | _ => none
        match unfolded with
        | some body =>
            -- Only definitions whose body is itself a proposition former are worth unfolding.
            match body.headBeta with
            | .lam .. => modify (· - 1); return s!"⟪{n}⟫"
            | body' => return s!"⟦{n}:= {← skeleton sc (fuel - 1) body'}⟧"
        | none => modify (· - 1); return s!"⟪{n}⟫"
    | _ => modify (· - 1); return s!"⟪{headName e}⟫"

/-- The listed roots that are not constants in scope. -/
def missingRoots (sc : Scope) (roots : Array Name) : Array Name :=
  roots.filter fun r => !sc.index.contains r

/-- Write `skeletons.tsv` for the listed roots. Every root must be a constant in scope
(`missingRoots` is empty); otherwise this throws and writes nothing. -/
def writeSkeletons (sc : Scope) (roots : Array Name) (path : String) : IO Unit := do
  let mut out := "name\tidx\tskeleton\n"
  for r in roots do
    match sc.env.find? r, sc.index[r]? with
    | some ci, some i =>
        let (s, _) := (skeleton sc 6 ci.type).run 400
        out := out ++ s!"{r}\t{i}\t{s}\n"
    | _, _ => throw <| IO.userError s!"graph-export: root {r} is not a constant in scope"
  IO.FS.writeFile path out

end GraphExport

open GraphExport in
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [modulesPath, scopePath, rootsPath, outDir] =>
    let t0 ← IO.monoMsNow
    let mods := (← readLines modulesPath).map String.toName
    let prefixes := (← readLines scopePath).map String.toName
    let roots := (← readLines rootsPath).foldl (init := #[]) fun acc l =>
      let r := ((l.splitOn " ").head!.splitOn "\t").head!.toName
      if acc.contains r then acc else acc.push r
    let env ← loadEnv mods
    let t1 ← IO.monoMsNow
    IO.println s!"graph-export: imported {env.header.moduleNames.size} modules in {t1 - t0} ms"
    let sc := mkScope env prefixes
    -- A root that is missing would silently drop a theorem from every analysis: stop before the
    -- long part and before anything is written.
    let missing := missingRoots sc roots
    if !missing.isEmpty then
      for m in missing do IO.eprintln s!"graph-export: root {m} is not a constant in scope"
      IO.eprintln
        s!"graph-export: {missing.size} of {roots.size} roots are missing; nothing was written"
      return 1
    IO.FS.createDirAll outDir
    writeModules sc s!"{outDir}/modules.tsv"
    writeSkeletons sc roots s!"{outDir}/skeletons.tsv"
    let t2 ← IO.monoMsNow
    IO.println s!"graph-export: {sc.consts.size} constants in scope, indexed in {t2 - t1} ms"
    let n ← writeDecls sc outDir
    let t3 ← IO.monoMsNow
    IO.println s!"graph-export: wrote {n} constants to {outDir}/decls.tsv in {t3 - t2} ms"
    return 0
  | _ =>
    IO.eprintln "usage: lean --run Export.lean <modules.txt> <scope.txt> <roots.txt> <out-dir>"
    return 2
