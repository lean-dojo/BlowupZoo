/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public meta import Lean

/-!
# Questions, and the theorems that answer them

## Motivation

A library that studies one result from many sides proves hundreds of theorems. A reader asks two
things of them: which theorems bear on a given question, and how they depend on each other. This
module lets the Lean source carry the answer to the first, and computes the answer to the second
from the proof terms, so that neither is kept by hand in a text.

## The idea

A question has a short name and one sentence (`register_question`). A theorem is tagged with the
questions it answers and with a word that says how much it covers (`@[answers force : all]`),
where it is stated or later, also from another module (`attribute [answers force : all] T`).
A theorem that proves its conclusion from a hypothesis that is itself open (stated numerical
bounds, a certificate that Lean has not checked) says so in its tag, with the hypothesis in a few
words: `@[answers unforced : construction assuming "a cell system"]`. The tags are stored in the
environment, as the tags of `simp` lemmas are. The command `#questions` reads them back. For two
tagged theorems `A` and `B` it says that `A` uses `B` when the statement or the proof of `A` names
`B`, or names an untagged declaration that leads to `B` through untagged declarations only. So
the list shows the nearest tagged results under each tagged result, and a corollary proved from a
general theorem shows as an arrow to that theorem.
The kernel has checked every proof term that is read, so an arrow is a fact about the checked
proofs, not a sentence of a comment.

Some relations are of another kind: an older theorem is a case of a newer and more general one,
but it stands in an earlier module and keeps its own proof. A second theorem with the same
statement would be a duplicate, and an anonymous `example` would leave no trace. The command
`recovers T := proof` is for this. It checks `proof` against the statement of the existing
theorem `T`, in the elaborator and in the kernel, adds no declaration, and records that the
statement of `T` follows from the declarations that the proof names. `#questions` then lists
`T` with the tagged theorems that the new proof rests on.

## Main results

This module proves no theorem. It defines:

* `register_question q "sentence"`: the command that declares the question `q`. The name is a
  word, or a string when it is no Lean identifier (`register_question "bb-steps" "…"`).
* `@[answers q₁ q₂ … : scope]` and `@[answers q₁ q₂ … : scope assuming "h"]`: the attribute. The
  questions must be declared, and the scope is one of the five words of `Questions.Scope`: `all`,
  `family`, `construction`, `example`, and `lemma` for a general lemma that says nothing about
  how many flows it covers. The words after `assuming` name the open hypothesis of a conditional
  statement. A declaration carries one tag, which names all its questions.
* `recovers T := proof`: the command that proves the statement of the theorem `T` again and
  records from what. It refuses a proof that uses `T` itself, directly or through other
  declarations, and a proof that rests on an axiom other than `propext`, `Classical.choice` and
  `Quot.sound` (so also a proof with a hole, which rests on `sorryAx`).
* `#questions` and `#questions q`: the commands that list, for every question or for `q`, the
  tagged declarations and what each uses, and then the statements that were proved again.
* `#questions_json "file"`: the same data as JSON, for a site generator.
* `Questions.tagged`, `Questions.links`, `Questions.recovered`, `Questions.recoveredLinks`: the
  functions behind the commands.

## Relations

This is the one mechanism of the repository for tags: one store of tags, one search for uses,
one record. It imports Lean only, and it knows nothing about the mathematics of the libraries
that use it. It is a module of the module system, so that modules of both kinds can import it.
`Questions.NavierStokes` declares the questions about the forced Navier–Stokes blowup, and the
modules under `NavierStokes/` tag their headline theorems; `scripts/NavierStokesRelations.lean`
imports them all and writes the JSON record from which the site draws the page of the questions
and the section on how the results fit together. `Questions.BoundaryBlowup` declares the
questions about the boundary blowup of Chen and Hou; the outlines
`BoussinesqBlowup.Boundary.Outline` and `EulerBlowup.Boundary.Outline` tag the theorems of
their steps, and `scripts/BoundaryBlowupRelations.lean` writes their record.

## What stays open

The arrows record use, which is all that a proof term shows. Whether a use is a specialization,
an implication or a quantitative form is not computed: it is read from the statements, and the
direct arrows (the proof names the other theorem itself) are marked. A declaration that is used
only through a tactic that leaves no trace in the proof term gives no arrow. The scope word is a
judgment of the author of the tag and is not checked, and so is the hypothesis after `assuming`:
Lean does not check that a tag without it belongs to a statement that rests on no open
hypothesis. A relation that is proved as an anonymous `example` is checked by Lean but is not
seen by these commands; `recovers` is the form that they see. `recovers` proves the statement
of `T` again; it does not replace the proof that `T` has.
-/

public meta section

open Lean Elab Command

namespace Questions

/-! ## Questions -/

/-- A question: its name and its sentence. -/
structure Question where
  /-- The name of the question, as the tags write it. -/
  id : String
  /-- The question in one sentence. -/
  text : String
  deriving Inhabited

/-- The questions that the imported modules and the current one declare, in the order of their
declaration. -/
initialize questionExt : SimplePersistentEnvExtension Question (Array Question) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[]
  }

/-- The questions declared so far. -/
def questions (env : Environment) : Array Question := questionExt.getState env

/-- The name of a question in a command or a tag: a word (`force`), or a string for a name that
is no Lean identifier (`"bb-steps"`). -/
syntax questionId := ident <|> str

/-- The name that a piece of syntax `questionId` writes. -/
def idOf (stx : Syntax) : String :=
  match stx[0].isStrLit? with
  | some name => name
  | none => stx[0].getId.eraseMacroScopes.toString

/-- `register_question force "Where does the blowup need the force?"` declares the question
`force` with its sentence. A question can be declared once. -/
syntax (name := registerQuestion) "register_question " questionId ppSpace str : command

/-- The elaborator of `register_question`. It refuses a question that is declared already and adds
the question with its sentence to the environment. -/
@[command_elab registerQuestion] def elabRegisterQuestion : CommandElab := fun stx => do
  let id := idOf stx[1]
  let some text := stx[2].isStrLit? | throwUnsupportedSyntax
  if (questions (← getEnv)).any (·.id == id) then
    throwErrorAt stx[1] "the question `{id}` is declared already"
  modifyEnv (questionExt.addEntry · { id, text })

/-! ## The attribute -/

/-- How much a tagged statement covers. The first four words measure a statement about the
objects of the questions (the flows, their forces, their pressures); the fifth marks a statement
that is not about them.

* `all`: every flow of the class that the statement is about: every flow with the stated
  properties, or every force or every pressure of such flows.
* `family`: every member of a family with parameters that is smaller than that class (every
  schedule with gaps, every viscosity for the constructed fields).
* `construction`: the objects that a construction of the library builds, or an existence
  statement whose witness is that construction.
* `one`, written `example` in a tag: one example.
* `general`, written `lemma` in a tag: a general lemma. Its statement has no hypothesis and no
  conclusion that a field solves an equation or is the force or the pressure of a flow: it is
  about every function, number or field of a class (an identity for the residual of arbitrary
  fields, an inequality between norms, a rounding law). It is a tool of the answers, and the
  word says nothing about how many flows it is applied to. -/
inductive Scope where
  | all | family | construction | one | general
  deriving Inhabited, BEq, Repr

/-- The scope in words. -/
def Scope.toString : Scope → String
  | .all => "all" | .family => "family" | .construction => "construction" | .one => "one example"
  | .general => "general lemma"

/-- A scope is shown in words, by `Scope.toString`. -/
instance : ToString Scope := ⟨Scope.toString⟩

/-- A tag: the questions that a declaration answers, how much it covers, and the open hypothesis
that it rests on, if there is one. -/
structure Answer where
  /-- The names of the questions. -/
  questions : Array String
  /-- How much the statement covers. -/
  scope : Scope
  /-- The hypothesis of a conditional statement in words: a hypothesis that is itself open, such
  as stated numerical bounds. The empty string for a statement that rests on no such hypothesis. -/
  assuming : String := ""
  deriving Inhabited

/-- The scope word of a tag. The words are not reserved: they stay usable as names. -/
syntax answerScope := &"all" <|> &"family" <|> &"construction" <|> "example" <|> &"lemma"

/-- `@[answers force analytic : family]` says that the declaration answers the questions `force`
and `analytic` and holds for a family. The questions must have been declared with
`register_question`. The scope is `all`, `family`, `construction`, `example` or `lemma`
(see `Questions.Scope`). `@[answers unforced : construction assuming "a cell system"]` says in
addition that the statement is conditional: it proves its conclusion from a hypothesis that is
itself open, here the existence of a cell system, and the words after `assuming` name it. -/
syntax (name := answers) "answers" (ppSpace questionId)+ " : " answerScope
  (ppSpace &"assuming" ppSpace str)? : attr

/-- The first word of a piece of syntax, or the empty string. -/
partial def firstAtom : Syntax → String
  | .atom _ word => word
  | .node _ _ args =>
    args.foldl (fun found arg => if found.isEmpty then firstAtom arg else found) ""
  | _ => ""

/-- The tag that the syntax of an `answers` attribute gives, checked against the declared
questions. The hypothesis after `assuming` must not be empty. -/
def Answer.ofSyntax (stx : Syntax) : AttrM Answer := do
  let ids := stx[1].getArgs
  let known := Questions.questions (← getEnv)
  for id in ids do
    unless known.any (·.id == idOf id) do
      throwErrorAt id "`{idOf id}` is no declared question; the declared questions are \
        {known.map (·.id)}"
  let scope ← match firstAtom stx[3] with
    | "all" => pure Scope.all
    | "family" => pure Scope.family
    | "construction" => pure Scope.construction
    | "example" => pure Scope.one
    | "lemma" => pure Scope.general
    | other => throwErrorAt stx[3] "`{other}` is no scope: write all, family, construction, \
        example or lemma"
  let assuming := if stx[4].isNone then "" else (stx[4][1].isStrLit?).getD ""
  if !stx[4].isNone && assuming.all Char.isWhitespace then
    throwErrorAt stx[4] "the hypothesis after `assuming` is empty"
  return { questions := ids.map idOf, scope, assuming }

/-- The tags: those of the imported modules in the order of the modules, each module's in the
order in which it gives them, then those of the current module. This is the one store of tags. -/
initialize tagExt : SimplePersistentEnvExtension (Name × Answer) (Array (Name × Answer)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[]
  }

/-- The tagged declarations with their tags: those of the imported modules in the order of the
modules, then those of the current module. Two modules that do not see each other can tag the
same declaration; it then stands once, with the questions of both tags and the scope and the
hypothesis of the first. -/
def tagged (env : Environment) : Array (Name × Answer) := Id.run do
  let mut out : Array (Name × Answer) := #[]
  let mut place : Std.HashMap Name Nat := {}
  for (decl, answer) in tagExt.getState env do
    match place[decl]? with
    | none =>
      place := place.insert decl out.size
      out := out.push (decl, answer)
    | some i =>
      let (_, first) := out[i]!
      let more := answer.questions.filter (!first.questions.contains ·)
      out := out.set! i (decl, { first with questions := first.questions ++ more })
  return out

/-- The attribute `answers`. A tag can be given where the declaration is made
(`@[answers force : all] theorem …`) or afterwards, also for a declaration of an imported module
(`attribute [answers force : all] T`). A declaration that has a tag cannot be tagged again: one
tag names all its questions. -/
initialize registerBuiltinAttribute {
  name := `answers
  descr := "the declaration answers the given questions; the word after the colon says how \
    much it covers, and the words after `assuming` the open hypothesis that it rests on"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "the attribute `answers` is global: it cannot be local or scoped"
    let answer ← Answer.ofSyntax stx
    if (tagExt.getState (← getEnv)).any (·.1 == decl) then
      throwError "`{decl}` has a tag `answers` already; one tag names all its questions"
    modifyEnv (tagExt.addEntry · (decl, answer))
}

/-! ## What uses what -/

/-- The constants that the statement and the proof of a declaration name. -/
def usedBy (info : ConstantInfo) : Array Name :=
  match info.value? (allowOpaque := true) with
  | some value => info.type.getUsedConstants ++ value.getUsedConstants
  | none => info.type.getUsedConstants

/-- A link from a tagged declaration to a tagged declaration that it uses. -/
structure Link where
  /-- The declaration that is used. -/
  target : Name
  /-- Whether the statement or the proof names it. Otherwise it is reached through untagged
  declarations. -/
  direct : Bool
  deriving Inhabited

/-- For every module, whether it is marked in `seed` or imports a marked module, directly or not.
A module stands after the modules that it imports. -/
def importers (env : Environment) (seed : Array Bool) : Array Bool := Id.run do
  let mut marked := seed
  for i in [0:env.header.moduleNames.size] do
    unless marked[i]! do
      for dep in env.header.moduleData[i]!.imports do
        if let some j := env.getModuleIdx? dep.module then
          if marked[j.toNat]! then marked := marked.set! i true
  return marked

/-- The search behind the links. For each declaration of `roots`, and for each untagged
declaration that the search passes, the result has the tagged declarations that it reaches: those
that its statement or its proof names, and those reached from them through untagged declarations
only.

A declaration of a module that imports no module with a tag can use no tagged declaration, so
only the other modules are searched. -/
def reach (env : Environment) (tagSet : Std.HashSet Name) (roots : Array Name) :
    Std.HashMap Name (Array Name) := Id.run do
  -- the modules that hold a tag or import a module with a tag
  let mut seed : Array Bool := Array.replicate env.header.moduleNames.size false
  for decl in tagSet do
    if let some i := env.getModuleIdxFor? decl then seed := seed.set! i.toNat true
  let marked := importers env seed
  let relevant (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some i => marked[i.toNat]!
    | none => true
  -- below c: the tagged declarations reached from c through untagged declarations
  let mut below : Std.HashMap Name (Array Name) := {}
  let mut stack : Array (Name × Bool) := roots.map fun decl => (decl, false)
  while !stack.isEmpty do
    let (c, done) := stack.back!
    stack := stack.pop
    let uses := match env.find? c with
      | some info => (usedBy info).filter fun d => d != c
      | none => #[]
    if done then
      let mut found : Std.HashSet Name := {}
      for d in uses do
        if tagSet.contains d then found := found.insert d
        else if relevant d then
          for t in below.getD d #[] do found := found.insert t
      below := below.insert c found.toArray
    else if !below.contains c then
      below := below.insert c #[]
      stack := stack.push (c, true)
      for d in uses do
        if !tagSet.contains d && relevant d && !below.contains d then
          stack := stack.push (d, false)
  return below

/-- The names of the tagged declarations. -/
def tagSet (env : Environment) : Std.HashSet Name :=
  (tagged env).foldl (fun set (decl, _) => set.insert decl) {}

/-- For each tagged declaration, the tagged declarations that it uses: those that its statement
or its proof names, and those that are reached from them through untagged declarations only. -/
def links (env : Environment) : Array (Name × Array Link) := Id.run do
  let tags := tagged env
  let below := reach env (tagSet env) (tags.map (·.1))
  let mut out := #[]
  for (decl, _) in tags do
    let named : Std.HashSet Name := match env.find? decl with
      | some info => (usedBy info).foldl (fun set d => set.insert d) {}
      | none => {}
    let targets := (below.getD decl #[]).filter (· != decl) |>.qsort Name.lt
    out := out.push (decl, targets.map fun t => { target := t, direct := named.contains t })
  return out

/-! ## Statements that are proved again -/

/-- A statement of an existing theorem that is proved again from other results. -/
structure Recovery where
  /-- The theorem whose statement is proved again. -/
  target : Name
  /-- The constants that the new proof names. -/
  uses : Array Name
  deriving Inhabited

/-- The statements that the current module proves again, in their order. Those of an imported
module are read from the module (`Questions.recovered`). -/
initialize recoveryExt : SimplePersistentEnvExtension Recovery (Array Recovery) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun _ => #[]
  }

/-- The statements that are proved again, each with the module that proves it again: those of the
imported modules in the order of the modules, then those of the current module. -/
def recovered (env : Environment) : Array (Name × Recovery) := Id.run do
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    for entry in PersistentEnvExtension.getModuleEntries recoveryExt env i do
      out := out.push (env.header.moduleNames[i]!, entry)
  for entry in recoveryExt.getState env do
    out := out.push (env.header.mainModule, entry)
  return out

/-- For each statement that is proved again: the module that proves it again, the theorem that
has the statement, and the tagged declarations that the new proof rests on (those that it names,
and those reached from the declarations that it names through untagged declarations only). -/
def recoveredLinks (env : Environment) : Array (Name × Name × Array Link) := Id.run do
  let tags := tagSet env
  let entries := recovered env
  let roots := entries.foldl (fun all (_, entry) => all ++ entry.uses.filter (!tags.contains ·)) #[]
  let below := reach env tags roots
  let mut out := #[]
  for (module, entry) in entries do
    let mut found : Std.HashMap Name Bool := {}
    for d in entry.uses do
      if tags.contains d then found := found.insert d true
      else
        for t in below.getD d #[] do
          unless found.contains t do found := found.insert t false
    let targets := found.toArray.filter (·.1 != entry.target) |>.qsort (Name.lt ·.1 ·.1)
    out := out.push (module, entry.target, targets.map fun (t, direct) => { target := t, direct })
  return out

/-- The first declaration of `starts` that uses `target`, directly or through other
declarations. Only the declarations of the module of `target` and of the modules that import it
can use it, so the search stays inside them. -/
def firstUser (env : Environment) (target : Name) (starts : Array Name) : Option Name := Id.run do
  let home := env.getModuleIdxFor? target
  let mut seed : Array Bool := Array.replicate env.header.moduleNames.size false
  if let some i := home then seed := seed.set! i.toNat true
  let marked := importers env seed
  let relevant (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some i => home.isSome && marked[i.toNat]!
    | none => true
  let mut seen : Std.HashSet Name := {}
  for start in starts do
    let mut stack := #[start]
    while !stack.isEmpty do
      let c := stack.back!
      stack := stack.pop
      if c == target then return some start
      if seen.contains c || !relevant c then continue
      seen := seen.insert c
      if let some info := env.find? c then
        for d in usedBy info do stack := stack.push d
  return none

/-- `recovers T := proof` proves the statement of the existing theorem `T` again, with `proof`,
and records that the statement follows from the declarations that `proof` names. It is the form
of a relation "the older theorem `T` is a case of a more general theorem": the term
`proof` applies the general theorem.

The command adds no declaration. It elaborates `proof` against the statement of `T` and checks
the result in the kernel, as for a theorem. It fails if the proof uses `T` itself, directly or
through other declarations, or rests on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`. A doc comment before the command says in words what the relation is.
`#questions` lists `T` with the tagged declarations that the proof rests on. -/
syntax (name := recoversCmd) (docComment)? "recovers " ident " := " term : command

/-- The elaborator of `recovers`. It checks that the target is a theorem, elaborates the new proof
against its statement, refuses a proof that uses the target itself, checks the proof in the kernel
in a copy of the environment that is not kept, refuses an axiom other than `propext`,
`Classical.choice` and `Quot.sound`, and records the target with the constants that the proof uses.
-/
@[command_elab recoversCmd] def elabRecovers : CommandElab := fun stx => do
  let id := stx[2]
  let proof := stx[4]
  let target ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let info ← getConstInfo target
  unless info matches .thmInfo _ do
    throwErrorAt id "`{target}` is no theorem"
  let value ← liftTermElabM <| Term.withLevelNames info.levelParams do
    let value ← Term.elabTermEnsuringType proof info.type
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars value
  -- an error of the elaboration has been reported
  if value.hasSyntheticSorry then return
  if value.hasMVar then
    throwErrorAt proof "the proof leaves a part open"
  let uses := value.getUsedConstants
  let env ← getEnv
  if let some user := firstUser env target uses then
    throwErrorAt proof "the proof uses `{target}` itself{
      if user == target then "" else s!", through `{user}`"}"
  -- the kernel check, in a copy of the environment that is not kept
  let opts ← getOptions
  let name := target ++ `recovered
  let decl := Declaration.thmDecl {
    name, levelParams := info.levelParams, type := info.type, value }
  let checked ← match env.addDeclCore (Core.getMaxHeartbeats opts).toUSize
      (maxRecDepth.get opts).toUSize decl none with
    | .ok checked => pure checked
    | .error ex => throwKernelException ex
  for ax in ← withEnv checked (collectAxioms name) do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
      throwErrorAt proof "the proof rests on the axiom `{ax}`"
  modifyEnv (recoveryExt.addEntry · { target, uses })

/-! ## The commands -/

/-- The module of a declaration, or the module being elaborated. -/
def moduleOf (env : Environment) (decl : Name) : Name :=
  match env.getModuleIdxFor? decl with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.header.mainModule

/-- The name of a declaration as its module writes it: a private declaration without the prefix
that Lean gives it. -/
def shown (decl : Name) : String := toString (privateToUserName decl)

/-- The kind of a declaration in one word. -/
def kindOf (env : Environment) (decl : Name) : String :=
  match env.find? decl with
  | some (.thmInfo _) => "theorem"
  | some (.defnInfo _) => "definition"
  | some (.inductInfo _) => "structure"
  | some _ => "declaration"
  | none => "unknown"

/-- `#questions` lists every declared question with the declarations tagged for it, the scope of
each with the open hypothesis of a conditional one (`assuming …`) and the tagged declarations
that it uses (`direct` when its statement or proof names them), and then the statements that
`recovers` proved again, each with the tagged declarations that its new proof rests on.
`#questions q` lists the question `q` only, without the second part. -/
syntax (name := questionsCmd) "#questions" (ppSpace questionId)? : command

/-- The elaborator of `#questions`. It refuses a name that is no declared question and logs the
questions with their tagged declarations and links and, when no question is named, the statements
proved again. -/
@[command_elab questionsCmd] def elabQuestions : CommandElab := fun stx => do
  let env ← getEnv
  let only? := if stx[1].isNone then none else some (idOf stx[1][0])
  if let some q := only? then
    unless (questions env).any (·.id == q) do
      throwErrorAt stx[1] "`{q}` is no declared question"
  let tags := tagged env
  let table : Std.HashMap Name (Array Link) :=
    (links env).foldl (fun map (decl, ls) => map.insert decl ls) {}
  let mut lines : Array String := #[]
  for q in questions env do
    if only?.isSome && only? != some q.id then continue
    lines := lines.push s!"{q.id}: {q.text}"
    for (decl, answer) in tags do
      if answer.questions.contains q.id then
        let assuming := if answer.assuming.isEmpty then "" else s!", assuming {answer.assuming}"
        lines := lines.push s!"  {shown decl} ({answer.scope}{assuming})"
        for link in table.getD decl #[] do
          lines := lines.push
            s!"    uses {shown link.target}{if link.direct then " (direct)" else ""}"
  if only?.isNone then
    for (module, target, from?) in recoveredLinks env do
      lines := lines.push s!"proved again in {module}: {shown target}"
      for link in from? do
        lines := lines.push
          s!"    from {shown link.target}{if link.direct then " (direct)" else ""}"
  logInfo ("\n".intercalate lines.toList)

/-- The record of the questions, the tags and the links as JSON: `questions` (`id`, `text`),
`answers` (`name`, `kind`, `module`, `questions`, `scope`, `assuming`: the open hypothesis of a
conditional statement in words, or null, and `uses` with `name` and `direct`)
and `recovered` (`name`, `module`, the module `in` which the statement is proved again, `from`
with `name` and `direct`, and `names`: the declarations that the new proof names and that stand
in a library with tagged declarations, for an audit of what is used; these are full names, so a
private declaration keeps the prefix that Lean gives it). -/
def record (env : Environment) : Json :=
  let table : Std.HashMap Name (Array Link) :=
    (links env).foldl (fun map (decl, ls) => map.insert decl ls) {}
  -- the first components of the modules with tagged declarations: `NavierStokes`
  let homes : Array Name := (tagged env).foldl (fun all (decl, _) =>
    let home := (moduleOf env decl).getRoot
    if all.contains home then all else all.push home) #[]
  let named : Std.HashMap (Name × Name) (Array Name) :=
    (recovered env).foldl (fun map (module, entry) =>
      let key := (module, entry.target)
      map.insert key (map.getD key #[] ++
        (entry.uses.filter fun d => homes.contains (moduleOf env d).getRoot).qsort Name.lt)) {}
  Json.mkObj [
    ("questions", Json.arr <| (questions env).map fun q =>
      Json.mkObj [("id", q.id), ("text", q.text)]),
    ("answers", Json.arr <| (tagged env).map fun (decl, answer) =>
      Json.mkObj [
        ("name", shown decl),
        ("kind", kindOf env decl),
        ("module", toString (moduleOf env decl)),
        ("questions", Json.arr <| answer.questions.map Json.str),
        ("scope", toString answer.scope),
        ("assuming", if answer.assuming.isEmpty then Json.null else answer.assuming),
        ("uses", Json.arr <| (table.getD decl #[]).map fun link =>
          Json.mkObj [("name", shown link.target), ("direct", link.direct)])]),
    ("recovered", Json.arr <| (recoveredLinks env).map fun (module, target, from?) =>
      Json.mkObj [
        ("name", shown target),
        ("module", toString (moduleOf env target)),
        ("in", toString module),
        ("from", Json.arr <| from?.map fun link =>
          Json.mkObj [("name", shown link.target), ("direct", link.direct)]),
        ("names", Json.arr <| (named.getD (module, target) #[]).map fun d =>
          Json.str (toString d))])]

/-- `#questions_json "file"` writes the questions, the tagged declarations and their links to the
file as JSON (see `Questions.record`). The path is relative to the folder in which Lean runs. -/
syntax (name := questionsJson) "#questions_json " str : command

/-- The elaborator of `#questions_json`. It writes `Questions.record` of the present environment to
the file and logs how many tagged declarations and statements proved again it wrote. -/
@[command_elab questionsJson] def elabQuestionsJson : CommandElab := fun stx => do
  let some path := stx[1].isStrLit? | throwUnsupportedSyntax
  let json := record (← getEnv)
  IO.FS.writeFile path (json.pretty 100 ++ "\n")
  let count := (tagged (← getEnv)).size
  let again := (recovered (← getEnv)).size
  logInfo s!"{count} tagged declarations and {again} statements proved again written to {path}"

end Questions
