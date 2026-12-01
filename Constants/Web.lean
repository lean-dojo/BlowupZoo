/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Cert.Reduce
public meta import CAS.Elaboration.RealExpression
public meta import CAS.Expr.RationalEvaluation
public meta import CAS.Expr.Rendering
public meta import CAS.Expr.Substitution
public meta import Questions.Answers

/-!
# The web of constants: constants, their sources, derivations and conditions

## Motivation

A proof that a solution blows up carries many numbers: an exponent, a number of cycles, a start
time, the constants of a bootstrap and the smallness conditions that close it. They depend on
each other, and a better value of one gives better values of others or more room in a condition.
Which value of each constant does the library prove, which value does a paper print, and what
follows when one of them improves? This module lets the Lean sources say what the constants are
and which theorems link them, so that a program can compute the answers and prove them
(`Constants.Propagate`).

## The idea

A constant has a name, a sentence, a direction and, when it has a meaning in Lean, a predicate
`holds : ℝ → Prop`: `holds v` says that `v` is a valid bound. For an upper bound (`upper`) a
smaller value is better and `holds` is closed upward; for a lower bound (`lower`) a larger value
is better and `holds` is closed downward. `register_constant` takes a real term `t`, read as
`fun v ↦ t ≤ v` for an upper bound and `fun v ↦ v ≤ t` for a lower bound, or the predicate
itself. It defines `‹id›.holds` and proves `‹id›.mono`, the monotonicity.

A value comes from a source: a citation, a value that a paper prints, an estimate, or a theorem
`holds v` tagged `@[bounds id]`. Printed and estimated values are sources, not proofs.

A derivation is a theorem `∀ xs, hyps → holds_c e`, tagged `@[derives c]`. Every real binder is
a variable. A hypothesis `holds_d x` for a registered constant `d` makes the variable `x` the
value of the input `d`; `holds_d t` for a closed term `t` asks for a value of `d` at least as good
as `t`; every other hypothesis is a relation `≤`, `<`, `≥`, `>`, `=` or `≠` between real
expressions of the variables (a side condition). A variable that carries no input is a free
parameter, which the proof may choose; the side conditions give its admissible range. A
condition has a meaning too, a proposition `Q` (`‹id›.holds`), and a theorem `∀ xs, hyps → Q`
tagged `@[closes k]` makes it hold: the reading stops at `Q`, so the binders of `Q` itself are not
read, its last side condition is the inequality that closes the argument, and its margin is the
difference of the two sides of that inequality. The expressions are read into SymLean's
`CAS.Verified.Expr` by its reifier `CAS.Elaboration.RealExpression.reify`. A relation that a
paper prints but that Lean does not prove is written with `printed_derivation` or
`printed_condition` and is never certified.

A tag is refused when its theorem rests on an axiom other than `propext`, `Classical.choice` and
`Quot.sound` (`sorryAx` included), except that a theorem whose certificates were checked by
compiled code, as in the fast certificate profile, is left out with a message. A constant or a
condition may say under which hypothesis its values mean something (`assuming`): a bound for every
object of a kind that Lean knows no instance of is proved, and holds vacuously as long as no
instance is known. A source may also be a value chosen for a check (`chosen`), which is recorded
and never used as a value. Every module that registers something records the digest of its
source text, so that a reader of the record can tell whether the record was written from the
sources as they are.

## Main results

This module proves no theorem. It defines:

* `register_constant id "sentence" upper|lower [unit "u"] [assuming "h"] [mono proof] [:= t]`:
  the command that declares a constant, with `id.holds` and `id.mono` when it has a meaning `t` in
  Lean.
* `register_condition id "sentence" [assuming "h"] [:= Q]`: the command that declares a
  condition, with `id.holds` when it has a meaning `Q` in Lean.
* `constant_source id "citation"`, `constant_source id "citation" printed := v`,
  `constant_source id "note" estimated := v` and `constant_source id "note" chosen := v`: a
  citation, a printed value, an estimated value and a value chosen for a check.
* `@[bounds c]`, `@[derives c]`, `@[closes k]`: the attributes, at the theorem or later from any
  module (`attribute [derives c] T`).
* `printed_derivation c "citation" (x : d) … := e` and
  `printed_condition k "citation" (x : d) … : a < b`: relations that a paper prints.
* `Constants.read`: the reading of a statement into inputs, parameters and side conditions.
* `Constants.shared`: the fragment of `CAS.Verified.Expr` that the scalar real expressions of the
  numerical-certificate language of Jaume de Dios also have.

## Relations

The expressions are `CAS.Verified.Expr` of SymLean, read by its reifier, so the web adds no
expression language; its numerical checks are those of `CAS.Cert` (`Constants.Propagate`). The
tags work as the tags `answers` of `Questions.Answers` do, with one store per kind, and the
module and the name of a declaration are those of `Questions.moduleOf` and `Questions.shown`.

## What stays open

The variables of a statement are real numbers; a natural-number parameter (an order of
derivatives, a number of cycles) is fixed by a lemma or read as a real constant. The meaning of a
constant is checked only through the statements that use it: two constants with the same
predicate cannot be told apart, and a hypothesis that is a bound of both is refused. The
sentence, the direction of a printed constant, the hypothesis of `assuming` and the citations
are not checked.
-/

public meta section

open Lean Meta Elab Command

namespace Constants

/-! ## Expressions -/

/-- The expressions of the web: SymLean's verified real expressions, whose variable `i` is the
`i`-th real variable of a statement. -/
abbrev Tree := CAS.Verified.Expr ℕ

/-- Whether a tree stays in the fragment that `CAS.Verified.Expr` shares with the real scalar
expressions of the numerical-certificate language of Jaume de Dios (`NumericalCertificates.Expr`
at the kind `real`): natural, integer and rational numerals, `π`, `e` (written `exp 1` there),
variables, `+`, `-`, `*`, `/`, negation, natural powers, `sin`, `cos`, `exp`, `log` and `sqrt`.
The constructors `atan`, `asin`, `acos` and `rpow` are outside it. -/
def shared : Tree → Bool
  | .nat _ | .int _ | .rat _ _ | .pi | .e | .var _ => true
  | .atan _ | .asin _ | .acos _ | .rpow _ _ => false
  | .add a b | .mul a b | .sub a b | .div a b => shared a && shared b
  | .neg a | .pow a _ | .sin a | .cos a | .exp a | .log a | .sqrt a => shared a

/-- A tree as text, with the names `names` for its variables. -/
def render (names : Array String) (t : Tree) : String :=
  CAS.Verified.Expr.renderWith (fun i ↦ names[i]?.getD s!"x{i}") t

/-- The exact rational value of a closed tree, when it has one. -/
def exact? (t : Tree) : Option ℚ := CAS.Verified.Expr.evalRat? (fun _ ↦ 0) t

/-! ## Constants, conditions and sources -/

/-- Which way the values of a constant improve. -/
inductive Direction where
  /-- The values are upper bounds, and a smaller one is better. -/
  | upper
  /-- The values are lower bounds, and a larger one is better. -/
  | lower
  deriving Inhabited, BEq

/-- The direction in one word. -/
def Direction.word : Direction → String
  | .upper => "upper"
  | .lower => "lower"

/-- A constant of the web. -/
structure Constant where
  /-- The name of the constant, as the tags write it. -/
  id : Name
  /-- What the constant is, in one sentence. -/
  text : String
  /-- Whether its values are upper or lower bounds. -/
  direction : Direction
  /-- Its unit, or the empty string. -/
  unit : String := ""
  /-- The predicate `ℝ → Prop` whose value at `v` says that `v` is a valid bound, when the
  constant has a meaning in Lean. -/
  holds : Option Name := none
  /-- The theorem that `holds` is closed in the direction of the constant. -/
  mono : Option Name := none
  /-- The hypothesis under which the values mean something, or the empty string. -/
  assuming : String := ""
  /-- The module of the registration. -/
  module : Name
  /-- The line of the registration. -/
  line : Nat
  deriving Inhabited

/-- A condition of the web: an inequality that an argument needs. -/
structure Condition where
  /-- The name of the condition, as the tags write it. -/
  id : Name
  /-- What the condition says, in one sentence. -/
  text : String
  /-- The proposition that the condition says, when it has a meaning in Lean. -/
  holds : Option Name := none
  /-- The hypothesis under which the condition means something, or the empty string. -/
  assuming : String := ""
  /-- The module of the registration. -/
  module : Name
  /-- The line of the registration. -/
  line : Nat
  deriving Inhabited

/-- What a source of a value is. -/
inductive SourceKind where
  /-- A citation: where the constant appears, without a value. -/
  | paper
  /-- A value that a paper prints: a source, not a proof. -/
  | printed
  /-- A value that is estimated, for instance by a computation outside Lean. -/
  | estimated
  /-- A value chosen for a check, not a value of the quantity: recorded, never used as a value. -/
  | chosen
  /-- A theorem `holds v` of Lean. -/
  | proved
  deriving Inhabited, BEq

/-- The kind of a source in one word. -/
def SourceKind.word : SourceKind → String
  | .paper => "paper"
  | .printed => "printed"
  | .estimated => "estimated"
  | .chosen => "chosen"
  | .proved => "proved"

/-- How `propagate_constants` proved a value or a condition: the theorem of the relation, the
theorems of the values of its inputs, and the values chosen for its parameters. -/
structure Via where
  /-- The theorem of the derivation or of the condition. -/
  relation : Name
  /-- The theorems of the values of the inputs, in the order of the inputs. -/
  inputs : Array Name
  /-- The parameters, by name, and the values chosen for them. -/
  params : Array (String × Tree)
  deriving Inhabited

/-- A source of a value of a constant. -/
structure Source where
  /-- The constant. -/
  constant : Name
  /-- What the source is. -/
  kind : SourceKind
  /-- The value, a closed tree; none for a citation. -/
  value : Option Tree := none
  /-- The citation or the note; empty for a theorem. -/
  text : String := ""
  /-- The value as the command writes it, or the empty string. -/
  written : String := ""
  /-- The theorem, for a proved value. -/
  decl : Option Name := none
  /-- How `propagate_constants` proved it, for a value that it proved. -/
  via : Option Via := none
  /-- The module of the registration. -/
  module : Name
  /-- The line of the registration, or `0` for a theorem (whose place is its own). -/
  line : Nat := 0
  deriving Inhabited

/-! ## Derivations and conditions -/

/-- A relation between two real expressions; `≥` and `>` are written as `≤` and `<` with the
sides exchanged. -/
inductive Rel where
  /-- `≤`. -/
  | le
  /-- `<`. -/
  | lt
  /-- `=`. -/
  | eq
  /-- `≠`. -/
  | ne
  deriving Inhabited, BEq

/-- The symbol of a relation. -/
def Rel.symbol : Rel → String
  | .le => "≤"
  | .lt => "<"
  | .eq => "="
  | .ne => "≠"

/-- A numerical hypothesis `lhs rel rhs` in the variables of a statement. -/
structure Side where
  /-- The left side. -/
  lhs : Tree
  /-- The relation. -/
  rel : Rel
  /-- The right side. -/
  rhs : Tree
  deriving Inhabited

/-- A real variable of a statement: its name and the constant whose value it carries. A variable
without a constant is a free parameter. -/
structure Var where
  /-- The name of the binder. -/
  name : String
  /-- The input constant whose value the variable is. -/
  constant : Option Name := none
  deriving Inhabited

/-- A hypothesis `holds_d v` on an input constant `d`: `v` is a variable, or a closed value that
the value of `d` must be at least as good as. -/
structure Input where
  /-- The input constant. -/
  constant : Name
  /-- The variable that is its value. -/
  var : Option Nat := none
  /-- The closed value that the hypothesis names, when it names no variable. -/
  fixed : Option Tree := none
  deriving Inhabited

/-- What a binder of a statement is: the real variable `i`, the input `j` or the side `k`. -/
inductive Role where
  /-- A real variable. -/
  | var (index : Nat)
  /-- A hypothesis on an input constant. -/
  | input (index : Nat)
  /-- A side condition. -/
  | side (index : Nat)
  deriving Inhabited

/-- Whether a relation gives a value of a constant or makes a condition hold. -/
inductive Kind where
  /-- A derivation of a value of a constant. -/
  | derivation
  /-- A condition that holds. -/
  | condition
  deriving Inhabited, BEq

/-- The kind of a relation in one word. -/
def Kind.word : Kind → String
  | .derivation => "derivation"
  | .condition => "condition"

/-- A derivation or a condition, read from a theorem or printed. -/
structure Relation where
  /-- A derivation or a condition. -/
  kind : Kind
  /-- The constant that a derivation bounds, or the condition. -/
  target : Name
  /-- The theorem; none for a printed relation. -/
  decl : Option Name := none
  /-- The real variables. -/
  vars : Array Var
  /-- What each binder of the theorem is, in order. -/
  roles : Array Role := #[]
  /-- The inputs. -/
  inputs : Array Input
  /-- The side conditions. -/
  sides : Array Side := #[]
  /-- The expression that a derivation gives for its target. -/
  output : Option Tree := none
  /-- The side condition that closes a condition: the last one. -/
  closing : Option Nat := none
  /-- The citation of a printed relation. -/
  citation : String := ""
  /-- The module of the registration. -/
  module : Name
  /-- The line of a printed relation, or `0` for a theorem. -/
  line : Nat := 0
  deriving Inhabited

/-- A theorem of `propagate_constants` that a condition holds. -/
structure Closing where
  /-- The condition. -/
  condition : Name
  /-- The theorem. -/
  decl : Name
  /-- The margin at the values of the proof. -/
  margin : Float
  /-- How it was proved. -/
  via : Via
  deriving Inhabited

/-! ## The stores -/

/-- The constants of the imported modules and of the current one, in the order of registration. -/
initialize constantExt : SimplePersistentEnvExtension Constant (Array Constant) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries ↦ entries.foldl (· ++ ·) #[]
  }

/-- The conditions, in the order of registration. -/
initialize conditionExt : SimplePersistentEnvExtension Condition (Array Condition) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries ↦ entries.foldl (· ++ ·) #[]
  }

/-- The sources, in the order of registration. -/
initialize sourceExt : SimplePersistentEnvExtension Source (Array Source) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries ↦ entries.foldl (· ++ ·) #[]
  }

/-- The derivations and conditions, in the order of registration. -/
initialize relationExt : SimplePersistentEnvExtension Relation (Array Relation) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries ↦ entries.foldl (· ++ ·) #[]
  }

/-- The theorems of `propagate_constants` that conditions hold. -/
initialize closingExt : SimplePersistentEnvExtension Closing (Array Closing) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries ↦ entries.foldl (· ++ ·) #[]
  }

/-- The modules that registered something, each with the digest of its source text when it was
elaborated. -/
initialize digestExt : SimplePersistentEnvExtension (Name × String) (Array (Name × String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries ↦ entries.foldl (· ++ ·) #[]
  }

/-- The registered constants. -/
def constants (env : Environment) : Array Constant := constantExt.getState env

/-- The registered conditions. -/
def conditions (env : Environment) : Array Condition := conditionExt.getState env

/-- The registered sources. -/
def sources (env : Environment) : Array Source := sourceExt.getState env

/-- The registered derivations and conditions. -/
def relations (env : Environment) : Array Relation := relationExt.getState env

/-- The theorems that conditions hold. -/
def closings (env : Environment) : Array Closing := closingExt.getState env

/-- The modules that registered something, with the digests of their source texts. -/
def digests (env : Environment) : Array (Name × String) := digestExt.getState env

/-- The FNV-1a digest (64 bits, in sixteen hexadecimal digits) of the UTF-8 bytes of a text: what
the record stamps a source file with, and what a reader of the record computes again. -/
def digest (text : String) : String :=
  let h := text.toUTF8.foldl (fun (h : UInt64) (b : UInt8) ↦ (h ^^^ b.toUInt64) * 1099511628211)
    14695981039346656037
  let hex := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - hex.length) ++ hex

/-- Records the digest of the source text of the current module, once per module. -/
def noteModule : CoreM Unit := do
  let env ← getEnv
  let module := env.header.mainModule
  unless (digests env).any (·.1 == module) do
    modifyEnv (digestExt.addEntry · (module, digest (← getFileMap).source))

/-- Whether an axiom is one of the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/
def standardAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

/-- Fails when the declaration `decl` rests on an axiom other than the three standard ones, for
instance on `sorryAx`. -/
def checkAxioms (decl : Name) : CoreM Unit := do
  let extra := (← collectAxioms decl).filter (!standardAxiom ·)
  unless extra.isEmpty do
    throwError "`{decl}` rests on {extra.toList}, beyond propext, Classical.choice and Quot.sound"

/-- Whether an axiom is one that SymLean adds for a certificate checked by compiled code, which
happens in the fast certificate profile (`cega.nativeCertificates`, for `cega [fast]` and the
tests of `cert_eval`): its name is `‹declaration›._native.cegaFast.ax_…`. -/
def fastCertificateAxiom (name : Name) : Bool :=
  name.components.contains `_native && name.components.contains `cegaFast

/-- The axiom check of a tag: `true` when `decl` rests on the three standard axioms only. When it
rests besides only on axioms of certificates checked by compiled code (`fastCertificateAxiom`),
the tag is left out with a message and the answer is `false`: the web is certified in the kernel
profile only, and a build in the fast profile leaves out what rests on compiled code. On any other
axiom, `sorryAx` included, the tag fails. -/
def tagAxiomsAllowed (decl : Name) : CoreM Bool := do
  let extra := (← collectAxioms decl).filter (!standardAxiom ·)
  if extra.isEmpty then return true
  if extra.all fastCertificateAxiom then
    logInfo m!"`{decl}` rests on certificates checked by compiled code (the fast certificate \
      profile), so its tag is left out: the web of constants is certified in the kernel profile"
    return false
  throwError "`{decl}` rests on {extra.toList}, beyond propext, Classical.choice and Quot.sound"

/-- The constant `id`, if it is registered. -/
def constant? (env : Environment) (id : Name) : Option Constant :=
  (constants env).find? (·.id == id)

/-- The condition `id`, if it is registered. -/
def condition? (env : Environment) (id : Name) : Option Condition :=
  (conditions env).find? (·.id == id)

/-- The constant `id`, or an error. -/
def constantFor (id : Name) : CoreM Constant := do
  let some c := constant? (← getEnv) id
    | throwError "`{id}` is no registered constant; declare it with `register_constant`"
  return c

/-! ## Reading statements -/

/-- The tree of a real term in the variables `vars`, read by SymLean's reifier. The term may use
numerals, decimal literals, `π`, `+`, `-`, `*`, `/`, `⁻¹`, natural and real powers and the
elementary functions of `CAS.Verified.Expr`; any other quantity is an error, also a definition,
which is not unfolded: a named quantity of a statement is a registered constant. -/
def treeOf (vars : Array Lean.Expr) (t : Lean.Expr) : MetaM Tree := do
  let r ← try
      CAS.Elaboration.RealExpression.reify
        { operation := "the web of constants", coordinates := vars, rationalLiterals := true,
          unfoldLocal := false } t
    catch e => throwError "the term{indentExpr t}\nis no expression of numbers and of the real \
      variables of the statement: {e.toMessageData}"
  if vars.size < r.coordinates.size then
    throwError "the term{indentExpr t}\ncontains{indentExpr r.coordinates[vars.size]!}\n\
      which is neither a number nor a real variable of the statement"
  let some expr ← r.toVerifiedExpr?
    | throwError "the term{indentExpr t}\nhas a power whose exponent is not a numeral"
  return CAS.Verified.Expr.mapVars (fun i ↦ .var i.val) expr

/-- The relation `rel`, the left side and the right side of a proposition `a rel b` between real
numbers, if it is one. -/
def relOf? (p : Lean.Expr) : MetaM (Option (Rel × Lean.Expr × Lean.Expr)) := do
  let p := (← instantiateMVars p).consumeMData
  let real (α : Lean.Expr) : MetaM Bool := return (← whnfR α).isConstOf ``Real
  match_expr p with
  | LE.le α _ a b => return if (← real α) then some (.le, a, b) else none
  | LT.lt α _ a b => return if (← real α) then some (.lt, a, b) else none
  | GE.ge α _ a b => return if (← real α) then some (.le, b, a) else none
  | GT.gt α _ a b => return if (← real α) then some (.lt, b, a) else none
  | Eq α a b => return if (← real α) then some (.eq, a, b) else none
  | Ne α a b => return if (← real α) then some (.ne, a, b) else none
  | _ => return none

/-- The value `v` when the proposition `p` is `holds v` for the constant `c`, up to reducible
definitions. -/
def matchHolds? (c : Constant) (p : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some holds := c.holds | return none
  let v ← mkFreshExprMVar (mkConst ``Real)
  let saved ← saveState
  let matched ← withReducible (isDefEq (mkApp (mkConst holds) v) p)
  let value ← instantiateMVars v
  saved.restore
  return if matched && !value.hasExprMVar then some value else none

/-- A statement `∀ xs, hyps → body` read for the web. -/
structure Reading where
  /-- The real variables, as free variables. -/
  fvars : Array Lean.Expr
  /-- The real variables, with the constants whose values they carry. -/
  vars : Array Var
  /-- What each binder is. -/
  roles : Array Role
  /-- The inputs. -/
  inputs : Array Input
  /-- The side conditions. -/
  sides : Array Side
  /-- The conclusion. -/
  body : Lean.Expr

/-- `telescope type stop k` passes to `k` the binders of `type` and the rest, as
`forallTelescope` does, but stops before the first rest that `stop` accepts. -/
partial def telescope {α : Type} (type : Lean.Expr) (stop : Lean.Expr → MetaM Bool)
    (k : Array Lean.Expr → Lean.Expr → MetaM α) : MetaM α :=
  go type #[]
where
  /-- The binders found so far are `xs`, and `t` is the rest. -/
  go (t : Lean.Expr) (xs : Array Lean.Expr) : MetaM α := do
    if ← stop t then return ← k xs t
    match t.consumeMData with
    | .forallE name domain body info =>
      withLocalDecl name info domain fun x ↦ go (body.instantiate1 x) (xs.push x)
    | _ => k xs t

/-- `read decl type stop k` reads the statement `type` of `decl` and passes the reading to `k`,
inside the binders of the statement; the binders end before the first rest that `stop` accepts,
which is the conclusion. Every binder must be a real variable or a hypothesis. A hypothesis that
is `holds v` of exactly one registered constant is an input: `v` is a real variable, which then
carries the value of that constant, or a closed term. Every other hypothesis must be a relation
between real expressions of the variables. -/
def read {α : Type} (decl : Name) (type : Lean.Expr) (stop : Lean.Expr → MetaM Bool)
    (k : Reading → MetaM α) : MetaM α :=
  telescope type stop fun xs body ↦ do
    let known := constants (← getEnv)
    let mut fvars : Array Lean.Expr := #[]
    for x in xs do
      if (← whnfR (← inferType x)).isConstOf ``Real then fvars := fvars.push x
    let mut carriers : Array (Option Name) := Array.replicate fvars.size none
    let mut roles : Array Role := #[]
    let mut inputs : Array Input := #[]
    let mut sides : Array Side := #[]
    for x in xs do
      if let some i := fvars.findIdx? (· == x) then
        roles := roles.push (.var i)
        continue
      let type ← inferType x
      unless ← isProp type do
        throwError "`{decl}`: the binder `{x}` of type{indentExpr type}\nis neither a real \
          variable nor a hypothesis"
      let found ← known.filterMapM fun c ↦ return (← matchHolds? c type).map (c, ·)
      if 1 < found.size then
        throwError "`{decl}`: the hypothesis{indentExpr type}\nis a bound of more than one \
          constant: {found.map (·.1.id)}"
      if let some (c, v) := found[0]? then
        if let some i := fvars.findIdx? (· == v) then
          if let some other := carriers[i]! then
            throwError "`{decl}`: the variable `{v}` is the value of both `{other}` and `{c.id}`"
          carriers := carriers.set! i (some c.id)
          inputs := inputs.push { constant := c.id, var := some i }
        else if v.hasFVar then
          throwError "`{decl}`: in the hypothesis{indentExpr type}\nthe value of `{c.id}` is \
            neither a variable nor a closed term"
        else
          inputs := inputs.push { constant := c.id, fixed := some (← treeOf #[] v) }
        roles := roles.push (.input (inputs.size - 1))
      else
        let some (rel, a, b) ← relOf? type
          | throwError "`{decl}`: the hypothesis{indentExpr type}\nis neither a bound of a \
              registered constant nor a relation between real numbers"
        sides := sides.push { lhs := ← treeOf fvars a, rel, rhs := ← treeOf fvars b }
        roles := roles.push (.side (sides.size - 1))
    let vars ← (fvars.zip carriers).mapM fun (x, c) ↦ do
      let name := (← x.fvarId!.getUserName).eraseMacroScopes.toString
      return ({ name := name, constant := c } : Var)
    k { fvars := fvars, vars := vars, roles := roles, inputs := inputs, sides := sides,
        body := body }

/-! ## Commands -/

/-- The first atom or identifier of a piece of syntax, as text: the word of a keyword that is not
reserved, such as `upper`. -/
partial def wordOf : Syntax → String
  | .atom _ word => word
  | .ident _ raw _ _ => raw.toString
  | .node _ _ args => args.foldl (fun found arg ↦ if found.isEmpty then wordOf arg else found) ""
  | .missing => ""

/-- The line of a piece of syntax in the current file. -/
def lineOf (stx : Syntax) : CommandElabM Nat := do
  let some pos := stx.getPos? | return 0
  return ((← getFileMap).toPosition pos).line

/-- The direction of a constant, `upper` or `lower`. -/
syntax direction := &"upper" <|> &"lower"

/-- `register_constant id "sentence" upper := t` declares the constant `id`, whose values are
upper bounds (`lower` for lower bounds). With a real term `t`, a value `v` means `t ≤ v` (`v ≤ t`
for a lower bound); with a predicate `t : ℝ → Prop`, it means `t v`, and `t` must be closed
upward (downward for a lower bound). The command then defines `id.holds`, the predicate, and
proves `id.mono`, the monotonicity, by the proof after `mono` or by a short search. Without `:=`
the constant has no meaning in Lean: it can have printed and estimated values and printed
relations only. `unit "u"` gives its unit, and `assuming "h"` the hypothesis under which its
values mean something, for instance that an object of a kind of which Lean knows no instance
exists. A constant can be registered once. -/
syntax (name := registerConstant) "register_constant " ident ppSpace str ppSpace direction
  (ppSpace &"unit" ppSpace str)? (ppSpace &"assuming" ppSpace str)?
  (ppSpace &"mono" ppSpace term:max)? (" := " term)? : command

/-- The elaborator of `register_constant`. It refuses a constant that is registered already; when a
meaning is given it defines `id.holds`, proves `id.mono` and gives both a docstring; then it adds
the constant to the web with its module and line. -/
@[command_elab registerConstant] def elabRegisterConstant : CommandElab := fun stx => do
  let id := stx[1].getId.eraseMacroScopes
  let some text := stx[2].isStrLit? | throwUnsupportedSyntax
  let direction := if wordOf stx[3] == "upper" then Direction.upper else .lower
  let unit := if stx[4].isNone then "" else (stx[4][1].isStrLit?).getD ""
  let assuming := if stx[5].isNone then "" else (stx[5][1].isStrLit?).getD ""
  if (constant? (← getEnv) id).isSome then
    throwErrorAt stx[1] "the constant `{id}` is registered already"
  let line ← lineOf stx
  let mut holds := none
  let mut mono := none
  unless stx[7].isNone do
    let t : Term := ⟨stx[7][1]⟩
    let real ← liftTermElabM do
      -- whether `t` elaborates against `type`, with the state restored
      let fits (type : Lean.Expr) : TermElabM Bool := do
        let saved ← saveState
        try
          let _ ← Term.withoutErrToSorry (Term.elabTermEnsuringType t type)
          Term.synthesizeSyntheticMVarsNoPostponing
          saved.restore
          return true
        catch _ =>
          saved.restore
          return false
      if ← fits (mkConst ``Real) then return true
      if ← fits (← mkArrow (mkConst ``Real) (mkSort Level.zero)) then return false
      throwErrorAt t "the meaning of a constant is a real number or a predicate `ℝ → Prop`"
    let holdsName := id ++ `holds
    let monoName := id ++ `mono
    let holdsId := mkIdent (`_root_ ++ holdsName)
    let monoId := mkIdent (`_root_ ++ monoName)
    let body ← if real then
        match direction with
        | .upper => `(fun v : ℝ ↦ $t ≤ v)
        | .lower => `(fun v : ℝ ↦ v ≤ $t)
      else pure t
    elabCommand (← `(command| abbrev $holdsId : ℝ → Prop := $body))
    let monoType ← match direction with
      | .upper => `(∀ v w : ℝ, $holdsId v → v ≤ w → $holdsId w)
      | .lower => `(∀ v w : ℝ, $holdsId v → w ≤ v → $holdsId w)
    let proof : Term ← if !stx[6].isNone then pure ⟨stx[6][1]⟩
      else if real then
        match direction with
        | .upper => `(fun _ _ h hvw ↦ le_trans h hvw)
        | .lower => `(fun _ _ h hvw ↦ le_trans hvw h)
      else `(by
          intro v w hv hvw
          first
            | exact le_trans hv hvw
            | exact le_trans hvw hv
            | exact lt_of_lt_of_le hv hvw
            | exact lt_of_le_of_lt hvw hv
            | (intro x hx
               first
                 | exact hv x (le_trans hvw hx)
                 | exact hv x (le_trans hx hvw)
                 | exact hv x (lt_of_le_of_lt hvw hx)
                 | exact hv x (lt_of_lt_of_le hx hvw)
                 | exact le_trans hvw (hv x hx)
                 | exact le_trans (hv x hx) hvw
                 | exact lt_of_le_of_lt hvw (hv x hx)
                 | exact lt_of_lt_of_le (hv x hx) hvw))
    elabCommand (← `(command| theorem $monoId : $monoType := $proof))
    let bound := match direction with
      | .upper => "an upper bound"
      | .lower => "a lower bound"
    addDocStringCore holdsName s!"`{holdsName} v`: the number `v` is {bound} of the constant \
      `{id}` of the web of constants: {text}"
    addDocStringCore monoName s!"A value of the constant `{id}` stays a value when it gets \
      worse: `{holdsName}` is closed {if direction == .upper then "upward" else "downward"}."
    holds := some holdsName
    mono := some monoName
  let module := (← getEnv).header.mainModule
  liftCoreM noteModule
  modifyEnv (constantExt.addEntry ·
    { id := id, text := text, direction := direction, unit := unit, holds := holds,
      mono := mono, assuming := assuming, module := module, line := line })

/-- `register_condition id "sentence" := Q` declares the condition `id`: an inequality that an
argument needs, whose meaning in Lean is the proposition `Q`. The command defines `id.holds := Q`.
The theorems tagged `@[closes id]` prove `Q`, and the relations of `printed_condition id` say what
a paper needs. Without `:=` the condition has no meaning in Lean and can have printed relations
only. `assuming "h"` gives the hypothesis under which it means something. A condition can be
registered once. -/
syntax (name := registerCondition) "register_condition " ident ppSpace str
  (ppSpace &"assuming" ppSpace str)? (" := " term)? : command

/-- The elaborator of `register_condition`. It refuses a condition that is registered already,
defines `id.holds` with a docstring when a meaning is given, and adds the condition to the web with
its module and line. -/
@[command_elab registerCondition] def elabRegisterCondition : CommandElab := fun stx => do
  let id := stx[1].getId.eraseMacroScopes
  let some text := stx[2].isStrLit? | throwUnsupportedSyntax
  let assuming := if stx[3].isNone then "" else (stx[3][1].isStrLit?).getD ""
  if (condition? (← getEnv) id).isSome then
    throwErrorAt stx[1] "the condition `{id}` is registered already"
  let line ← lineOf stx
  let mut holds := none
  unless stx[4].isNone do
    let q : Term := ⟨stx[4][1]⟩
    let holdsName := id ++ `holds
    elabCommand (← `(command| abbrev $(mkIdent (`_root_ ++ holdsName)) : Prop := $q))
    addDocStringCore holdsName s!"`{holdsName}`: the condition `{id}` of the web of constants \
      holds: {text}"
    holds := some holdsName
  let module := (← getEnv).header.mainModule
  liftCoreM noteModule
  modifyEnv (conditionExt.addEntry ·
    { id := id, text := text, holds := holds, assuming := assuming, module := module,
      line := line })

/-- `constant_source id "citation"` records where the constant `id` appears;
`constant_source id "citation" printed := v` records the value `v` that the citation prints,
`constant_source id "note" estimated := v` an estimated value, and
`constant_source id "note" chosen := v` a value chosen for a check, which is no value of the
quantity and which the computation of the best values never uses. The value is a closed real
term. None of them is a proof: a proved value is a theorem tagged `@[bounds id]`. -/
syntax (name := constantSource) "constant_source " ident ppSpace str
  (ppSpace (&"printed" <|> &"estimated" <|> &"chosen") " := " term)? : command

/-- The elaborator of `constant_source`. It refuses an identifier that is no registered constant and
adds the source to the web: the citation alone, or the printed, estimated or chosen value as a
closed real term with the text as it is written. -/
@[command_elab constantSource] def elabConstantSource : CommandElab := fun stx => do
  let id := stx[1].getId.eraseMacroScopes
  let some text := stx[2].isStrLit? | throwUnsupportedSyntax
  unless (constant? (← getEnv) id).isSome do
    throwErrorAt stx[1] "`{id}` is no registered constant; declare it with `register_constant`"
  let line ← lineOf stx
  let module := (← getEnv).header.mainModule
  liftCoreM noteModule
  if stx[3].isNone then
    modifyEnv (sourceExt.addEntry ·
      { constant := id, kind := .paper, text := text, module := module, line := line })
  else
    let kind := match wordOf stx[3] with
      | "printed" => SourceKind.printed
      | "chosen" => .chosen
      | _ => .estimated
    let value ← liftTermElabM do
      let e ← Term.elabTermEnsuringType stx[3][2] (mkConst ``Real)
      Term.synthesizeSyntheticMVarsNoPostponing
      treeOf #[] (← instantiateMVars e)
    let written := ((stx[3][2].getSubstring? (withLeading := false) (withTrailing := false)).map
      (·.toString)).getD ""
    modifyEnv (sourceExt.addEntry ·
      { constant := id, kind := kind, value := some value, text := text, written := written,
        module := module, line := line })

/-- A variable of a printed relation and the constant whose value it is: `(x : toy.a)`. -/
syntax constantBinder := "(" ident " : " ident ")"

/-- `printed_derivation c "citation" (x : d) (y : e) := expr` records that the citation derives
the value `expr` of the constant `c` from the values `x` of `d` and `y` of `e`. It is a source,
not a proof: the values that it gives are never certified. -/
syntax (name := printedDerivation) "printed_derivation " ident ppSpace str
  (ppSpace constantBinder)* " := " term : command

/-- `printed_condition k "citation" (x : d) (y : e) : lhs < rhs` records that the citation needs
the inequality `lhs < rhs` (or `≤`, `=`) between expressions of the values `x` of `d` and `y` of
`e` for the condition `k`. Its margin is `rhs - lhs`; it is never certified. -/
syntax (name := printedCondition) "printed_condition " ident ppSpace str
  (ppSpace constantBinder)* " : " term : command

/-- The elaboration of `printed_derivation` and `printed_condition`. -/
def elabPrinted (kind : Kind) (stx : Syntax) : CommandElabM Unit := do
  let target := stx[1].getId.eraseMacroScopes
  let some citation := stx[2].isStrLit? | throwUnsupportedSyntax
  let env ← getEnv
  match kind with
  | .derivation =>
    unless (constant? env target).isSome do
      throwErrorAt stx[1] "`{target}` is no registered constant"
  | .condition =>
    unless (condition? env target).isSome do
      throwErrorAt stx[1] "`{target}` is no registered condition"
  let binders := stx[3].getArgs
  let mut vars : Array Var := #[]
  let mut inputs : Array Input := #[]
  for b in binders do
    let c := b[3].getId.eraseMacroScopes
    unless (constant? env c).isSome do throwErrorAt b[3] "`{c}` is no registered constant"
    inputs := inputs.push { constant := c, var := some vars.size }
    vars := vars.push { name := b[1].getId.eraseMacroScopes.toString, constant := some c }
  let body : Term := ⟨stx[5]⟩
  let (output, sides) ← liftTermElabM do
    let locals := binders.map fun b ↦
      (b[1].getId, fun (_ : Array Lean.Expr) ↦ (pure (mkConst ``Real) : TermElabM Lean.Expr))
    withLocalDeclsD locals fun xs ↦ do
      match kind with
      | .derivation =>
        let e ← Term.elabTermEnsuringType body (mkConst ``Real)
        Term.synthesizeSyntheticMVarsNoPostponing
        return (some (← treeOf xs (← instantiateMVars e)), #[])
      | .condition =>
        let p ← Term.elabTermEnsuringType body (mkSort Level.zero)
        Term.synthesizeSyntheticMVarsNoPostponing
        let some (rel, a, b) ← relOf? p
          | throwErrorAt body "a printed condition is a relation between real numbers"
        return (none, #[{ lhs := ← treeOf xs a, rel, rhs := ← treeOf xs b }])
  let line ← lineOf stx
  liftCoreM noteModule
  modifyEnv (relationExt.addEntry ·
    { kind := kind, target := target, vars := vars, inputs := inputs, sides := sides,
      output := output, closing := if kind == .condition then some 0 else none,
      citation := citation, module := env.header.mainModule, line := line })

/-- The elaborator of `printed_derivation`: `elabPrinted` for a derivation. -/
@[command_elab printedDerivation] def elabPrintedDerivation : CommandElab :=
  elabPrinted .derivation

/-- The elaborator of `printed_condition`: `elabPrinted` for a condition. -/
@[command_elab printedCondition] def elabPrintedCondition : CommandElab :=
  elabPrinted .condition

/-! ## The attributes -/

/-- `@[bounds c]` says that the theorem proves a value of the constant `c`: its statement is
`c.holds v` up to reducible definitions (`t ≤ v` for an upper bound `t`), for a closed real `v`. -/
syntax (name := bounds) "bounds " ident : attr

/-- `@[derives c]` says that the theorem derives a value of the constant `c`: its statement is
`∀ xs, hyps → c.holds e`, read by `Constants.read`, with an expression `e` of the variables. -/
syntax (name := derives) "derives " ident : attr

/-- `@[closes k]` says that the theorem makes the condition `k` hold: its statement is
`∀ xs, hyps → Q`, read by `Constants.read` up to the meaning `Q` of `k`, and its last side
condition is the inequality that closes the argument. -/
syntax (name := closes) "closes " ident : attr

/-- The attribute `bounds`, at the theorem or later from any module. -/
initialize registerBuiltinAttribute {
  name := `bounds
  descr := "the theorem proves a value of the constant: its statement is `holds v` for a closed \
    real `v`"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "the attribute `bounds` is global"
    let c ← constantFor stx[1].getId.eraseMacroScopes
    if c.holds.isNone then
      throwError "the constant `{c.id}` has no meaning in Lean, so no theorem bounds it"
    let info ← getConstInfo decl
    let value ← MetaM.run' do
      let some v ← matchHolds? c info.type
        | throwError "`{decl}` is no bound of `{c.id}`:\nits statement is not \
            `{c.holds.get!} v` for a closed real `v`"
      treeOf #[] v
    unless (← tagAxiomsAllowed decl) do return
    noteModule
    let module := Questions.moduleOf (← getEnv) decl
    modifyEnv (sourceExt.addEntry ·
      { constant := c.id, kind := .proved, value := some value, decl := some decl,
        module := module })
}

/-- The attribute `derives`, at the theorem or later from any module. -/
initialize registerBuiltinAttribute {
  name := `derives
  descr := "the theorem derives a value of the constant from the values of its inputs"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "the attribute `derives` is global"
    let c ← constantFor stx[1].getId.eraseMacroScopes
    if c.holds.isNone then
      throwError "the constant `{c.id}` has no meaning in Lean; record a printed derivation \
        with `printed_derivation`"
    let info ← getConstInfo decl
    let stop (t : Lean.Expr) : MetaM Bool := return (← matchHolds? c t).isSome
    let rel ← MetaM.run' <| read decl info.type stop fun r ↦ do
      let some e ← matchHolds? c r.body
        | throwError "the conclusion of `{decl}` is not a bound of the constant `{c.id}`"
      let output ← treeOf r.fvars e
      let module := Questions.moduleOf (← getEnv) decl
      return {
        kind := .derivation, target := c.id, decl := some decl, vars := r.vars,
        roles := r.roles, inputs := r.inputs, sides := r.sides, output := some output,
        module := module }
    unless (← tagAxiomsAllowed decl) do return
    noteModule
    modifyEnv (relationExt.addEntry · rel)
}

/-- The attribute `closes`, at the theorem or later from any module. -/
initialize registerBuiltinAttribute {
  name := `closes
  descr := "the theorem makes the condition hold; its last side condition closes the argument"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "the attribute `closes` is global"
    let id := stx[1].getId.eraseMacroScopes
    let some k := condition? (← getEnv) id
      | throwError "`{id}` is no registered condition; declare it with `register_condition`"
    let some holds := k.holds
      | throwError "the condition `{id}` has no meaning in Lean, so no theorem makes it hold: give \
          it one (`register_condition {id} \"…\" := Q`), or record a printed condition with \
          `printed_condition`"
    let info ← getConstInfo decl
    -- the conclusion is the meaning of the condition, up to reducible definitions
    let isQ (t : Lean.Expr) : MetaM Bool := do
      let saved ← saveState
      let matched ← withReducible (isDefEq (mkConst holds) t)
      saved.restore
      return matched
    let rel ← MetaM.run' <| read decl info.type isQ fun r ↦ do
      unless ← isQ r.body do
        throwError "the conclusion of `{decl}` is not the condition `{id}`, that is \
          `{holds}`:{indentExpr r.body}"
      if r.sides.isEmpty then
        throwError "`{decl}` has no numerical hypothesis that closes the condition"
      let module := Questions.moduleOf (← getEnv) decl
      return {
        kind := .condition, target := id, decl := some decl, vars := r.vars,
        roles := r.roles, inputs := r.inputs, sides := r.sides,
        closing := some (r.sides.size - 1), module := module }
    unless (← tagAxiomsAllowed decl) do return
    noteModule
    modifyEnv (relationExt.addEntry · rel)
}

end Constants
