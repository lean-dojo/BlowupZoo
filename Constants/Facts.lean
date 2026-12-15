/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Constants.Values
public meta import Constants.Values
public meta import Constants.Propagate
public import Mathlib.Tactic.NormNum

/-!
# The facts of the constants of a problem, proved from their values

## Motivation

A proof that needs `1 < p` of the exponent `p` of a constants file should not unfold `p`: then a
change of `p` would leave a proof that still says `5 / 4` somewhere. The facts of the constants
are stated once, next to their definitions, and proved from the values there, so that every other
proof uses the facts, and a change of a value that breaks a fact fails at that fact.

## The idea

`constant_facts` takes lines `name : statement` about the constants (`@[constant]`,
`Constants.Values`) and proves each from their values: it unfolds the constants of the statement,
and the constants in their bodies, and runs `norm_num`. A fact that does not hold at the values
fails with its name and the values. A line `name : statement := proof` gives the proof instead,
for a fact that `norm_num` does not prove: a bound of a function of the data by FloatLib's
`interval`, a sum of the data checked by the kernel, an inequality of square roots by hand. Such
a proof unfolds the constants that it needs; it is the one place where a proof may use their
values, so `#check_constants` does not read it, and asks that it stand in the constants file.
`constant_bounds` proves the values of constants of the web (`register_constant`,
`Constants.Web`) whose meaning is a rational term of the constants: the bound `holds v` at the
exact value `v` that `Constants.Values` reads, tagged `@[bounds]`. Both
record their theorems as generated (`markGenerated`): `#check_constants` reads the statement of a
fact, which is written by hand, and neither the proof nor the computed statement of a bound.

## Main results

* `constant_facts`: facts of the values, proved by `norm_num` or by a proof that is given.
* `constant_bounds`: the `@[bounds]` theorems of the web at the computed values.
* `constant_values`: the tactic of the same proof, for checks outside the library.
* `addGenerated`: adds a theorem of the commands of the constants files, checked by the kernel.

## Relations

Uses the store of `Constants.Values`, `realLit` of `Constants.Propagate` and the attribute
`bounds` of `Constants.Web`. `Constants.Compute` proves enclosures of the constants that have no
rational value.

## What stays open

A fact without a proof is proved by `norm_num` alone; a fact that needs more (a square root, an
exponential) is given its proof, or is an enclosure of `compute_constant`. A given proof is
checked by the kernel like any other, but no program reads which values it uses.
-/

public meta section

open Lean Meta Elab Command Term

namespace Constants

/-- The registered constants in `e` and in the bodies of the registered constants that it uses,
in the order of first use. -/
partial def constantsIn (env : Environment) (e : Lean.Expr) : Array Name :=
  go e #[]
where
  /-- Adds the constants of `e` to `acc`. -/
  go (e : Lean.Expr) (acc : Array Name) : Array Name :=
    e.foldConsts acc fun c acc ↦
      if acc.contains c || (value? env c).isNone then acc
      else match env.find? c with
        | some (.defnInfo d) => go d.value (acc.push c)
        | _ => acc.push c

/-- The values of the constants `cs` as text: `p = 5 / 4, u₀ = 2`. -/
def valuesText (env : Environment) (cs : Array Name) : String :=
  ", ".intercalate (cs.toList.map fun c ↦
    let v := match (value? env c).bind (·.value) with
      | some q => ratText q
      | none => "no rational value"
    s!"{privateToUserName c} = {v}")

/-- Proves the proposition `type` by `norm_num` with the constants `cs` unfolded. -/
def proveByValues (type : Lean.Expr) (cs : Array Name) (ref : Syntax) : TermElabM Lean.Expr := do
  let lemmas : TSyntaxArray ``Parser.Tactic.simpLemma ← cs.mapM fun c ↦
    `(Parser.Tactic.simpLemma| $(mkCIdentFrom ref c):term)
  let tac ← `(tactic| norm_num [$lemmas,*])
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let rest ← Tactic.run goal.mvarId! (Tactic.evalTactic tac)
  unless rest.isEmpty do throwError "goals are left"
  instantiateMVars goal

/-- Adds the theorem `name : type := value` that a command of the constants files made, checked by
the kernel, with its docstring and the place of `ref`, and records it as generated (`whole`: its
statement too). It fails, and adds nothing, if the theorem rests on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`. -/
def addGenerated (name : Name) (type value : Lean.Expr) (ref : Syntax) (doc : String)
    (whole : Bool) : TermElabM Unit := do
  if (← getEnv).contains name then throwError "`{name}` exists already"
  let value ← instantiateMVars value
  let before ← getEnv
  addDecl (.thmDecl { name := name, levelParams := [], type := type, value := value })
  try checkAxioms name
  catch e =>
    setEnv before
    throw e
  addDocStringCore name doc
  addDeclarationRangesFromSyntax name ref
  markGenerated name whole

/-- `constant_facts` followed by lines `name : statement` proves each statement from the values
of the constants of its constants file (`Constants.Facts`): it unfolds the constants and runs
`norm_num`. A line `name : statement := proof` proves it by `proof` instead, which may unfold the
constants itself. Each fact is a theorem `name` of the current namespace. A fact that fails at the
values is an error that names it and the values; the other facts are still added. -/
syntax (name := constantFacts) "constant_facts"
  many1Indent(ppLine ident " : " term (" := " term)?) : command

/-- The elaborator of `constant_facts`. -/
@[command_elab constantFacts] def elabConstantFacts : CommandElab := fun stx => do
  for fact in stx[1].getArgs do
    let id := fact[0]
    let stmt : Term := ⟨fact[2]⟩
    let name := (← getCurrNamespace) ++ id.getId
    -- a fact that fails is logged, and the next ones are still proved
    try withRef fact <| liftTermElabM do
      let type ← elabType stmt
      synthesizeSyntheticMVarsNoPostponing
      let type ← instantiateMVars type
      if type.hasMVar || type.hasFVar then
        throwErrorAt stmt "a fact of the constants is a closed statement"
      let env ← getEnv
      let cs := constantsIn env type
      if cs.isEmpty then
        throwErrorAt stmt "the fact `{id.getId}` names no constant of a constants file"
      let given := !fact[3].isNone
      let proof ← if given then
          let proof ← elabTermEnsuringType fact[3][1] type
          synthesizeSyntheticMVarsNoPostponing
          let proof ← instantiateMVars proof
          -- the error of the proof is logged already; the fact would rest on `sorryAx`
          if proof.hasSyntheticSorry then throwAbortCommand
          if proof.hasMVar then throwErrorAt fact[3][1] "the proof of `{id.getId}` has holes"
          pure proof
        else try proveByValues type cs fact
          catch e => throwErrorAt stmt "the fact `{id.getId}` does not hold at the values \
            {valuesText env cs}, or `norm_num` does not prove it:{indentExpr type}\n\
            {e.toMessageData}"
      let shown ← ppExpr type
      let how := if given then "by the proof given to" else "from their values by"
      addGenerated name type proof fact s!"`{shown}`: a fact of the constants of this file, \
        proved {how} `constant_facts`." (whole := false)
    catch e => logException e

/-- The meaning `t` of a constant of the web whose predicate is `fun v ↦ t ≤ v` (an upper bound)
or `fun v ↦ v ≤ t` (a lower bound). -/
def meaningOf (c : Constant) : MetaM Lean.Expr := do
  let some holds := c.holds
    | throwError "the constant `{c.id}` of the web has no meaning in Lean"
  let some body := (← getConstInfo holds).value? | throwError "`{holds}` has no body"
  let .lam _ _ b _ := body
    | throwError "the meaning of `{c.id}` is no predicate `fun v ↦ …`"
  match b.getAppFn.constName?, b.getAppArgs with
  | some ``LE.le, #[_, _, x, y] =>
    let t := if c.direction == .upper then x else y
    let v := if c.direction == .upper then y else x
    unless v == .bvar 0 && !t.hasLooseBVars do
      throwError "the meaning of `{c.id}` is no real term: its predicate is not \
        `fun v ↦ t ≤ v` or `fun v ↦ v ≤ t`"
    return t
  | _, _ => throwError "the meaning of `{c.id}` is a predicate, not a real term"

/-- The name of the bound of the web constant `c` whose meaning is `t`, the first that is free:
`d.upper_bound` or `d.lower_bound` when `t` is the constant `d`; the last component of the web
identifier with `_bound` in the namespace `ns`; all its components joined by `_` with `_bound`
(`powerode_T_bound` for `powerode.T`). -/
def boundName (env : Environment) (c : Constant) (t : Lean.Expr) (ns : Name) : Name :=
  let byId := ns ++ Name.mkSimple ("_".intercalate (c.id.components.map toString) ++ "_bound")
  let names := (match t.constName? with
    | some d => [d ++ if c.direction == .upper then `upper_bound else `lower_bound]
    | none => []) ++ [ns ++ Name.mkSimple (c.id.getString! ++ "_bound"), byId]
  (names.find? (!env.contains ·)).getD byId

/-- `constant_bounds id₁ id₂ …` proves, for each constant `idᵢ` of the web whose meaning is a
rational term `t` of the constants of a constants file, its bound at the value of `t`
(`Constants.Facts`): `t ≤ v` for an upper bound, `v ≤ t` for a lower bound, tagged
`@[bounds idᵢ]`. For `t = c` the theorem is `c.upper_bound` or `c.lower_bound`. A bound that
fails is an error, and the next ones are still proved. -/
syntax (name := constantBounds) "constant_bounds" (ppSpace ident)+ : command

/-- Proves the bound of the web constant `idStx` for `constant_bounds`. -/
def boundOfValues (idStx : Syntax) : CommandElabM Unit := do
  let id := idStx.getId.eraseMacroScopes
  let thm ← withRef idStx <| liftTermElabM do
    let c ← constantFor id
    let t ← meaningOf c
    let env ← getEnv
    let some n := numeral? (lookupIn env) t
      | throwError "the meaning of `{id}` has no rational value from the constants: compute \
          an enclosure with `compute_constant`"
    let v ← realLit n.value
    let type := (← getConstInfo c.holds.get!).value!.beta #[v]
    let cs := constantsIn env t
    let proof ← try proveByValues type cs idStx
      catch e => throwError "the bound of `{id}` at {ratText n.value} is not proved: \
        {e.toMessageData}"
    let name := boundName (← getEnv) c t (← getCurrNamespace)
    let side := if c.direction == .upper then "an upper" else "a lower"
    addGenerated name type proof idStx s!"The value of the web constant `{id}` at the values \
      of the constants: {side} bound, computed and proved by `constant_bounds`." (whole := true)
    return name
  elabCommand (← `(command| attribute [bounds $(mkIdent id)] $(mkCIdent thm)))

/-- The elaborator of `constant_bounds`. -/
@[command_elab constantBounds] def elabConstantBounds : CommandElab := fun stx => do
  for idStx in stx[1].getArgs do
    try boundOfValues idStx catch e => logException e

/-- `constant_values` proves a closed goal from the values of the constants that it names, as
`constant_facts` proves a fact: it unfolds them, and the constants in their bodies, and runs
`norm_num`. A proof of the library uses the facts of the constants file instead, which
`#check_constants` asks for; this is for checks outside it, such as the comparison of an old and
a new statement that `scripts/constants_rewrite.py` writes. -/
elab "constant_values" : tactic => Tactic.withMainContext do
  let goal ← Tactic.getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let cs := constantsIn (← getEnv) type
  if cs.isEmpty then throwError "the goal names no constant of a constants file"
  let proof ← try proveByValues type cs (← getRef)
    catch _ => throwError "the goal does not hold at the values {valuesText (← getEnv) cs}, or \
      `norm_num` does not prove it"
  goal.assign proof
  Tactic.replaceMainGoal []

end Constants
