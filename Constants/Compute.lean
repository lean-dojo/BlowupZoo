/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Constants.Facts
public meta import Constants.Facts
public import FloatLib.Tactic.Interval

/-!
# Enclosures of the constants that have no rational value

## Motivation

The blowup time `T = u₀ ^ (1 - p) / (p - 1)` of the worked example of the power law is a
constant of its problem, but no rational number: a typed enclosure `3.3635 < T < 3.3636` would be
a number written by hand, which a change of `p` leaves behind. `compute_constant` computes the
enclosure from the constants file and proves it, so that a change of `p` gives the new enclosure
or an error at the rebuild.

## The idea

`compute_constant T digits 8 bounds powerode.T powerode.Tlow using h` reads the constant `T`
(`@[constant]`, `Constants.Values`) and its *form*: the right side of the equation `h : T = e`, or
the body of `T` without `using`. In the form, the constants of the constants file are replaced by
their bodies, which gives a closed real term of numerals, `π`, the field operations, powers and
the elementary functions. Its value in floating point, rounded outward to `digits` significant
digits (8 by default), gives the two ends `l < u`. Then the backends prove `l < e` and `e < u`, in
this order:

* `cert_close` of SymLean's `CAS.Cert`: exact rational ball arithmetic, evaluated by the kernel
  (`Constants.proveClosed`, with `cega.nativeCertificates` off);
* `interval` of FloatLib, where the first fails: an enclosure in floating point whose test the
  kernel evaluates as well.

A form with an operation whose value at the values is a convention of Lean (a division by zero,
`log 0`, `√(-1)`; `convention?`) is an error, since its enclosure would be one of the convention:
at `p = 1` the time `u₀ ^ (1 - p) / (p - 1)` is `1 / 0`, which Lean sets to `0`. With `using`,
the body of `T` is tested in the same way when the web reads it, so that an equation `h` cannot
turn a convention into another form (`pole = 0` for `pole := 1 / 0`). The test is exact on
rational numbers and in floating point otherwise; the enclosure is proved, the test is not.
An end that neither proves is moved outward by one unit of its last digit, twice at most. The
command then defines `T.lower := l` and `T.upper := u` as constants of the file, proves
`T.enclosure : T.lower < T ∧ T < T.upper` and `T.form : T = e₀`, the form `e₀` at the values,
and for each constant of the web after `bounds`, whose meaning is `T`, proves its bound at `u`
(upper) or `l` (lower) with `@[bounds]`. All of them are generated (`markGenerated`), and the
computation is recorded with its form and its backend (`computedExt`), for `#constants` and for
the statement as certificates of Jaume de Dios's format (`Constants.Certificates`).

## Main results

* `compute_constant`: the enclosure of a constant, proved in the kernel.
* `Computed`, `computedExt`, `computed`: the record of the enclosures.
* `decimalLit`: the real decimal literal of a rational number with a terminating expansion.

## Relations

Uses `proveClosed` and `treeOf` of the web (`Constants.Propagate`, `Constants.Web`), `addGenerated`
of `Constants.Facts`, and FloatLib's `interval`. `Constants.Certificates` states the enclosures in
the format of Jaume de Dios's numerical certificates; `Constants.Table` prints them.

## What stays open

The form must be a closed term that one of the two backends reads; a constant defined through a
function that neither reads (a solution of an equation, a series) needs an equation `h` to such a
form, which is a theorem of the problem. The floating-point value guides the choice of the ends
only: no theorem rests on it.
-/

public meta section

open Lean Meta Elab Command Term

namespace Constants

/-- An enclosure of a constant, made by `compute_constant`. -/
structure Computed where
  /-- The constant. -/
  decl : Name
  /-- The lower end, the value of `decl.lower`. -/
  lower : ℚ
  /-- The upper end, the value of `decl.upper`. -/
  upper : ℚ
  /-- The form at the values of the constants, as a closed tree, when the web reads it. -/
  form : Option Tree
  /-- The theorem `decl.lower < decl ∧ decl < decl.upper`. -/
  enclosure : Name
  /-- The backend that proved the two ends. -/
  backend : String
  /-- The module of the command. -/
  module : Name
  deriving Inhabited

/-- The enclosures of the imported modules and of the current one. -/
initialize computedExt : SimplePersistentEnvExtension Computed (Array Computed) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries ↦ entries.foldl (· ++ ·) #[]
  }

/-- The enclosures of the constants, in the order of computation. -/
def computed (env : Environment) : Array Computed := computedExt.getState env

/-- The decimal digits of a rational number whose expansion terminates, as Lean reads a decimal
literal: `3.3635857`, `-2`, `0.25`. -/
def decimalText? (q : ℚ) : Option String := do
  let text := showRat q 40
  if text.contains '/' then none else some text

/-- The decimal literal of a rational number whose expansion terminates, as syntax. -/
def decimalSyntax (q : ℚ) : MacroM Term := do
  let some text := decimalText? |q| | Macro.throwError s!"{ratText q} has no decimal expansion"
  let lit : Term := if text.contains '.' then ⟨(Syntax.mkScientificLit text).raw⟩
    else ⟨(Syntax.mkNumLit text).raw⟩
  if q < 0 then `(-$lit) else pure lit

/-- The real term of a rational number whose expansion terminates, as a decimal literal. -/
def decimalLit (q : ℚ) : TermElabM Lean.Expr := do
  let stx ← liftMacroM (decimalSyntax q)
  let e ← elabTermEnsuringType stx (mkConst ``Real)
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- Whether the value of the closed tree `t` satisfies `test`: exactly when `t` is rational,
otherwise in floating point. -/
def valueTest (t : Tree) (test : ℚ → Bool) (testFloat : Float → Bool) : Bool :=
  match exact? t with
  | some q => test q
  | none => testFloat (closedFloat t)

/-- The first operation of the closed tree `t` whose value Lean fixes by a convention: a division
by zero, a logarithm of a number that is not positive, a square root of a negative number, a real
power of a negative number or a negative power of zero, an inverse sine or cosine outside
`[-1, 1]`. The enclosure of such a value would be a theorem about the convention (`1 / 0 = 0`),
not about the constant. An operand is tested exactly when it is rational and in floating point
otherwise (`valueTest`), so a convention at an irrational point that floating point misses (a
square root of `2 - √2 ^ 2`) is not found here; the enclosure is then one of the convention's
value, or its proof fails. -/
def convention? : Tree → Option String
  | .rat _ den => if den == 0 then some "a fraction with the denominator 0" else none
  | .add a b | .mul a b | .sub a b => convention? a <|> convention? b
  | .div a b => convention? a <|> convention? b <|>
      if valueTest b (· == 0) (· == 0) then some "a division by zero" else none
  | .neg a | .pow a _ | .sin a | .cos a | .atan a | .exp a => convention? a
  | .asin a | .acos a => convention? a <|>
      if valueTest a (fun q ↦ 1 < |q|) (1 < ·.abs) then
        some "an inverse sine or cosine outside [-1, 1]"
      else none
  | .log a => convention? a <|>
      if valueTest a (· ≤ 0) (· ≤ 0) then some "a logarithm of a number that is not positive"
      else none
  | .sqrt a => convention? a <|>
      if valueTest a (· < 0) (· < 0) then some "a square root of a negative number" else none
  | .rpow a b => convention? a <|> convention? b <|>
      if valueTest a (· < 0) (· < 0) then some "a real power of a negative number"
      else if valueTest a (· == 0) (· == 0) && valueTest b (· < 0) (· < 0) then
        some "a negative power of zero"
      else none
  | _ => none

/-- Proves the closed proposition `type` with the backends of `compute_constant` in order: the
kernel's exact check `cert_close`, then FloatLib's `interval`. Returns the proof and the name of
the backend. -/
def proveEnd (type : Lean.Expr) : TermElabM (Option (Lean.Expr × String)) := do
  let saved ← saveState
  try
    return some (← mkExpectedTypeHint (← proveClosed (← unfoldNumbers type)) type,
      "the kernel's exact check `cert_close`")
  catch _ => saved.restore
  try
    let goal ← mkFreshExprSyntheticOpaqueMVar type
    let rest ← Tactic.run goal.mvarId! (Tactic.evalTactic (← `(tactic| interval)))
    if rest.isEmpty then return some (← instantiateMVars goal, "FloatLib's `interval`")
    saved.restore
  catch _ => saved.restore
  return none

/-- `compute_constant c digits n bounds id₁ id₂ using h` proves an enclosure `c.lower < c ∧
c < c.upper` of the constant `c` of a constants file (`Constants.Compute`): `h : c = e` gives the
form `e` (the body of `c` without `using`), whose constants are replaced by their values; the ends
are its value rounded outward to `n` significant digits (8 without `digits`), proved by the kernel's
exact check `cert_close`, or by FloatLib's `interval` where that fails. It defines the constants
`c.lower` and `c.upper`, the theorems `c.enclosure` and `c.form : c = e₀` (the form at the
values), and for each `idᵢ`, a constant of the web whose meaning is `c`, its bound at an end,
tagged `@[bounds idᵢ]`. The words `digits` and `bounds` come before `using`, whose term would
read them as its arguments. -/
syntax (name := computeConstant) "compute_constant " ident (ppSpace &"digits" ppSpace num)?
  (ppSpace &"bounds" (ppSpace ident)+)? (" using " term)? : command

/-- The elaborator of `compute_constant`. -/
@[command_elab computeConstant] def elabComputeConstant : CommandElab := fun stx => do
  let ref := stx[1]
  let digits := if stx[2].isNone then 8 else stx[2][1].isNatLit?.getD 8
  let ids := if stx[3].isNone then #[] else stx[3][1].getArgs
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo ref
  let env ← getEnv
  let some info := env.find? decl | throwErrorAt ref "unknown constant `{decl}`"
  unless (value? env decl).isSome do
    throwErrorAt ref "`{decl}` is no constant of a constants file: tag its definition with \
      `@[constant \"source\"]`"
  -- the form and the proof of `decl = form`
  let (form, eqn) ← liftTermElabM do
    let c := Lean.mkConst decl
    unless stx[4].isNone do
      let h ← elabTerm stx[4][1] none
      synthesizeSyntheticMVarsNoPostponing
      let h ← instantiateMVars h
      -- the error of the term is logged already; an enclosure from it would rest on `sorryAx`
      if h.hasSyntheticSorry then throwAbortCommand
      let some (_, lhs, rhs) := (← whnfR (← inferType h)).eq?
        | throwErrorAt stx[4][1] "the equation after `using` is no equation `{decl} = e`"
      unless ← isDefEq lhs c do
        throwErrorAt stx[4][1] "the left side of the equation after `using` is not `{decl}`"
      let h ← instantiateMVars h
      let rhs ← instantiateMVars rhs
      if h.hasMVar || rhs.hasMVar then
        throwErrorAt stx[4][1] "the equation after `using` has holes: give its arguments"
      let eqn ← mkExpectedTypeHint h (← mkEq c rhs)
      return (rhs, eqn)
    let some body := info.value? | throwErrorAt ref "`{decl}` has no body"
    return (body, ← mkEqRefl c)
  let lowerName := decl ++ `lower
  let upperName := decl ++ `upper
  let (lo, hi, backend, proofLo, proofHi, tree, closed) ← liftTermElabM do
    let ofValues := (constantsIn env form).foldl (·.insert ·) NameSet.empty
    let closed ← deltaExpand form ofValues.contains
    let tree ← try some <$> treeOfNumbers #[] closed catch _ => pure none
    if let some what := tree.bind convention? then
      throwErrorAt ref "the form of `{decl}` at the values of the constants{indentExpr closed}\n\
        has {what}: its value is a convention of Lean, not the constant; the values of the \
        constants file are outside the domain of the form"
    -- with `using`, the body is read too, when the web reads it: an equation can be proved of a
    -- convention (`pole = 0` for `pole := 1 / 0`)
    unless stx[4].isNone do
      if let some body := info.value? then
        let ofBody := (constantsIn env body).foldl (·.insert ·) NameSet.empty
        let bodyTree ← try some <$> treeOfNumbers #[] (← deltaExpand body ofBody.contains)
          catch _ => pure none
        if let some what := bodyTree.bind convention? then
          throwErrorAt ref "the body of `{decl}` at the values of the constants has {what}: \
            its value is a convention of Lean, not the constant, whatever the form after `using`"
    let x := match tree with
      | some t => closedFloat t
      | none => 0 / 0
    let some q := ratOfFloat? x
      | throwErrorAt ref "the form of `{decl}` at the values of the constants{indentExpr closed}\n\
          has no finite value that the web computes; a pole (a division by zero, a logarithm \
          of zero) or a function outside the web"
    let unit (v : ℚ) : ℚ := tenPow ((magnitude v) + 1 - digits)
    -- the ends, moved outward by one unit at most twice
    let mut lo := roundOut .lower digits q
    let mut hi := roundOut .upper digits q
    if lo == hi then
      lo := lo - unit q
      hi := hi + unit q
    let mut found : Option (Lean.Expr × String) := none
    for _ in [0:3] do
      found ← proveEnd (← mkAppM ``LT.lt #[← decimalLit lo, closed])
      if found.isSome then break
      lo := lo - unit q
    let some (proofLo, backendLo) := found
      | throwErrorAt ref "no lower end of `{decl}` near {showRat lo} was proved: the form at the \
          values{indentExpr closed}\nmay be undefined there, or outside both backends"
    found := none
    for _ in [0:3] do
      found ← proveEnd (← mkAppM ``LT.lt #[closed, ← decimalLit hi])
      if found.isSome then break
      hi := hi + unit q
    let some (proofHi, backendHi) := found
      | throwErrorAt ref "no upper end of `{decl}` near {showRat hi} was proved: the form at the \
          values{indentExpr closed}\nmay be undefined there, or outside both backends"
    let backend := if backendLo == backendHi then backendLo else s!"{backendLo} and {backendHi}"
    return (lo, hi, backend, proofLo, proofHi, tree, closed)
  -- the two ends as constants of the file
  let source := s!"computed by compute_constant: an end of the enclosure of {decl} to {digits} \
    digits"
  for (name, v, word) in [(lowerName, lo, "lower"), (upperName, hi, "upper")] do
    let lit ← liftMacroM (decimalSyntax v)
    elabCommand (← `(command|
      @[constant $(Syntax.mkStrLit source):str]
      noncomputable def $(mkIdent (`_root_ ++ name)) : ℝ := $lit))
    addDocStringCore name s!"The {word} end of the enclosure of `{decl}`, computed and proved by \
      `compute_constant` (`{decl}.enclosure`)."
    liftCoreM <| markGenerated name
  let enclosure := decl ++ `enclosure
  liftTermElabM do
    let c := Lean.mkConst decl
    let l := Lean.mkConst lowerName
    let u := Lean.mkConst upperName
    -- `l < c` from `l < closed` and `c = form`, which is `closed` once the constants unfold
    let hLo ← mkExpectedTypeHint proofLo (← mkAppM ``LT.lt #[l, form])
    let hHi ← mkExpectedTypeHint proofHi (← mkAppM ``LT.lt #[form, u])
    let lt₁ ← mkAppM ``lt_of_lt_of_eq #[hLo, ← mkEqSymm eqn]
    let lt₂ ← mkAppM ``lt_of_eq_of_lt #[eqn, hHi]
    let type ← mkAppM ``And #[← mkAppM ``LT.lt #[l, c], ← mkAppM ``LT.lt #[c, u]]
    let proof ← mkAppM ``And.intro #[lt₁, lt₂]
    addGenerated enclosure type proof ref s!"**The enclosure of `{decl}`**: \
      `{lowerName} < {decl} < {upperName}`, computed from the constants of this file by \
      `compute_constant` and proved by {backend}." (whole := false)
    -- the form at the values, which the enclosure encloses
    addGenerated (decl ++ `form) (← mkEq c closed) (← mkExpectedTypeHint eqn (← mkEq c closed))
      ref s!"**The form of `{decl}` at the values of the constants**: the closed term that \
      `{enclosure}` encloses, computed by `compute_constant`." (whole := true)
  -- the bounds of the web
  for idStx in ids do
    let id := idStx.getId.eraseMacroScopes
    let thm ← withRef idStx <| liftTermElabM do
      let c ← constantFor id
      let t ← meaningOf c
      unless ← isDefEq t (mkConst decl) do
        throwError "the meaning of the web constant `{id}` is not `{decl}`"
      let upper := c.direction == .upper
      let v ← decimalLit (if upper then hi else lo)
      let type := (← getConstInfo c.holds.get!).value!.beta #[v]
      let proof ← if upper then mkAppM ``le_of_lt #[← mkAppM ``And.right #[mkConst enclosure]]
        else mkAppM ``le_of_lt #[← mkAppM ``And.left #[mkConst enclosure]]
      let name := boundName (← getEnv) c (Lean.mkConst decl) (← getCurrNamespace)
      let side := if upper then "an upper" else "a lower"
      addGenerated name (← instantiateMVars type) proof idStx s!"The value of the web constant \
        `{id}` from the enclosure `{enclosure}`: {side} bound, computed by `compute_constant`."
        (whole := true)
      return name
    elabCommand (← `(command| attribute [bounds $(mkIdent id)] $(mkCIdent thm)))
  modifyEnv (computedExt.addEntry ·
    { decl := decl, lower := lo, upper := hi, form := tree, enclosure := enclosure,
      backend := backend, module := (← getEnv).header.mainModule })

end Constants
