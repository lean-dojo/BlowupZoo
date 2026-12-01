/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Calculus

/-!
# The signed parities of the negative of a trigonometric table

## Motivation

PDEAtlas has the rules of the signed parities `ParityAtβ` and `ParityAtθ` of a table in
`(β, θ)` for sums, differences, multiples, products, padding and derivatives. A table that is
written with a unary minus, as `-p + q`, meets none of them. Does `-p` keep the parities of
`p`?

## The idea

The value of `-p` is minus the value of `p`, and a minus sign commutes with the factor `1` or
`-1` of a parity.

## Main results

* `ParityAtβ.neg`, `ParityAtθ.neg` (scope: all tables over a field with an algebra map to `ℝ`,
  all centres `a` and both signs): if `p` has a parity about `a`, so does `-p`.
* Four `example`s: PDEAtlas's rules `IsEvenAtβ.neg`, `IsOddAtβ.neg`, `IsEvenAtθ.neg`,
  `IsOddAtθ.neg` for the parities without a sign are the cases `e = true` and `e = false`.

## Relations

`ParityAtβ`, `ParityAtθ` and their rules `ParityAtβ.sub`, `ParityAtθ.sub` (PDEAtlas,
`TrigPoly2Calculus.lean`), next to which the two rules belong; `eval_neg` (PDEAtlas,
`TrigPoly2.lean`). PDEAtlas has the rule for each of the four parities without a sign,
`IsEvenAtβ.neg`, `IsOddAtβ.neg`, `IsEvenAtθ.neg`, `IsOddAtθ.neg` (`TrigPoly2.lean`). The two
rules here are their signed form, through `parityAtβ_true_iff`, `parityAtβ_false_iff`,
`parityAtθ_true_iff`, `parityAtθ_false_iff`. The tactic `trig_parity` (PDEAtlas,
`TrigPoly2Parity.lean`) has no case for a unary minus, so the rules are applied by name.
BlowupZoo uses `ParityAtθ.neg` for the table of the Stokes residual of a stored odd field
(`NavierStokes/Nonuniqueness/Exact/AuxSolve/SolveTables.lean`), from which the table of the
Laplacian takes its parities.

## What stays open

`trig_parity` does not apply the two rules.
-/

@[expose] public noncomputable section

namespace PDE.Analysis.TrigPoly2

variable {Mβ Mθ : ℕ} {R : Type} [Field R] [Algebra R ℝ] {a : ℝ} {e : Bool}
  {p : TrigPoly2 Mβ Mθ R}

/-- If `p` has the parity `e` in `β` about `a` (`true` for even, `false` for odd), so does
`-p`. -/
theorem ParityAtβ.neg (hp : ParityAtβ a e p) : ParityAtβ a e (-p) :=
  fun θ x ↦ by rw [eval_neg, eval_neg, hp θ x, mul_neg]

/-- If `p` has the parity `e` in `θ` about `a` (`true` for even, `false` for odd), so does
`-p`. -/
theorem ParityAtθ.neg (hp : ParityAtθ a e p) : ParityAtθ a e (-p) :=
  fun β x ↦ by rw [eval_neg, eval_neg, hp β x, mul_neg]

/-- PDEAtlas's rule `IsEvenAtβ.neg` (`TrigPoly2.lean`) is the case `e = true` of
`ParityAtβ.neg`. -/
example : type_of% @IsEvenAtβ.neg := fun hp ↦
  parityAtβ_true_iff.mp (parityAtβ_true_iff.mpr hp).neg

/-- PDEAtlas's rule `IsOddAtβ.neg` (`TrigPoly2.lean`) is the case `e = false` of
`ParityAtβ.neg`. -/
example : type_of% @IsOddAtβ.neg := fun hp ↦
  parityAtβ_false_iff.mp (parityAtβ_false_iff.mpr hp).neg

/-- PDEAtlas's rule `IsEvenAtθ.neg` (`TrigPoly2.lean`) is the case `e = true` of
`ParityAtθ.neg`. -/
example : type_of% @IsEvenAtθ.neg := fun hp ↦
  parityAtθ_true_iff.mp (parityAtθ_true_iff.mpr hp).neg

/-- PDEAtlas's rule `IsOddAtθ.neg` (`TrigPoly2.lean`) is the case `e = false` of
`ParityAtθ.neg`. -/
example : type_of% @IsOddAtθ.neg := fun hp ↦
  parityAtθ_false_iff.mp (parityAtθ_false_iff.mpr hp).neg

end PDE.Analysis.TrigPoly2
