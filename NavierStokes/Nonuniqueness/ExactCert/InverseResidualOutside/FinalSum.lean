/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.FinalSumProgram
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.FinalSumProgram

/-!
# The second sum of the final inequality of (4.77) is a number

## Motivation

`even_residual_le_of_operator` states (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) from
the operator part and a final inequality with two double sums over the `18` fields. The second sum
has no unknown. What is its value, and what is left of the final inequality?

## The idea

The second sum is the rational program `inverseSecondSumProg`. Its value, rounded up on the
grid `10⁻¹²`, is computed once by compiled code when this module is elaborated; the kernel then
evaluates the program and compares. The real sum is the cast of the rational one, so the final
inequality keeps one unknown, the bounds `x j` of the operator part.

## Main results

All for one example, the November data and the stored table.

* `inverseSecondSumNum`, `inverseSecondSum`: the value rounded up, `inverseSecondSumNum / 10¹²`.
* `inverseSecondSumNum_eq`: the literal is `96397`, so `inverseSecondSum = 9.6397 · 10⁻⁸`,
  against `(4.54 · 10⁻⁴)² = 2.06116 · 10⁻⁷`.
* `inverseSecondSumProg_le`: the program is at most `inverseSecondSum`, by the kernel.
* `sum_sum_inverseSecond_le`: the second double sum of the final inequality is at most
  `inverseSecondSum`.
* `even_residual_le_of_budget` (conditional): `EvenResidualLe` from the operator part and
  `(1 + t) ∑ (|C_ij| + 1.3 · 10⁻⁷) x_i x_j + (1 + 1/t) inverseSecondSum ≤ (4.54 · 10⁻⁴)²`.

## Relations

`even_residual_le_of_operator` (`Reduction.lean` of this folder), `inverseSecondSumProg`
(`FinalSumProgram.lean`), `CAS.Numerics.finListSum2_eq` (staged for SymLean in
`Upstream/SymLean/Numerics/FinListSum.lean`), SymLean's `computed_nat%`. `FinalUniform.lean`
closes the inequality for a uniform bound of the operator part.

## What stays open

(4.77) is not proved in this module: `even_residual_le_of_budget` takes the bounds `x j` of the
operator parts and a choice of `t` as hypotheses. `FinalUniform.lean` closes the inequality for
a uniform bound, and the bound of the operator parts is proved with the row program of
`ExactCert/OperatorRows/` (`November.even_residual_le`, `EvenResidualBound.lean`).
-/

@[expose] public noncomputable section

set_option Elab.async false

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank PDE.Analysis

/-- The second double sum of the final inequality of (4.77) times `10 ^ 12`, rounded up to the
next integer, computed during elaboration. A literal proves nothing: `inverseSecondSumProg_le`
is its check. -/
def inverseSecondSumNum : ℕ :=
  computed_nat% (Int.toNat (⌊inverseSecondSumProg * 10 ^ 12⌋ + 1))

/-- The closed rational bound of the second double sum of the final inequality of (4.77):
`inverseSecondSumNum / 10 ^ 12`. -/
def inverseSecondSum : ℚ := inverseSecondSumNum / 10 ^ 12

/-- The literal computed for the second double sum is `96397`: the sum is at most
`9.6397 · 10⁻⁸`. -/
theorem inverseSecondSumNum_eq : inverseSecondSumNum = 96397 := by cega

/-- The kernel evaluates the rational program of the second double sum and finds it at most
`inverseSecondSum`. -/
theorem inverseSecondSumProg_le : inverseSecondSumProg ≤ inverseSecondSum := by
  cega

/-- **The second double sum of the final inequality of (4.77) is at most `inverseSecondSum`.**
The sum over the `18 × 18` pairs of
`C_ij G_ij + |C_ij| η + ε (|G_ij| + η) + (|C_ij| + ε) p_i p_j`, with the two rational Gram
matrices, their errors `ε = 1.3 · 10⁻⁷`, `η = 3.1 · 10⁻¹⁰` and the bounds `p` of the stored
table outside the ball, has no unknown: it is the cast of a rational number that the kernel
bounds. -/
theorem sum_sum_inverseSecond_le :
    ∑ i, ∑ j,
        ((evenQGramQ evenQTotalLit i j : ℝ) * (inverseBallGramQ inverseBallTotalLit i j : ℝ) +
          |(evenQGramQ evenQTotalLit i j : ℝ)| * (31 / 10 ^ 11) +
          13 / 10 ^ 8 * (|(inverseBallGramQ inverseBallTotalLit i j : ℝ)| + 31 / 10 ^ 11) +
          (|(evenQGramQ evenQTotalLit i j : ℝ)| + 13 / 10 ^ 8) *
            (inverseOutsideBound i * inverseOutsideBound j)) ≤ (inverseSecondSum : ℝ) := by
  have h : ∑ i, ∑ j, inverseSecondTerm i j ≤ inverseSecondSum :=
    (CAS.Numerics.finListSum2_eq inverseSecondTerm).symm.trans_le inverseSecondSumProg_le
  refine le_of_eq_of_le ?_ ((Rat.cast_le (K := ℝ)).mpr h)
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [inverseSecondTerm, inverseOutsideBound]
  push_cast
  ring

/-- **(4.77) from the operator part and one inequality with a single unknown (conditional).**
Let `x j` bound the norm over `ℝ³` of the operator part of the residual `j` less the field of
the stored table. If for some `t > 0`
`(1 + t) ∑_ij (|C_ij| + 1.3 · 10⁻⁷) x_i x_j + (1 + 1/t) inverseSecondSum ≤ (4.54 · 10⁻⁴)²`,
then `Θ_r^U ≤ 4.54 · 10⁻⁴`. The ball and the outside of the ball are inside the number
`inverseSecondSum`; what is left is the operator family. -/
theorem even_residual_le_of_budget {x : Fin 18 → ℝ} {t : ℝ} (ht : 0 < t)
    (hx0 : ∀ j, 0 ≤ x j)
    (hX : ∀ j, ∫ y, ‖DecayingCoefficients.fieldOperator profile (operatorEven j) y -
      tableField 22 (inverseTable j) y‖ ^ 2 ≤ x j ^ 2)
    (hbudget : (1 + t) * ∑ i, ∑ j,
          (|(evenQGramQ evenQTotalLit i j : ℝ)| + 13 / 10 ^ 8) * (x i * x j) +
        (1 + 1 / t) * (inverseSecondSum : ℝ) ≤ (454 / 10 ^ 6) ^ 2) : EvenResidualLe := by
  have ht' : 0 ≤ 1 + 1 / t := by positivity
  exact even_residual_le_of_operator ht hx0 hX
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left sum_sum_inverseSecond_le ht')).trans hbudget)

end NavierStokes.Nonuniqueness.Exact.November
