/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.FinalSum
public meta import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.FinalSumProgram

/-!
# (4.77) from one number for the operator part

## Motivation

After `even_residual_le_of_budget`, (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
needs the bounds `x j` of the operator part less the stored table, in a quadratic form with the
Gram matrix of the fields `q_j`. How small must they be if one number `X` bounds them all?

## The idea

If `x j ≤ X` for every `j`, the quadratic form is at most `X² ∑_ij (|C_ij| + 1.3 · 10⁻⁷)`. The
sum is a rational program; its value, rounded up on the grid `10⁻³`, is computed during
elaboration and checked by the kernel. The final inequality becomes an inequality between `X`,
`t` and two closed rational numbers.

## Main results

All for one example, the November data and the stored table.

* `evenQAbsSumNum`, `evenQAbsSum`, `evenQAbsSumProg_le`: the sum of `|C_ij| + 13 / 10 ^ 8` is at
  most `evenQAbsSumNum / 10³`, by the kernel; `evenQAbsSumNum_eq`: the literal is `86733`, so
  `evenQAbsSum = 86.733`.
* `sum_sum_evenQAbs_le`: the real sum is at most `evenQAbsSum`.
* `even_residual_le_of_uniform` (conditional): `EvenResidualLe` from a uniform bound `X` of the
  operator part and
  `(1 + t) evenQAbsSum X² + (1 + 1/t) inverseSecondSum ≤ (4.54 · 10⁻⁴)²`.
* `even_residual_le_of_operator_le` (conditional): `EvenResidualLe` if the operator part of every
  residual less the stored table has norm at most `1.5 · 10⁻⁵`. No inequality between numbers is
  left: with `t = 2` it is `3 · 86.733 · (1.5 · 10⁻⁵)² + 1.5 · 9.6397 · 10⁻⁸ ≤ (4.54 · 10⁻⁴)²`.

## Relations

`even_residual_le_of_budget`, `inverseSecondSum`, `inverseSecondSumNum_eq` (`FinalSum.lean`),
`evenQAbsSumProg` (`FinalSumProgram.lean`), `CAS.Numerics.finListSum2_eq` (staged for SymLean in
`Upstream/SymLean/Numerics/FinListSum.lean`).

## What stays open

(4.77) is not proved in this module: the bound `1.5 · 10⁻⁵` of every operator part less the
stored table is the hypothesis of `even_residual_le_of_operator_le`. It is proved with the row
program of `ExactCert/OperatorRows/`, and `November.even_residual_le`
(`ExactCert/OperatorRows/EvenResidualBound.lean`) is (4.77) with no hypothesis. A float evaluation
outside Lean, which proves nothing, gives norms of the 18 operator parts less the stored table
between about `2.2 · 10⁻⁶` and `1.28 · 10⁻⁵`, so the uniform bound leaves little room for the errors
of a certificate at the largest of them. A uniform bound wastes the structure of the quadratic form;
18 separate bounds would go into `even_residual_le_of_budget`.
-/

@[expose] public noncomputable section

set_option Elab.async false

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank PDE.Analysis

/-- The sum of `|C_ij| + 13 / 10 ^ 8` over the `18 × 18` pairs times `10 ^ 3`, rounded up to
the next integer, computed during elaboration. A literal proves nothing: `evenQAbsSumProg_le`
is its check. -/
def evenQAbsSumNum : ℕ :=
  computed_nat% (Int.toNat (⌊evenQAbsSumProg * 10 ^ 3⌋ + 1))

/-- The closed rational bound of the sum of `|C_ij| + 13 / 10 ^ 8`: `evenQAbsSumNum / 10 ^ 3`. -/
def evenQAbsSum : ℚ := evenQAbsSumNum / 10 ^ 3

/-- The literal computed for the sum of `|C_ij| + 13 / 10 ^ 8` is `86733`: the sum is at most
`86.733`. -/
theorem evenQAbsSumNum_eq : evenQAbsSumNum = 86733 := by cega

/-- The kernel evaluates the rational program of the sum of `|C_ij| + 13 / 10 ^ 8` and finds it
at most `evenQAbsSum`. -/
theorem evenQAbsSumProg_le : evenQAbsSumProg ≤ evenQAbsSum := by
  cega

/-- The sum of `|C_ij| + 13 / 10 ^ 8` over the `18 × 18` pairs, with `C` the rational Gram
matrix of the fields `q_j`, is at most `evenQAbsSum`. -/
theorem sum_sum_evenQAbs_le :
    ∑ i, ∑ j, (|(evenQGramQ evenQTotalLit i j : ℝ)| + 13 / 10 ^ 8) ≤ (evenQAbsSum : ℝ) := by
  have h : ∑ i, ∑ j, (|evenQGramQ evenQTotalLit i j| + 13 / 10 ^ 8) ≤ evenQAbsSum :=
    (CAS.Numerics.finListSum2_eq fun i j : Fin 18 ↦
      |evenQGramQ evenQTotalLit i j| + 13 / 10 ^ 8).symm.trans_le evenQAbsSumProg_le
  refine le_of_eq_of_le ?_ ((Rat.cast_le (K := ℝ)).mpr h)
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- **(4.77) from a uniform bound of the operator part (conditional).** If one number `X ≥ 0`
bounds the norm over `ℝ³` of the operator part of every residual less the field of the stored
table, and for some `t > 0`
`(1 + t) evenQAbsSum X² + (1 + 1/t) inverseSecondSum ≤ (4.54 · 10⁻⁴)²`, then
`Θ_r^U ≤ 4.54 · 10⁻⁴`. Both sums of the final inequality are closed rational numbers here; the
operator family has one number to reach. -/
theorem even_residual_le_of_uniform {X t : ℝ} (ht : 0 < t) (hX0 : 0 ≤ X)
    (hX : ∀ j : Fin 18, ∫ y, ‖DecayingCoefficients.fieldOperator profile (operatorEven j) y -
      tableField 22 (inverseTable j) y‖ ^ 2 ≤ X ^ 2)
    (hbudget : (1 + t) * ((evenQAbsSum : ℝ) * X ^ 2) + (1 + 1 / t) * (inverseSecondSum : ℝ) ≤
      (454 / 10 ^ 6) ^ 2) : EvenResidualLe := by
  have hsum : ∑ i : Fin 18, ∑ j : Fin 18,
      (|(evenQGramQ evenQTotalLit i j : ℝ)| + 13 / 10 ^ 8) * (X * X) ≤
        (evenQAbsSum : ℝ) * X ^ 2 := by
    have e : ∑ i : Fin 18, ∑ j : Fin 18,
        (|(evenQGramQ evenQTotalLit i j : ℝ)| + 13 / 10 ^ 8) * (X * X) =
          (∑ i : Fin 18, ∑ j : Fin 18,
            (|(evenQGramQ evenQTotalLit i j : ℝ)| + 13 / 10 ^ 8)) * X ^ 2 := by
      rw [Finset.sum_mul, sq]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    rw [e]
    exact mul_le_mul_of_nonneg_right sum_sum_evenQAbs_le (sq_nonneg X)
  have ht1 : 0 ≤ 1 + t := by positivity
  exact even_residual_le_of_budget (x := fun _ ↦ X) ht (fun _ ↦ hX0) hX
    ((add_le_add (mul_le_mul_of_nonneg_left hsum ht1) le_rfl).trans hbudget)

/-- **(4.77) from one closed bound of the operator part (conditional).** If the norm over `ℝ³`
of the operator part of every residual less the field of the stored table is at most
`1.5 · 10⁻⁵`, then `Θ_r^U ≤ 4.54 · 10⁻⁴`. This is `even_residual_le_of_uniform` with `t = 2`
and the two closed sums:
`3 · 86.733 · (1.5 · 10⁻⁵)² + 1.5 · 9.6397 · 10⁻⁸ = 2.03140275 · 10⁻⁷`
is below `(4.54 · 10⁻⁴)² = 2.06116 · 10⁻⁷`. So the budget inequality can be met, and (4.77) is
reduced to the operator family alone. The hypothesis is not proved in this module; the row
program of `ExactCert/OperatorRows/` proves it (`November.even_residual_le`,
`EvenResidualBound.lean`). -/
theorem even_residual_le_of_operator_le
    (hX : ∀ j : Fin 18, ∫ y, ‖DecayingCoefficients.fieldOperator profile (operatorEven j) y -
      tableField 22 (inverseTable j) y‖ ^ 2 ≤ (15 / 10 ^ 6 : ℝ) ^ 2) : EvenResidualLe := by
  refine even_residual_le_of_uniform (X := 15 / 10 ^ 6) (t := 2) (by norm_num) (by norm_num)
    hX ?_
  rw [evenQAbsSum, inverseSecondSum, evenQAbsSumNum_eq, inverseSecondSumNum_eq]
  norm_num

end NavierStokes.Nonuniqueness.Exact.November
