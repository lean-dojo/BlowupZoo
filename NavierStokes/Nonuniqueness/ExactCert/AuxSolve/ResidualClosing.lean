/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.AuxSolve.Reduction
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.GramCheck
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryMassFinal
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.CrossFinal

/-!
# The residual of the solve of the trial from three norms and one lower bound

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is
`‖Z - η w̄‖² ≤ 4.6·10⁻³` at `η = 0.23187`. The exact reduction
(`November.integral_norm_sq_auxiliaryResidual_sub_smul_le`) bounds it by numbers of four kinds:
the two numbers of the normalization, three norms, a lower bound of one pairing sum and an
upper bound of the form of `GQ`. Which of them are known with no hypothesis, and what is left
when they are put in?

## The idea

With `T⁰` the table part of the residual and `S = ∑_j c⁰_j q_j` the combination of the fields of
the range at the stored centres, `‖T⁰ - S‖² = ‖T⁰‖² - 2 ⟨T⁰, S⟩ + ‖S‖²`. The last term is at most
`148.3543` (`dotProduct_gramQOdd_mulVec_centerC_le`), the normalization of the eigenfunction
gives `|ρ - 1| ≤ 2001/10⁹` and `|γ ρ| ≤ 75/10⁶`, and Young's inequality is taken with the
parameter `1/100`. So the residual follows from upper bounds `n`, `a`, `d` of the three norms
`‖T⁰‖²`, `‖A⁰‖²`, `‖Δv‖²`, a lower bound `P` of the one pairing `⟨T⁰, S⟩ = ∑_j c⁰_j ⟨T⁰, q_j⟩`, and
an inequality between these four numbers. The pairing enters only from below: an enclosure
of each of the 25 pairings is not needed.

## Main results

* `abs_integral_inner_rawAuxiliary_vbar_mul_inv_rawNorm_le` (one example, the November data,
  no hypothesis): `|γ ρ| ≤ 75/10⁶`.
* `integral_norm_sq_auxiliaryResidual_sub_smul_le_of_norms_of_le_pairingSum` (one example,
  the November data; all numbers `n`, `a`, `d`, `P`): the bound `46/10⁴` of the residual of
  the solve from the three norms, the lower bound of the pairing and
  `1.01 (n - 2 P + 148.3543) + 101 (2 (2001/10⁹)² a + 2 (75/10⁶)² d) ≤ 46/10⁴`.

## Relations

`November.integral_norm_sq_auxiliaryResidual_sub_smul_le` (`Exact/AuxSolve/Reduction.lean`),
`dotProduct_gramQOdd_mulVec_centerC_le` (`GramCheck.lean`),
`OddFields.abs_inv_rawNorm_sub_one_le`, `OddFields.abs_integral_inner_rawAuxiliary_vbar_le`. The
conclusion is the field `solveResidual` of `OddMatrix.AuxiliaryEnclosures`. With the float
values `148.377832`, `44.0695`, `2.66664` of the three norms and `148.365371` of the pairing
the left side of the inequality is `1.41·10⁻³`, of which `1.27·10⁻³` is the room of the bound
`148.3543` of `c⁰ᵀ GQ c⁰` over its float value `148.35304`. With the bounds `148.37784`,
`44.0745`, `2.66691` of the period family it holds for every `P ≥ 148.3638`.

## What stays open

The three norms come from the period family (`PeriodBound.lean`) and the lower bound of the
pairing from the 25 integrals over the ball; neither is proved here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open MeasureTheory
open NavierStokes.Nonuniqueness.Exact.November NavierStokes.Nonuniqueness.Exact.OddMatrix
open scoped RealInnerProductSpace Matrix

/-- **`|γ ρ| ≤ 75/10⁶`** for the pairing `γ = ∫ ⟨w̄, v̄⟩` of the stored trial with the normalized
eigenfunction and `ρ = ‖v_raw‖⁻¹`, with no hypothesis: `|γ| ≤ 74/10⁶`
(`OddFields.abs_integral_inner_rawAuxiliary_vbar_le`) and `|ρ| ≤ 1 + 2001/10⁹`
(`OddFields.abs_inv_rawNorm_sub_one_le`). -/
theorem abs_integral_inner_rawAuxiliary_vbar_mul_inv_rawNorm_le :
    |(∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫) * rawNorm⁻¹| ≤ 75 / 10 ^ 6 := by
  have h1 := OddFields.abs_integral_inner_rawAuxiliary_vbar_le
  have h2 := OddFields.abs_inv_rawNorm_sub_one_le
  have h3 : |rawNorm⁻¹| ≤ 1 + 2001 / 10 ^ 9 := by
    have h4 := abs_sub_abs_le_abs_sub rawNorm⁻¹ 1
    rw [abs_one] at h4
    linarith
  rw [abs_mul]
  calc |∫ y, ⟪rawAuxiliary.cartesianVelocity y, vbar y⟫| * |rawNorm⁻¹|
      ≤ 74 / 10 ^ 6 * (1 + 2001 / 10 ^ 9) :=
        mul_le_mul h1 h3 (abs_nonneg _) (by norm_num)
    _ ≤ 75 / 10 ^ 6 := by norm_num

/-- **The residual of the solve of the trial from three norms and a lower bound of one
pairing.** Let `‖T⁰‖² ≤ n`, `‖A⁰‖² ≤ a`, `‖Δv‖² ≤ d` for the table part of the residual at
`η = 23187/100000`, the adjoint part and the Laplacian of the stored eigenfunction, let
`P ≤ ∑_j c⁰_j ⟨T⁰, q_j⟩` for the stored centres, and let

`1.01 (n - 2 P + 148.3543) + 101 (2 (2001/10⁹)² a + 2 (75/10⁶)² d) ≤ 46/10⁴`.

Then `‖Z - η w̄‖² ≤ 46/10⁴`, the field `solveResidual` of `OddMatrix.AuxiliaryEnclosures`. It
is `November.integral_norm_sq_auxiliaryResidual_sub_smul_le` at the stored centres and the
parameter `1/100`, with the bound `148.3543` of `c⁰ᵀ GQ c⁰` and the two numbers of the
normalization. -/
theorem integral_norm_sq_auxiliaryResidual_sub_smul_le_of_norms_of_le_pairingSum {n a d P : ℝ}
    (hn : ∫ y, ‖auxiliaryTablePart (23187 / 100000) y‖ ^ 2 ≤ n)
    (ha : ∫ y, ‖auxiliaryAdjointPart y‖ ^ 2 ≤ a)
    (hd : ∫ y, ‖PDE.laplacian rawEigenfunction.cartesianVelocity y‖ ^ 2 ≤ d)
    (hP : P ≤ ∑ j, ((centerC j : ℚ) : ℝ) *
      ∫ y, ⟪auxiliaryTablePart (23187 / 100000) y, qOdd j y⟫)
    (hnum : (1 + 1 / 100) * (n - 2 * P + 1483543 / 10 ^ 4) +
      (1 + 100) * (2 * (2001 / 10 ^ 9) ^ 2 * a + 2 * (75 / 10 ^ 6) ^ 2 * d) ≤ 46 / 10 ^ 4) :
    ∫ x, ‖auxiliaryResidual (fun j ↦ ((centerC j : ℚ) : ℝ)) x -
      (23187 / 100000 : ℝ) • rawAuxiliary.cartesianVelocity x‖ ^ 2 ≤ 46 / 10 ^ 4 := by
  refine (integral_norm_sq_auxiliaryResidual_sub_smul_le (fun j ↦ ((centerC j : ℚ) : ℝ))
    (23187 / 100000) (t := 1 / 100) (by norm_num) OddFields.abs_inv_rawNorm_sub_one_le
    abs_integral_inner_rawAuxiliary_vbar_mul_inv_rawNorm_le hn ha hd hP
    dotProduct_gramQOdd_mulVec_centerC_le).trans ?_
  have h100 : (1 + 1 / (1 / 100) : ℝ) = 1 + 100 := by norm_num
  rw [h100]
  linarith

end NavierStokes.Nonuniqueness.Exact.AuxSolve
