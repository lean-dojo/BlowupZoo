/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCentres.Bound
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddResidualTable
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGram

/-!
# The pairings of the raw residual columns with `v̄` from pairings with the stored eigenfunction

## Motivation

The bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is reduced to two
propositions of enclosures; one of them is that the 25 pairings `⟨E_j, v̄⟩` of the raw residual
columns at the stored eigenvalue with the normalized eigenfunction are at most `99 · 10⁻⁶` in
absolute value (`OddMatrix.AuxiliaryEnclosures.pairings`). The node family of this folder
encloses the pairings `⟨R_j, v_raw⟩` of the residuals of the stored inverse fields with the
stored, not normalized, eigenfunction. Which bounds of those give the 25 pairings?

## The idea

`E_j = Q ψ̄_j + R_j - μ_j v̄` and `v̄ = ρ v_raw` with `ρ = ‖v_raw‖⁻¹`, so
`⟨E_j, v̄⟩ = ρ (T_j + s_j) - μ_j` with `T_j = ⟨Q ψ̄_j, v_raw⟩` and `s_j = ⟨R_j, v_raw⟩`, because
`⟨v̄, v̄⟩ = 1`. The node family of the block of the eigenfunction gives `T_j` within
`5.76 · 10⁻⁶` of a rational number `sourcePairingQ j` of absolute value at most `3`. Writing

`ρ (T_j + s_j) - μ_j = (ρ - 1)(T_j + s_j) + (T_j - R_j) + (s_j + R_j - μ_j)`, `R_j` for
`sourcePairingQ j`,

the pairing is small as soon as `ρ` is near `1`, `s_j` is bounded, and
`s_j + sourcePairingQ j - μ_j` is small: three facts about numbers.

## Main results

* `abs_inv_rawNorm_sub_one_le_of_mass` (one example; all `η ≤ 1/2`): if the mass `∫ |v_raw|²`
  is within `η` of `1`, then `|‖v_raw‖⁻¹ - 1| ≤ η`. An `example` derives the proved bound
  `2.001 · 10⁻⁶` from it and the proved mass bounds.
* `abs_integral_inner_rawResidualOddAt_vbar_le_of_pairing` (one example, the November data; all
  `ρ`, `σ`, `δ` with `5.76 · 10⁻⁶ + ρ (σ + 3 + 5.76 · 10⁻⁶) + δ ≤ 99 · 10⁻⁶`): if
  `|‖v_raw‖⁻¹ - 1| ≤ ρ`, `|⟨R_j, v_raw⟩| ≤ σ` and
  `|⟨R_j, v_raw⟩ + sourcePairingQ j - μ_j| ≤ δ` for every `j`, then
  `|⟨E_j, v̄⟩| ≤ 99 · 10⁻⁶` for every `j`.

## Relations

`November.integral_inner_rawResidualOddAt_vbar`, `residualTableOdd`
(`Exact/Candidates/OddResidualTable.lean`), `integral_inner_vbar_vbar`
(`Candidates/OddGram.lean`), `integral_inner_vbar_eq_inv_mul`
(`ExactCert/OddFields/CrossFinal.lean`),
`abs_integral_inner_Q_psiOdd_rawEigenfunction_sub_le`, `eigenCrossTotal_center_bounds`,
`sourcePairingQ` (`ExactCert/OddCentres/Bound.lean`), `rawNorm_sq_eq_integral_inner`,
`OddFields.le_integral_inner_rawEigenfunction`, `integral_inner_rawEigenfunction_le`
(`CrossFinal.lean`). The conclusion is the field `pairings`
of `OddMatrix.AuxiliaryEnclosures` (`ExactCert/OddMatrix/Enclosures.lean`). With the proved
`ρ = 2.001 · 10⁻⁶` (`OddFields.abs_inv_rawNorm_sub_one_le`) and `σ = 20.5` the first two terms
are `5.3 · 10⁻⁵`.

## What stays open

The three hypotheses about `⟨R_j, v_raw⟩` are what the node family of this folder has to give
(`PeriodSums.lean` and the sums over its stored values); none is proved here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open MeasureTheory PDE.Analysis NavierStokes.Nonuniqueness.Exact.November
open scoped RealInnerProductSpace

/-- **The inverse norm of the stored eigenfunction from its mass.** If the mass `∫ |v_raw|²` is
within `η ≤ 1/2` of `1`, then `|‖v_raw‖⁻¹ - 1| ≤ η`: with `r = ‖v_raw‖`,
`r⁻¹ - 1 = (1 - r²) / (r (1 + r))` and `r (1 + r) ≥ 1` because `r² ≥ 1/2`. -/
theorem abs_inv_rawNorm_sub_one_le_of_mass {η : ℝ} (hη : η ≤ 1 / 2)
    (h : |(∫ x, ⟪rawEigenfunction.cartesianVelocity x, rawEigenfunction.cartesianVelocity x⟫) -
      1| ≤ η) : |rawNorm⁻¹ - 1| ≤ η := by
  rw [← rawNorm_sq_eq_integral_inner] at h
  have hr := rawNorm_pos
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hr7 : 7 / 10 ≤ rawNorm := by
    by_contra hlt
    nlinarith [not_le.mp hlt]
  have hden : 1 ≤ rawNorm * (1 + rawNorm) := by nlinarith
  have e : rawNorm⁻¹ - 1 = (1 - rawNorm ^ 2) / (rawNorm * (1 + rawNorm)) := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < rawNorm * (1 + rawNorm)),
    div_le_iff₀ (by positivity)]
  have h3 : |1 - rawNorm ^ 2| ≤ η := by
    rw [abs_sub_comm]
    exact h
  nlinarith [abs_nonneg (1 - rawNorm ^ 2)]

/-- The proved bound `|‖v_raw‖⁻¹ - 1| ≤ 2.001 · 10⁻⁶` is the case `η = 2 · 10⁻⁶` of
`abs_inv_rawNorm_sub_one_le_of_mass`, with the proved bounds of the mass. -/
example : type_of% @OddFields.abs_inv_rawNorm_sub_one_le :=
  (abs_inv_rawNorm_sub_one_le_of_mass (η := 2 / 10 ^ 6) (by norm_num) (abs_le.mpr
    ⟨by linarith [OddFields.le_integral_inner_rawEigenfunction],
      by linarith [OddFields.integral_inner_rawEigenfunction_le]⟩)).trans (by norm_num)

/-- **The 25 pairings `⟨E_j, v̄⟩` from the pairings `⟨R_j, v_raw⟩`**, for the November data and
the raw residual columns at the stored eigenvalue. Let `|‖v_raw‖⁻¹ - 1| ≤ ρ`, and for every `j`
let `s_j = ∫ ⟨R_j, v_raw⟩`, the pairing of the residual of the stored inverse field `j` with
the stored eigenfunction, satisfy `|s_j| ≤ σ` and `|s_j + sourcePairingQ j - μ_j| ≤ δ`. If
`5.76 · 10⁻⁶ + ρ (σ + 3 + 5.76 · 10⁻⁶) + δ ≤ 99 · 10⁻⁶`, then `|∫ ⟨E_j, v̄⟩| ≤ 99 · 10⁻⁶` for
every `j`: the hypothesis `pairings` of (4.87). The pairing is
`ρ (T_j + s_j) - μ_j` with `T_j = ∫ ⟨Q ψ̄_j, v_raw⟩`, which is within `5.76 · 10⁻⁶` of
`sourcePairingQ j`, a number of absolute value at most `3`. -/
theorem abs_integral_inner_rawResidualOddAt_vbar_le_of_pairing {ρ σ δ : ℝ}
    (hρ : |rawNorm⁻¹ - 1| ≤ ρ)
    (hσ : ∀ j, |∫ x, ⟪(rawInverseOdd j).rawResidual profile rawEigenvalue x,
      rawEigenfunction.cartesianVelocity x⟫| ≤ σ)
    (hδ : ∀ j, |(∫ x, ⟪(rawInverseOdd j).rawResidual profile rawEigenvalue x,
      rawEigenfunction.cartesianVelocity x⟫) + (sourcePairingQ j : ℝ) - multiplier j| ≤ δ)
    (hsum : 576 / 10 ^ 8 + ρ * (σ + 3 + 576 / 10 ^ 8) + δ ≤ 99 / 10 ^ 6) (j : Fin 25) :
    |∫ x, ⟪rawResidualOddAt rawEigenvalue j x, vbar x⟫| ≤ 99 / 10 ^ 6 := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ,
      T = ∫ x, ⟪Q x (psiOdd j x), rawEigenfunction.cartesianVelocity x⟫ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∫ x, ⟪(rawInverseOdd j).rawResidual profile rawEigenvalue x,
      rawEigenfunction.cartesianVelocity x⟫ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = rawNorm⁻¹ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (sourcePairingQ j : ℝ) := ⟨_, rfl⟩
  have hmem := (isTableField_rawResidual_rawInverseOdd rawEigenvalue j).memLp
  -- the pairing is `c T + (c s - μ_j)`
  have e1 : ∫ x, ⟪rawResidualOddAt rawEigenvalue j x, vbar x⟫ = c * T + (c * s - multiplier j) := by
    rw [integral_inner_rawResidualOddAt_vbar]
    congr 1
    · have hq : ∀ x, ⟪qOdd j x, vbar x⟫ =
          (oddEigenTable.eigenvalue j)⁻¹ * ⟪Q x (psiOdd j x), vbar x⟫ := fun x ↦ by
        rw [qOdd, real_inner_smul_left]
      simp only [hq]
      rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (oddEigenTable.eigenvalue_ne_zero j),
        one_mul, integral_inner_vbar_eq_inv_mul, hT, hc]
    · have hpt : (fun x ↦ ⟪residualTableOdd rawEigenvalue j x, vbar x⟫) = fun x ↦
          ⟪(rawInverseOdd j).rawResidual profile rawEigenvalue x, vbar x⟫ -
            multiplier j * ⟪vbar x, vbar x⟫ := by
        funext x
        rw [residualTableOdd, Pi.sub_apply, Pi.smul_apply, inner_sub_left, real_inner_smul_left]
      rw [hpt, integral_sub (integrable_inner_of_memLp_two hmem memLp_vbar)
        ((integrable_inner_of_memLp_two memLp_vbar memLp_vbar).const_mul _),
        integral_const_mul, integral_inner_vbar_vbar, mul_one, integral_inner_vbar_eq_inv_mul,
        hs, hc]
  -- the three numbers
  have h1 : |T - R| ≤ 576 / 10 ^ 8 := by
    rw [hT, hR]
    exact abs_integral_inner_Q_psiOdd_rawEigenfunction_sub_le j
  obtain ⟨-, h3, h4⟩ := eigenCrossTotal_center_bounds j
  have h3' : ((-3 : ℚ) : ℝ) ≤ (sourcePairingQ j : ℝ) := Rat.cast_le.mpr h3
  have h4' : (sourcePairingQ j : ℝ) ≤ ((3 : ℚ) : ℝ) := Rat.cast_le.mpr h4
  push_cast at h3' h4'
  have hR3 : |R| ≤ 3 := by
    rw [hR]
    exact abs_le.mpr ⟨h3', h4'⟩
  have hT3 : |T| ≤ 3 + 576 / 10 ^ 8 := by
    have h := abs_sub_abs_le_abs_sub T R
    linarith
  have hs' : |s| ≤ σ := by
    rw [hs]
    exact hσ j
  have hd : |s + R - multiplier j| ≤ δ := by
    rw [hs, hR]
    exact hδ j
  have hc' : |c - 1| ≤ ρ := by
    rw [hc]
    exact hρ
  have hm : |(c - 1) * (T + s)| ≤ ρ * (σ + 3 + 576 / 10 ^ 8) := by
    rw [abs_mul]
    refine mul_le_mul hc' ((abs_add_le T s).trans (by linarith)) (abs_nonneg _)
      ((abs_nonneg _).trans hc')
  have hsplit : c * T + (c * s - multiplier j) =
      (c - 1) * (T + s) + (T - R) + (s + R - multiplier j) := by ring
  rw [e1, hsplit]
  refine (abs_add_le _ _).trans ?_
  have h5 := abs_add_le ((c - 1) * (T + s)) (T - R)
  linarith

end NavierStokes.Nonuniqueness.Exact.OddPairing
