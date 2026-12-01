/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field00
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field01
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field02
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field03
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field04
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field05
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field06
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field07
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field08
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field09
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field10
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field11
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field12
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field13
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field14
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field15
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field16
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field17
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field18
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FrozenEvenFields
public import NavierStokes.Nonuniqueness.Profile.FrozenParameters
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pointwise operator-norm bounds of the derivatives of the even fields

The stored even fields have `‖D u_j(x)‖ ≤ ρ_j` off the origin with `ρ_j = opRho.getD j 0`
(`norm_fderiv_storedEvenField_le_opRho`) and `∑ⱼ ρ_j² ≤ 0.817104`, the sum being about
0.802809 (`sum_sq_opRho_le`). With the factor `(4π)^(-1/2)` of `frozenEvenFields` this
gives the field `even_operator` of the certificates with `Aⱼ = (4π)^(-1/2) ρ_j`, since
`0.817104 ≤ 4 · 3.1415 · (51/200)²` (`even_operator_frozenEvenFields`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The operator norm of the derivative of the velocity of a stored even field. -/
theorem norm_fderiv_storedEvenField_le_opRho (j : Fin 19) {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField j).cartesianVelocity x‖ ≤ ((opRho.getD j 0 : ℚ) : ℝ) := by
  fin_cases j
  · exact norm_fderiv_storedEvenField00_le hx
  · exact norm_fderiv_storedEvenField01_le hx
  · exact norm_fderiv_storedEvenField02_le hx
  · exact norm_fderiv_storedEvenField03_le hx
  · exact norm_fderiv_storedEvenField04_le hx
  · exact norm_fderiv_storedEvenField05_le hx
  · exact norm_fderiv_storedEvenField06_le hx
  · exact norm_fderiv_storedEvenField07_le hx
  · exact norm_fderiv_storedEvenField08_le hx
  · exact norm_fderiv_storedEvenField09_le hx
  · exact norm_fderiv_storedEvenField10_le hx
  · exact norm_fderiv_storedEvenField11_le hx
  · exact norm_fderiv_storedEvenField12_le hx
  · exact norm_fderiv_storedEvenField13_le hx
  · exact norm_fderiv_storedEvenField14_le hx
  · exact norm_fderiv_storedEvenField15_le hx
  · exact norm_fderiv_storedEvenField16_le hx
  · exact norm_fderiv_storedEvenField17_le hx
  · exact norm_fderiv_storedEvenField18_le hx

set_option maxRecDepth 100000 in
/-- The sum of the squared operator-norm radii of the 19 stored even fields is at most
`817104 / 1000000`. -/
theorem sum_sq_opRho_le :
    (∑ j ∈ Finset.range 19, (opRho.getD j 0) ^ 2 : ℚ) ≤ 817104 / 1000000 := by
  decide +kernel

/-- The field `even_operator` of the certificates for the even fields of the correction. -/
theorem even_operator_frozenEvenFields : ∃ A : Fin 19 → ℝ,
    (∀ j x, x ≠ 0 → ‖fderiv ℝ (frozenEvenFields j).cartesianVelocity x‖ ≤ A j) ∧
      ∑ j, A j ^ 2 ≤ (Frozen.operatorNorm : ℝ) ^ 2 := by
  have hc := Ball.eigenvectorNormalization_pos
  refine ⟨fun j ↦ Ball.eigenvectorNormalization * ((opRho.getD j 0 : ℚ) : ℝ),
    fun j x hx ↦ ?_, ?_⟩
  · simp only [cartesianVelocity_frozenEvenFields, fderiv_const_smul_field, Pi.smul_apply,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_storedEvenField_le_opRho j hx) hc.le
  · simp only [mul_pow, ← Finset.mul_sum, Ball.eigenvectorNormalization_sq]
    have hs : ∑ j : Fin 19, ((opRho.getD j 0 : ℚ) : ℝ) ^ 2 ≤ 817104 / 1000000 := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((opRho.getD j 0 : ℚ) : ℝ) ^ 2)]
      have h := (Rat.cast_le (K := ℝ)).mpr sum_sq_opRho_le
      push_cast at h
      exact h
    have hpi := Real.pi_gt_d4
    rw [inv_mul_le_iff₀ (by positivity)]
    refine hs.trans ?_
    norm_num [Frozen.operatorNorm]
    linarith

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
