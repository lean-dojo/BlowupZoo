/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationSymmetry
public import NavierStokes.Nonuniqueness.Profile.FrozenCandidate
public import NavierStokes.Nonuniqueness.Profile.GradientSymmetry

/-!
# The fluid compensation inequality in frame coefficients

At a nonzero point `x` with polar angle `θ` the coefficients `w j = ⟪e_j, v⟫` of a vector `v` in
the spherical frame are orthonormal coordinates, so `‖v‖ ^ 2 = ∑ w i ^ 2` and the pairing
`⟪(DU + Q) v, v⟫` of the velocity derivative of `frozenCandidate` plus the published
compensation is `∑ᵢⱼ w i w j (G i j + S i j)`, with the gradient tables `G` at the compactified
radius `arctan (‖x‖ / 22)` and the stored compensation matrix `S` at `(‖x‖, θ)`. Both matrices
are conjugated by `diag (1, -1, 1)` under `θ ↦ π - θ`, so the lower bound
`-η ‖v‖ ^ 2 ≤ ⟪(DU + Q) v, v⟫` at every nonzero point follows from the bound in frame
coefficients on the meridian quarter plane `r > 0`, `θ ∈ [0, π/2]`
(`frozen_fluid_compensation_of_quarter`).
-/

public section

namespace NavierStokes.SpectralProfile

open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical Nonuniqueness
open scoped RealInnerProductSpace

/-- The pairing `⟪A v, v⟫` in the frame coefficients of `v`. -/
private theorem inner_apply_self_eq_sum_frame (θ φ : ℝ) (A : ℝ^3 →L[ℝ] ℝ^3) (v : ℝ^3) :
    ⟪A v, v⟫ = ∑ i, ∑ j, ⟪frame θ φ i, v⟫ * ⟪frame θ φ j, v⟫ *
      ⟪frame θ φ i, A (frame θ φ j)⟫ := by
  conv_lhs => rw [← frameVector_inner_frame θ φ v]
  simp only [frameVector, Fintype.linearCombination_apply, map_sum, map_smul, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (frame θ φ i)]
  ring

/-- The frame components of the Cartesian operator of a component matrix are its entries. -/
private theorem inner_frame_matrixInFrame_frame (θ φ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) : ⟪frame θ φ i, matrixInFrame θ φ A (frame θ φ j)⟫ = A i j := by
  simp [matrixInFrame_eq_sum_rankOne, inner_sum, real_inner_smul_right,
    orthonormal_iff_ite.mp (orthonormal_frame θ φ)]

/-- The pointwise fluid compensation inequality at every nonzero point follows from the
inequality in frame coefficients on the meridian quarter plane `r > 0`, `θ ∈ [0, π/2]`. For
`θ > π/2` the bound at `π - θ` is applied to the coefficients `ε i * w i`, with `ε` the
equatorial signs. -/
theorem frozen_fluid_compensation_of_quarter {η : ℝ}
    (h : ∀ r : ℝ, 0 < r → ∀ θ ∈ Set.Icc 0 (Real.pi / 2), ∀ w : Fin 3 → ℝ,
      -η * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, w i * w j *
        ((frozenCandidate.gradientTrig i j).eval (Real.arctan (r / 22)) θ +
          publishedCompensation.sphericalMatrix r θ i j))
    (x : ℝ^3) (hx : x ≠ 0) (v : ℝ^3) :
    -η * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ frozenCandidate.cartesianVelocity x v +
      publishedCompensation.cartesianOperator x v, v⟫ := by
  set θ := polarAngle x
  set φ := azimuthalAngle x
  set w : Fin 3 → ℝ := fun k ↦ ⟪frame θ φ k, v⟫
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : 0 < frozenCandidate.scale := by rw [frozenCandidate_scale]; norm_num
  have hv : ‖v‖ ^ 2 = ∑ i, w i ^ 2 := by
    conv_lhs => rw [← frameVector_inner_frame θ φ v]
    exact norm_sq_frameVector θ φ w
  have hG (i j : Fin 3) :
      ⟪frame θ φ i, (fderiv ℝ frozenCandidate.cartesianVelocity x +
        publishedCompensation.cartesianOperator x) (frame θ φ j)⟫ =
      (frozenCandidate.gradientTrig i j).eval (Real.arctan (‖x‖ / 22)) θ +
        publishedCompensation.sphericalMatrix ‖x‖ θ i j := by
    rw [add_apply, inner_add_right, frozenCandidate.frame_fderiv_cartesianVelocity hs hx,
      frozenCandidate_scale, CompensationCoefficients.cartesianOperator,
      inner_frame_matrixInFrame_frame]
  rw [← add_apply, inner_apply_self_eq_sum_frame θ φ, hv]
  simp only [hG]
  rcases le_or_gt θ (Real.pi / 2) with hθ | hθ
  · exact h ‖x‖ hr θ ⟨Real.arccos_nonneg _, hθ⟩ w
  · have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
    let ε := CandidateCoefficients.equatorialSign
    have hε (i : Fin 3) : ε i ^ 2 = 1 := by
      fin_cases i <;> norm_num [ε, CandidateCoefficients.equatorialSign]
    have hε' (i : Fin 3) : (![1, -1, 1] : Fin 3 → ℝ) i = ε i := by
      fin_cases i <;> simp [ε, CandidateCoefficients.equatorialSign]
    calc -η * ∑ i, w i ^ 2 = -η * ∑ i, (ε i * w i) ^ 2 := by
          simp only [mul_pow, hε, one_mul]
      _ ≤ _ := h ‖x‖ hr (Real.pi - θ) ⟨by linarith, by linarith⟩ fun i ↦ ε i * w i
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hG' := frozenCandidate.gradientTrig_eval_pi_sub i j (Real.arctan (‖x‖ / 22))
          (Real.pi - θ)
        have hS' := publishedCompensation.sphericalMatrix_pi_sub ‖x‖ (Real.pi - θ) i j
        rw [sub_sub_cancel] at hG' hS'
        rw [hG', hS', hε', hε']
        ring

end NavierStokes.SpectralProfile
