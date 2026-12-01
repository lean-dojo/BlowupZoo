/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Decay
public import PDE.Analysis.Calculus.Radial.AngularDerivative

/-!
# Whole-space gradient decay of the spectral profile

The first radial derivative and the derivative of normalization give
inverse-square decay of the Cartesian velocity derivative. Compactness
bounds the polynomial angular kernels and their derivatives on the unit
ball. Local Lipschitz regularity handles the origin, where the totalized
Fréchet derivative need not be a classical derivative.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open Polynomial Metric NormedSpace PDE.Analysis.Radial
open scoped NNReal Topology BigOperators
open PDE.Analysis.Radial (exists_norm_comp_normalize_le exists_one_add_norm_pow_bound_of_near_far)

/-- A radial factor with inverse-radius value and inverse-square derivative bounds, times a
continuously differentiable field of the normalized point, has an inverse-square Cartesian
derivative bound away from zero. -/
theorem exists_inv_radius_sq_bound_fderiv_radial_smul_normalize {f : ℝ → ℝ} {a d : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hf : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ f r)
    (hfa : ∀ r : ℝ, 0 < r → |f r| ≤ a / r) (hfd : ∀ r : ℝ, 0 < r → |deriv f r| ≤ d / r ^ 2)
    {H : ℝ^3 → ℝ^3} (hH : ContDiff ℝ 1 H) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ (fun y ↦ f ‖y‖ • H (normalize y)) x‖ ≤ C / ‖x‖ ^ 2 := by
  obtain ⟨A, hA, hA_bound⟩ := exists_norm_comp_normalize_le hH.continuous
  obtain ⟨D, hD, hD_bound⟩ := exists_norm_comp_normalize_le
    (hH.continuous_fderiv (by norm_num))
  refine ⟨a * D * 2 + d * A, by positivity, fun x hx ↦ ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine (norm_fderiv_radial_smul_normalize_le hx (hf _ hr)
    ((hH.differentiable (by norm_num)) (normalize x))).trans ?_
  calc
    _ ≤ (a / ‖x‖) * D * (2 / ‖x‖) + (d / ‖x‖ ^ 2) * A :=
      add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (hfa _ hr) (hD_bound x) (norm_nonneg _) (by positivity)) (by positivity))
        (mul_le_mul (hfd _ hr) (hA_bound x) (norm_nonneg _) (by positivity))
    _ = (a * D * 2 + d * A) / ‖x‖ ^ 2 := by field_simp

/-- The sum of two fields, each differentiable off zero with an inverse-power derivative
bound, has an inverse-power derivative bound. -/
theorem exists_inv_radius_pow_bound_fderiv_add (n : ℕ) {U V : ℝ^3 → ℝ^3}
    (hUd : ∀ {x : ℝ^3}, x ≠ 0 → DifferentiableAt ℝ U x)
    (hVd : ∀ {x : ℝ^3}, x ≠ 0 → DifferentiableAt ℝ V x)
    (hU : ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖fderiv ℝ U x‖ ≤ C / ‖x‖ ^ n)
    (hV : ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖fderiv ℝ V x‖ ≤ C / ‖x‖ ^ n) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖fderiv ℝ (fun y ↦ U y + V y) x‖ ≤ C / ‖x‖ ^ n := by
  obtain ⟨R, hR, hRbound⟩ := hU
  obtain ⟨S, hS, hSbound⟩ := hV
  refine ⟨R + S, add_nonneg hR hS, fun x hx ↦ ?_⟩
  rw [fderiv_fun_add (hUd hx) (hVd hx)]
  exact (norm_add_le _ _).trans (by
    simpa only [add_div] using add_le_add (hRbound x hx) (hSbound x hx))

/-- A finite sum of mode pairs, each differentiable off zero with an inverse-power
derivative bound, has an inverse-power derivative bound. -/
theorem exists_inv_radius_pow_bound_fderiv_sum_add (n : ℕ) {L : ℕ}
    {U V : Fin L → ℝ^3 → ℝ^3}
    (hUd : ∀ l {x : ℝ^3}, x ≠ 0 → DifferentiableAt ℝ (U l) x)
    (hVd : ∀ l {x : ℝ^3}, x ≠ 0 → DifferentiableAt ℝ (V l) x)
    (hU : ∀ l, ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖fderiv ℝ (U l) x‖ ≤ C / ‖x‖ ^ n)
    (hV : ∀ l, ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖fderiv ℝ (V l) x‖ ≤ C / ‖x‖ ^ n) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ (fun y ↦ ∑ l, (U l y + V l y)) x‖ ≤ C / ‖x‖ ^ n := by
  choose R hR hRbound using fun l ↦
    exists_inv_radius_pow_bound_fderiv_add n (hUd l) (hVd l) (hU l) (hV l)
  refine ⟨∑ l, R l, Finset.sum_nonneg (fun l _ ↦ hR l), fun x hx ↦ ?_⟩
  rw [fderiv_fun_sum (A := fun l y ↦ U l y + V l y) (u := Finset.univ)
    (fun l _ ↦ (hUd l hx).add (hVd l hx))]
  calc
    _ ≤ ∑ l : Fin L, ‖fderiv ℝ (fun y ↦ U l y + V l y) x‖ := norm_sum_le _ _
    _ ≤ ∑ l : Fin L, R l / ‖x‖ ^ n := Finset.sum_le_sum fun l _ ↦ hRbound l x hx
    _ = _ := (Finset.sum_div _ _ _).symm

/-- The sum of two fields, each differentiable off zero with an inverse-square derivative
bound, has an inverse-square derivative bound. -/
theorem exists_inv_radius_sq_bound_fderiv_add {U V : ℝ^3 → ℝ^3}
    (hUd : ∀ {x : ℝ^3}, x ≠ 0 → DifferentiableAt ℝ U x)
    (hVd : ∀ {x : ℝ^3}, x ≠ 0 → DifferentiableAt ℝ V x)
    (hU : ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖fderiv ℝ U x‖ ≤ C / ‖x‖ ^ 2)
    (hV : ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖fderiv ℝ V x‖ ≤ C / ‖x‖ ^ 2) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖fderiv ℝ (fun y ↦ U y + V y) x‖ ≤ C / ‖x‖ ^ 2 :=
  exists_inv_radius_pow_bound_fderiv_add 2 hUd hVd hU hV

/-- A finite sum of mode pairs, each differentiable off zero with an inverse-square
derivative bound, has an inverse-square derivative bound. -/
theorem exists_inv_radius_sq_bound_fderiv_sum_add {L : ℕ} {U V : Fin L → ℝ^3 → ℝ^3}
    (hUd : ∀ l {x : ℝ^3}, x ≠ 0 → DifferentiableAt ℝ (U l) x)
    (hVd : ∀ l {x : ℝ^3}, x ≠ 0 → DifferentiableAt ℝ (V l) x)
    (hU : ∀ l, ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖fderiv ℝ (U l) x‖ ≤ C / ‖x‖ ^ 2)
    (hV : ∀ l, ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖fderiv ℝ (V l) x‖ ≤ C / ‖x‖ ^ 2) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ (fun y ↦ ∑ l, (U l y + V l y)) x‖ ≤ C / ‖x‖ ^ 2 :=
  exists_inv_radius_pow_bound_fderiv_sum_add 2 hUd hVd hU hV

/-- A derivative bound on the unit ball and an inverse-square bound away from zero give one
global majorant `C / (1 + ‖x‖)²`, with the totalized derivative at zero. -/
theorem exists_one_add_norm_sq_bound_fderiv {U : ℝ^3 → ℝ^3}
    (hloc : ∃ K : ℝ≥0, ∀ x : ℝ^3, ‖x‖ ≤ 1 → ‖fderiv ℝ U x‖ ≤ K)
    (hfar : ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖fderiv ℝ U x‖ ≤ C / ‖x‖ ^ 2) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ U x‖ ≤ C / (1 + ‖x‖) ^ 2 := by
  obtain ⟨K, hK⟩ := hloc
  exact exists_one_add_norm_pow_bound_of_near_far 2 (fun x ↦ norm_nonneg _) ⟨K, hK⟩ hfar

/-- A derivative bound on the unit ball and an inverse-cube bound away from zero give one
global majorant `C / (1 + ‖x‖)³`, with the totalized derivative at zero. -/
theorem exists_one_add_norm_cube_bound_fderiv {U : ℝ^3 → ℝ^3}
    (hloc : ∃ K : ℝ≥0, ∀ x : ℝ^3, ‖x‖ ≤ 1 → ‖fderiv ℝ U x‖ ≤ K)
    (hfar : ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 → ‖fderiv ℝ U x‖ ≤ C / ‖x‖ ^ 3) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ U x‖ ≤ C / (1 + ‖x‖) ^ 3 := by
  obtain ⟨K, hK⟩ := hloc
  exact exists_one_add_norm_pow_bound_of_near_far 3 (fun x ↦ norm_nonneg _) ⟨K, hK⟩ hfar

/-- A majorant `C / (1 + ‖x‖)²` bounds the derivative globally by `C`. -/
theorem exists_global_bound_fderiv_of_one_add_norm_sq {U : ℝ^3 → ℝ^3}
    (h : ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ U x‖ ≤ C / (1 + ‖x‖) ^ 2) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ U x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, fun x ↦ (hbound x).trans ?_⟩
  exact div_le_self hC (by nlinarith [norm_nonneg x])

private theorem exists_inv_radius_sq_bound_physicalAngular {M : ℕ} {scale : ℝ}
    (hscale : 0 < scale) (c : Fin M → ℝ) {H : ℝ^3 → ℝ^3} (hH : ContDiff ℝ 1 H) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ (fun y ↦ physicalRadialMode scale c ‖y‖ • H (normalize y)) x‖ ≤
        C / ‖x‖ ^ 2 :=
  exists_inv_radius_sq_bound_fderiv_radial_smul_normalize
    (mul_nonneg hscale.le (radialCoefficientBudget_nonneg c 0))
    (mul_nonneg hscale.le
      (add_nonneg (radialCoefficientBudget_nonneg c 0) (radialCoefficientBudget_nonneg c 1)))
    (fun r _ ↦ (hasDerivAt_physicalRadialMode scale c r).differentiableAt)
    (fun _ hr ↦ abs_physicalRadialMode_le_inv_radius hscale hr c)
    (fun _ hr ↦ abs_deriv_physicalRadialMode_le_inv_radius_sq hscale hr c) hH

/-- Each meridional mode has inverse-square decay of its full Cartesian derivative. -/
theorem CandidateCoefficients.exists_inv_radius_sq_bound_fderiv_cartesianMeridionalMode
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (l : Fin L) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ (B.cartesianMeridionalMode l) x‖ ≤ C / ‖x‖ ^ 2 := by
  rw [show B.cartesianMeridionalMode l = _ from funext (cartesianMeridionalMode_split B l)]
  exact exists_inv_radius_sq_bound_fderiv_add
    (fun hx ↦ differentiableAt_radial_smul_normalize hx
      (hasDerivAt_physicalRadialMode B.scale (fun m ↦ B.radial m l) _).differentiableAt
      ((contDiff_radialAngularKernel (angularPolynomial L l)).differentiable (by norm_num) _))
    (fun hx ↦ differentiableAt_radial_smul_normalize hx
      (hasDerivAt_physicalRadialMode B.scale
        (polarCoefficients (fun m ↦ B.radial m l) l) _).differentiableAt
      ((contDiff_polarAngularKernel (angularPolynomial L l)).differentiable (by norm_num) _))
    (exists_inv_radius_sq_bound_physicalAngular hscale (fun m ↦ B.radial m l)
      (contDiff_radialAngularKernel (angularPolynomial L l)))
    (exists_inv_radius_sq_bound_physicalAngular hscale
      (polarCoefficients (fun m ↦ B.radial m l) l)
      (contDiff_polarAngularKernel (angularPolynomial L l)))

/-- Each swirl mode has inverse-square decay of its full Cartesian derivative. -/
theorem CandidateCoefficients.exists_inv_radius_sq_bound_fderiv_cartesianAzimuthalMode
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (l : Fin L) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ (B.cartesianAzimuthalMode l) x‖ ≤ C / ‖x‖ ^ 2 := by
  have heq : B.cartesianAzimuthalMode l = fun y ↦
      physicalRadialMode B.scale (fun m ↦ B.swirl m l) ‖y‖ •
        swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ))) (normalize y) :=
    funext fun y ↦ cartesianAzimuthalMode_split B l y
  rw [heq]
  exact exists_inv_radius_sq_bound_physicalAngular hscale (fun m ↦ B.swirl m l)
    (contDiff_swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ))))

/-- The full velocity derivative has inverse-square decay in every Cartesian direction. -/
theorem CandidateCoefficients.exists_inv_radius_sq_bound_fderiv_cartesianVelocity
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖fderiv ℝ B.cartesianVelocity x‖ ≤ C / ‖x‖ ^ 2 :=
  exists_inv_radius_sq_bound_fderiv_sum_add B.differentiableAt_cartesianMeridionalMode
    B.differentiableAt_cartesianAzimuthalMode
    (B.exists_inv_radius_sq_bound_fderiv_cartesianMeridionalMode hscale)
    (B.exists_inv_radius_sq_bound_fderiv_cartesianAzimuthalMode hscale)

/-- The inverse-square majorant is nonsingular at the origin, using the local
Lipschitz bound there rather than a classical derivative assumption. -/
theorem CandidateCoefficients.exists_one_add_norm_sq_bound_fderiv_cartesianVelocity
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3,
      ‖fderiv ℝ B.cartesianVelocity x‖ ≤ C / (1 + ‖x‖) ^ 2 :=
  exists_one_add_norm_sq_bound_fderiv (B.exists_bound_fderiv_cartesianVelocity 1)
    (B.exists_inv_radius_sq_bound_fderiv_cartesianVelocity hscale)

/-- The exact candidate's totalized velocity derivative is globally bounded. -/
theorem CandidateCoefficients.exists_global_bound_fderiv_cartesianVelocity
    {M L : ℕ} (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ B.cartesianVelocity x‖ ≤ C :=
  exists_global_bound_fderiv_of_one_add_norm_sq
    (B.exists_one_add_norm_sq_bound_fderiv_cartesianVelocity hscale)

end NavierStokes.SpectralProfile
