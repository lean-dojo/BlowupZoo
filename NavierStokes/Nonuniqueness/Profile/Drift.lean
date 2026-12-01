/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.DriftRadial
public import PDE.Fluid.NavierStokes.Selfsimilar.VelocityDrift
public import NavierStokes.Nonuniqueness.Profile.GradientDecay
public import PDE.Analysis.Calculus.Radial.EulerDerivative

/-!
# Cartesian self-similar drift decay

The stationary self-similar equation contains `U + x · ∇U`. Each normalized
angular field has zero Euler derivative. The radial cancellation therefore
gives inverse-cubic decay of the full Cartesian drift, despite the velocity's
inverse-radius tail.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open Polynomial NormedSpace Metric PDE.Analysis.Radial
open scoped BigOperators

private theorem velocityDrift_add {U V : ℝ^3 → ℝ^3} {x : ℝ^3}
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) :
    velocityDrift (fun y ↦ U y + V y) x = velocityDrift U x + velocityDrift V x := by
  rw [velocityDrift, fderiv_fun_add hU hV]
  simp only [add_apply, velocityDrift]
  abel

private theorem velocityDrift_sum {ι : Type*} {s : Finset ι} {U : ι → ℝ^3 → ℝ^3}
    {x : ℝ^3} (hU : ∀ i ∈ s, DifferentiableAt ℝ (U i) x) :
    velocityDrift (fun y ↦ ∑ i ∈ s, U i y) x = ∑ i ∈ s, velocityDrift (U i) x := by
  rw [velocityDrift, fderiv_fun_sum hU]
  simp only [sum_apply, velocityDrift, Finset.sum_add_distrib]

private theorem exists_cube_bound_velocityDrift_radial {M : ℕ} (scale : ℝ)
    (c : Fin M → ℝ) {H : ℝ^3 → ℝ^3} (hH : ContDiff ℝ 1 H) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖velocityDrift (fun y ↦ physicalRadialMode scale c ‖y‖ • H (NormedSpace.normalize y)) x‖ ≤
        C * Real.cos (Real.arctan (‖x‖ / scale)) ^ 3 := by
  obtain ⟨A, hA, hangular⟩ :=
    PDE.Analysis.Radial.exists_norm_comp_normalize_le hH.continuous
  let K := radialCoefficientBudget c 0 + radialCoefficientBudget c 2
  refine ⟨K * A, mul_nonneg (add_nonneg (radialCoefficientBudget_nonneg c 0)
    (radialCoefficientBudget_nonneg c 2)) hA.le, fun x _ ↦ ?_⟩
  rw [velocityDrift, fderiv_radial_smul_normalize_apply_self
    (hasDerivAt_physicalRadialMode scale c ‖x‖).differentiableAt
    ((hH.differentiable (by norm_num)) _), ← add_smul, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (abs_physicalRadialMode_add_radius_mul_deriv_le scale c ‖x‖)
    (hangular x) (norm_nonneg _)
    (mul_nonneg (add_nonneg (radialCoefficientBudget_nonneg c 0)
      (radialCoefficientBudget_nonneg c 2))
      (pow_nonneg (Real.cos_arctan_pos _).le 3))).trans_eq (by ring)

/-- The full Cartesian velocity drift has an inverse-cubic compactification bound. -/
theorem CandidateCoefficients.exists_cube_compactification_bound_velocityDrift {M L : ℕ}
    (B : CandidateCoefficients M L) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖velocityDrift B.cartesianVelocity x‖ ≤
        C * Real.cos (Real.arctan (‖x‖ / B.scale)) ^ 3 := by
  have hradial (l : Fin L) := exists_cube_bound_velocityDrift_radial B.scale
    (fun m ↦ B.radial m l) (contDiff_radialAngularKernel (angularPolynomial L l))
  have hpolar (l : Fin L) := exists_cube_bound_velocityDrift_radial B.scale
    (polarCoefficients (fun m ↦ B.radial m l) l)
    (contDiff_polarAngularKernel (angularPolynomial L l))
  have hswirl (l : Fin L) := exists_cube_bound_velocityDrift_radial B.scale
    (fun m ↦ B.swirl m l) (contDiff_swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ))))
  choose R hR hRbound using hradial
  choose P hP hPbound using hpolar
  choose S hS hSbound using hswirl
  refine ⟨∑ l, (R l + P l + S l),
    Finset.sum_nonneg (fun l _ ↦ add_nonneg (add_nonneg (hR l) (hP l)) (hS l)),
    fun x hx ↦ ?_⟩
  let f (l : Fin L) := fun y : ℝ^3 ↦
    physicalRadialMode B.scale (fun m ↦ B.radial m l) ‖y‖ •
      radialAngularKernel (angularPolynomial L l) (NormedSpace.normalize y)
  let g (l : Fin L) := fun y : ℝ^3 ↦
    physicalRadialMode B.scale (polarCoefficients (fun m ↦ B.radial m l) l) ‖y‖ •
      polarAngularKernel (angularPolynomial L l) (NormedSpace.normalize y)
  let h (l : Fin L) := fun y : ℝ^3 ↦
    physicalRadialMode B.scale (fun m ↦ B.swirl m l) ‖y‖ •
      swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ))) (NormedSpace.normalize y)
  have hdf (l : Fin L) : DifferentiableAt ℝ (f l) x :=
    differentiableAt_radial_smul_normalize hx
      (hasDerivAt_physicalRadialMode B.scale (fun m ↦ B.radial m l) ‖x‖).differentiableAt
      ((contDiff_radialAngularKernel (angularPolynomial L l)).differentiable (by norm_num) _)
  have hdg (l : Fin L) : DifferentiableAt ℝ (g l) x :=
    differentiableAt_radial_smul_normalize hx
      (hasDerivAt_physicalRadialMode B.scale
        (polarCoefficients (fun m ↦ B.radial m l) l) ‖x‖).differentiableAt
      ((contDiff_polarAngularKernel (angularPolynomial L l)).differentiable (by norm_num) _)
  have hdh (l : Fin L) : DifferentiableAt ℝ (h l) x :=
    differentiableAt_radial_smul_normalize hx
      (hasDerivAt_physicalRadialMode B.scale (fun m ↦ B.swirl m l) ‖x‖).differentiableAt
      ((contDiff_swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ)))).differentiable
        (by norm_num) _)
  have heq : B.cartesianVelocity = fun y ↦ ∑ l : Fin L, (f l y + g l y + h l y) := by
    funext y
    unfold CandidateCoefficients.cartesianVelocity
    apply Finset.sum_congr rfl
    intro l _
    rw [cartesianMeridionalMode_split, cartesianAzimuthalMode_split]
    rfl
  rw [heq, velocityDrift_sum (U := fun l y ↦ f l y + g l y + h l y)
    (s := Finset.univ) (fun l _ ↦ ((hdf l).add (hdg l)).add (hdh l))]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l _
  rw [velocityDrift_add (U := fun y ↦ f l y + g l y) (V := h l)
    ((hdf l).add (hdg l)) (hdh l),
    velocityDrift_add (hdf l) (hdg l)]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add (hRbound l x hx) (hPbound l x hx)) (hSbound l x hx)).trans_eq
      (by ring))

/-- Positive scale gives inverse-cubic decay of the self-similar drift. -/
theorem CandidateCoefficients.exists_inv_radius_cube_bound_velocityDrift {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    ∃ C ≥ 0, ∀ x : ℝ^3, x ≠ 0 →
      ‖velocityDrift B.cartesianVelocity x‖ ≤ C / ‖x‖ ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := B.exists_cube_compactification_bound_velocityDrift
  refine ⟨C * B.scale ^ 3, by positivity, fun x hx ↦ (hbound x hx).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.cos_arctan_pos _).le
      (cos_arctan_radius_le hscale (norm_pos_iff.mpr hx)) 3) hC).trans_eq (by ring)

end NavierStokes.SpectralProfile
