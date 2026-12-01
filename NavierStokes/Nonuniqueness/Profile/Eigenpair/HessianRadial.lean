/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.LocalLipschitz
public import PDE.Analysis.Calculus.Radial.ArctanBounds
public import PDE.Analysis.Calculus.Radial.AngularHessianIntegrability
public import NavierStokes.Nonuniqueness.Profile.Smoothness

/-!
# Centered odd radial factors and their Cartesian Hessians

Centering the finite cosine or sine radial branch at zero removes the angular
singularity of its value without changing either radial derivative, and arctangent
compactification supplies the derivative tails, so the centered radial-angular modes
have square-integrable Cartesian Hessians.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open PDE.Analysis.Radial MeasureTheory

/-- Centering a radial factor preserves its quadratic and cubic derivative tails. -/
theorem exists_far_bounds_centered_physicalRadialMode {M : ℕ} {scale : ℝ}
    (hscale : 0 < scale) (l : ℕ) (c : Fin M → ℝ) :
    ∃ A ≥ 0, ∃ D ≥ 0, ∃ K ≥ 0, ∀ r : ℝ, 1 ≤ r →
      |physicalRadialMode scale l c r - physicalRadialMode scale l c 0| ≤ A ∧
      |deriv (fun t ↦ physicalRadialMode scale l c t -
        physicalRadialMode scale l c 0) r| ≤ D / r ^ 2 ∧
      |deriv (deriv (fun t ↦ physicalRadialMode scale l c t -
        physicalRadialMode scale l c 0)) r| ≤ K / r ^ 3 := by
  obtain ⟨A, hA, D, hD, K, hK, hbound⟩ :=
    exists_bounds_comp_arctan_div hscale
      ((contDiff_compactifiedRadialMode l c).of_le (by simp))
  refine ⟨A + |physicalRadialMode scale l c 0|, by positivity, D, hD, K, hK,
    fun r hr ↦ ?_⟩
  obtain ⟨hvalue, hfirst, hsecond⟩ := hbound r hr
  change |physicalRadialMode scale l c r| ≤ A at hvalue
  change |deriv (physicalRadialMode scale l c) r| ≤ D / r ^ 2 at hfirst
  change |deriv (deriv (physicalRadialMode scale l c)) r| ≤ K / r ^ 3 at hsecond
  refine ⟨(abs_sub _ _).trans (add_le_add hvalue le_rfl), ?_, ?_⟩
  · simpa only [deriv_sub_const] using hfirst
  · simpa only [deriv_sub_const_fun] using hsecond

/-- A centered odd radial factor times a smooth normalized angular kernel
has a square-integrable Cartesian Hessian. -/
theorem memLp_two_hessian_centered_physicalAngular {M : ℕ} {scale : ℝ}
    (hscale : 0 < scale) (l : ℕ) (c : Fin M → ℝ) {H : ℝ^3 → ℝ^3}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    MemLp (fderiv ℝ (fderiv ℝ (fun y ↦
      (physicalRadialMode scale l c ‖y‖ - physicalRadialMode scale l c 0) •
        H (NormedSpace.normalize y)))) 2 volume :=
  memLp_two_hessian_radial_smul_normalize
    (((contDiff_physicalRadialMode_infty scale l c).of_le (by simp)).sub contDiff_const)
    (sub_self _) hH (exists_far_bounds_centered_physicalRadialMode hscale l c)

/-- On the even sine branch the radial factor vanishes at zero, so the uncentered mode has a
square-integrable Cartesian Hessian. -/
theorem memLp_two_hessian_physicalAngular_of_ne_zero {M : ℕ} {scale : ℝ} (hscale : 0 < scale)
    {l : ℕ} (hl : l ≠ 0) (c : Fin M → ℝ) {H : ℝ^3 → ℝ^3} (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    MemLp (fderiv ℝ (fderiv ℝ (fun y ↦
      physicalRadialMode scale l c ‖y‖ • H (NormedSpace.normalize y)))) 2 volume := by
  simpa only [physicalRadialMode_zero_of_ne_zero scale hl, sub_zero] using
    memLp_two_hessian_centered_physicalAngular hscale l c hH

/-- A centered physical radial-angular mode is smooth at every nonzero point. -/
theorem contDiffAt_centered_physicalAngular {M : ℕ} (scale : ℝ)
    (l : ℕ) (c : Fin M → ℝ) {H : ℝ^3 → ℝ^3}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦
      (physicalRadialMode scale l c ‖y‖ - physicalRadialMode scale l c 0) •
        H (NormedSpace.normalize y)) x :=
  contDiffAt_radial_smul_normalize
    ((contDiff_physicalRadialMode_infty scale l c).sub contDiff_const) hH hx

end NavierStokes.SpectralProfile.Eigenpair
