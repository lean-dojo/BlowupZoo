/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.OriginContinuity
public import NavierStokes.Nonuniqueness.Profile.LocalLipschitz
public import PDE.Analysis.Calculus.Radial.AngularLipschitz

/-!
# Local Lipschitz regularity of the exact finite reconstruction

The first odd harmonic is split using the vanishing factor `F+G` and the
radial difference `G-G(0)`, with its constant axial value retained. Other radial
branches vanish at zero. The radial normalization estimate gives local Lipschitz
regularity through the origin without requiring differentiability there.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open Polynomial Metric NormedSpace PDE.FDeriv.Spherical
open scoped NNReal Topology BigOperators

/-- Both branches of the compactified radial expansion are smooth. -/
theorem contDiff_compactifiedRadialMode {M : ℕ} (l : ℕ) (c : Fin M → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun β ↦ Real.cos β * radialEvaluation M l β c) := by
  apply contDiff_id.cos.mul
  change ContDiff ℝ (⊤ : ℕ∞) (fun β ↦ ∑ m : Fin M, c m * radialMode l m β)
  apply ContDiff.sum
  intro m _
  by_cases hl : l = 0
  · simp only [radialMode, hl, ite_true, oddCosineMode]
    exact contDiff_const.mul (contDiff_const.mul contDiff_id).cos
  · simp only [radialMode, hl, ite_false, evenSineMode]
    exact contDiff_const.mul (contDiff_const.mul contDiff_id).sin

/-- Both branches of the odd candidate's physical radial expansion are smooth. -/
theorem contDiff_physicalRadialMode_infty {M : ℕ} (scale : ℝ) (l : ℕ) (c : Fin M → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalRadialMode scale l c) := by
  have hβ : ContDiff ℝ (⊤ : ℕ∞) (fun r ↦ Real.arctan (r / scale)) :=
    (contDiff_id.div_const scale).arctan
  change ContDiff ℝ (⊤ : ℕ∞) (fun r ↦ Real.cos (Real.arctan (r / scale)) *
    radialEvaluation M l (Real.arctan (r / scale)) c)
  simpa only [Function.comp_def] using (contDiff_compactifiedRadialMode l c).comp hβ

/-- The physical finite radial evaluator is continuously differentiable. -/
theorem contDiff_physicalRadialMode {M : ℕ} (scale : ℝ) (l : ℕ) (c : Fin M → ℝ) :
    ContDiff ℝ 1 (physicalRadialMode scale l c) :=
  (contDiff_physicalRadialMode_infty scale l c).of_le (by simp)

/-- The meridional mode splits into physical radial factors and normalized angular kernels. -/
theorem cartesianMeridionalMode_split {M L : ℕ} (B : CandidateCoefficients M L)
    (l : Fin L) (x : ℝ^3) :
    B.cartesianMeridionalMode l x =
      physicalRadialMode B.scale l (fun m ↦ B.radial m l) ‖x‖ •
        radialAngularKernel (angularPolynomial L l) (NormedSpace.normalize x) +
      physicalPolarMode B.scale (fun m ↦ B.radial m l) l ‖x‖ •
        polarAngularKernel (angularPolynomial L l) (NormedSpace.normalize x) := by
  exact NavierStokes.SpectralProfile.meridionalField_split _ _ _ x

/-- The swirl mode is its physical radial factor times a normalized angular kernel. -/
theorem cartesianAzimuthalMode_split {M L : ℕ} (B : CandidateCoefficients M L)
    (l : Fin L) (x : ℝ^3) :
    B.cartesianAzimuthalMode l x =
      physicalRadialMode B.scale 1 (fun m ↦ B.swirl m l) ‖x‖ •
        swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)) (NormedSpace.normalize x) := by
  exact NavierStokes.SpectralProfile.azimuthalField_split _ _ x

/-- Each exact meridional mode is Lipschitz on every finite radius ball. -/
theorem CandidateCoefficients.exists_lipschitzOnWith_cartesianMeridionalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K, LipschitzOnWith K (B.cartesianMeridionalMode l) (closedBall 0 R) := by
  by_cases hl : l.val = 0
  · let F := physicalRadialMode B.scale l (fun m ↦ B.radial m l)
    let G := physicalPolarMode B.scale (fun m ↦ B.radial m l) l
    let e : ℝ^3 := EuclideanSpace.single (2 : Fin 3) 1
    have hF := contDiff_physicalRadialMode B.scale l (fun m ↦ B.radial m l)
    have hG := contDiff_physicalRadialMode B.scale l
      (polarCoefficients (fun m ↦ B.radial m l) l)
    have hzero : F 0 + G 0 = 0 := by
      simp [F, G, physicalRadialMode_zero, physicalPolarMode_zero_first _ _ l hl, hl]
    obtain ⟨A, hA⟩ := exists_lipschitzOnWith_radialAngular hR (hF.add hG) hzero
      (contDiff_radialAngularKernel X)
    obtain ⟨K, hK⟩ := exists_lipschitzOnWith_radialAngular hR
      (hG.sub contDiff_const) (by simp : G 0 - G 0 = 0)
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ^3 ↦ e))
    have hconst := (LipschitzWith.const (-G 0 • e : ℝ^3)).lipschitzOnWith
      (s := closedBall (0 : ℝ^3) R)
    refine ⟨(A + K) + 0, ?_⟩
    convert (hA.sub hK).add hconst using 1
    funext x
    rw [CandidateCoefficients.cartesianMeridionalMode, angularPolynomial_first l hl]
    ext i
    simp only [meridionalField, radialAngularKernel, eval_X, derivative_X, eval_one,
      NormedSpace.normalize, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, G, e, physicalPolarMode, polarCosine, div_eq_mul_inv]
    ring
  · obtain ⟨A, hA⟩ := exists_lipschitzOnWith_radialAngular hR
      (contDiff_physicalRadialMode B.scale l (fun m ↦ B.radial m l))
      (by simp [physicalRadialMode_zero, hl])
      (contDiff_radialAngularKernel (angularPolynomial L l))
    obtain ⟨K, hK⟩ := exists_lipschitzOnWith_radialAngular hR
      (contDiff_physicalRadialMode B.scale l (polarCoefficients (fun m ↦ B.radial m l) l))
      (by simp [physicalRadialMode_zero, hl])
      (contDiff_polarAngularKernel (angularPolynomial L l))
    refine ⟨A + K, ?_⟩
    convert hA.add hK using 1
    funext x
    exact cartesianMeridionalMode_split B l x

/-- Each exact swirl mode is Lipschitz on every finite radius ball. -/
theorem CandidateCoefficients.exists_lipschitzOnWith_cartesianAzimuthalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K, LipschitzOnWith K (B.cartesianAzimuthalMode l) (closedBall 0 R) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_radialAngular hR
    (contDiff_physicalRadialMode B.scale 1 (fun m ↦ B.swirl m l))
    (by simp [physicalRadialMode_zero])
    (contDiff_swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)))
  refine ⟨K, ?_⟩
  convert hK using 1
  funext x
  exact cartesianAzimuthalMode_split B l x

/-- The full finite Cartesian reconstruction is Lipschitz on every finite radius ball. -/
theorem CandidateCoefficients.exists_lipschitzOnWith_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K, LipschitzOnWith K B.cartesianVelocity (closedBall 0 R) :=
  exists_lipschitzOnWith_sum_add (fun l ↦ B.exists_lipschitzOnWith_cartesianMeridionalMode l hR)
    (fun l ↦ B.exists_lipschitzOnWith_cartesianAzimuthalMode l hR)

/-- The exact Cartesian candidate is locally Lipschitz, including at the origin. -/
theorem CandidateCoefficients.locallyLipschitz_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) : LocallyLipschitz B.cartesianVelocity :=
  locallyLipschitz_of_lipschitzOnWith_closedBall fun _ hR ↦
    B.exists_lipschitzOnWith_cartesianVelocity hR

/-- On each finite radius ball the classical derivative is bounded, including
its totalized value at the origin; no differentiability there is asserted. -/
theorem CandidateCoefficients.exists_bound_fderiv_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ x : ℝ^3, ‖x‖ ≤ R → ‖fderiv ℝ B.cartesianVelocity x‖ ≤ K :=
  exists_bound_fderiv_of_lipschitzOnWith_closedBall
    (fun _ hR ↦ B.exists_lipschitzOnWith_cartesianVelocity hR) R

end NavierStokes.SpectralProfile.Eigenpair
