/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.CartesianReconstruction
import Mathlib.Analysis.Normed.Group.Bounded
import PDE.Analysis.Calculus.Radial.AngularLipschitz
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-!
# The reconstructed velocity at the origin

The first odd spherical mode converges to its nonzero constant axial value.
The other radial branches vanish at zero. Bounded angular polynomials give
continuity of the Cartesian reconstruction through zero, without asserting
differentiability there.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open PDE.FDeriv.Spherical Polynomial Filter
open PDE.CoordinateSystems.Spherical (abs_polarCosine_le_one exists_norm_eval_polarCosine_le
  meridionalField_split azimuthalField_split norm_rotated_normalized_le_one)
open scoped Topology

/-- The exact polynomial meridional mode is continuous at the origin. -/
private theorem continuousAt_cartesianMeridionalMode_zero_of_ne_first {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) (hl : l.val ≠ 0) :
    ContinuousAt (B.cartesianMeridionalMode l) 0 := by
  let F := physicalRadialMode B.scale l (fun m ↦ B.radial m l)
  let G := physicalPolarMode B.scale (fun m ↦ B.radial m l) l
  let P := angularPolynomial L l
  obtain ⟨C, hC, hCbound⟩ := exists_norm_eval_polarCosine_le P
  obtain ⟨D, hD, hDbound⟩ := exists_norm_eval_polarCosine_le P.derivative
  have hF : Tendsto (fun x : ℝ^3 ↦ F ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa [F, physicalRadialMode_zero, hl, Function.comp_def] using
      (hasDerivAt_physicalRadialMode B.scale l (fun m ↦ B.radial m l) 0).continuousAt.tendsto.comp
        (by simpa using (continuous_norm.tendsto (0 : ℝ^3)))
  have hG : Tendsto (fun x : ℝ^3 ↦ G ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa [G, physicalPolarMode, physicalRadialMode_zero, hl, Function.comp_def] using
      (hasDerivAt_physicalRadialMode B.scale l
        (polarCoefficients (fun m ↦ B.radial m l) l) 0).continuousAt.tendsto.comp
          (by simpa using (continuous_norm.tendsto (0 : ℝ^3)))
  have hK₁ : IsBoundedUnder (· ≤ ·) (𝓝 (0 : ℝ^3))
      (fun x ↦ ‖P.eval (polarCosine x) • (‖x‖⁻¹ • x)‖) := by
    apply isBoundedUnder_of
    refine ⟨C, fun x ↦ ?_⟩
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (PDE.Analysis.Radial.norm_normalize_le_one x)).trans
      (hCbound x)
  have hK₂ : IsBoundedUnder (· ≤ ·) (𝓝 (0 : ℝ^3))
      (fun x ↦ ‖(P.derivative.eval (polarCosine x) * polarCosine x) • (‖x‖⁻¹ • x) -
        P.derivative.eval (polarCosine x) • EuclideanSpace.single (2 : Fin 3) 1‖) := by
    apply isBoundedUnder_of
    refine ⟨2 * D, fun x ↦ ?_⟩
    calc
      _ ≤ ‖(P.derivative.eval (polarCosine x) * polarCosine x) • (‖x‖⁻¹ • x)‖ +
          ‖P.derivative.eval (polarCosine x) • EuclideanSpace.single (2 : Fin 3) 1‖ :=
        norm_sub_le _ _
      _ ≤ D + D := by
        apply add_le_add
        · rw [norm_smul, norm_mul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_right (by positivity)
            (PDE.Analysis.Radial.norm_normalize_le_one x)).trans
            ((mul_le_of_le_one_right (norm_nonneg _) (abs_polarCosine_le_one x)).trans
              (hDbound x))
        · rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
          exact hDbound x
      _ = _ := by ring
  have hlim := (hF.zero_smul_isBoundedUnder_le hK₁).add
    (hG.zero_smul_isBoundedUnder_le hK₂)
  change Tendsto (meridionalField F G (fun c ↦ P.eval c) (fun c ↦ P.derivative.eval c))
    (𝓝 0) (𝓝 (meridionalField F G (fun c ↦ P.eval c) (fun c ↦ P.derivative.eval c) 0))
  have hzero : meridionalField F G (fun c ↦ P.eval c) (fun c ↦ P.derivative.eval c) 0 = 0 := by
    simp [meridionalField, F, G, physicalPolarMode, physicalRadialMode_zero, hl]
  rw [hzero]
  simpa only [zero_add] using hlim.congr'
    (Filter.Eventually.of_forall fun x ↦
      (meridionalField_split F G (fun c ↦ P.eval c) (fun c ↦ P.derivative.eval c) x).symm)

/-- The exact polynomial swirl mode is continuous at the origin. -/
theorem CandidateCoefficients.continuousAt_cartesianAzimuthalMode_zero {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) :
    ContinuousAt (B.cartesianAzimuthalMode l) 0 := by
  let H := physicalRadialMode B.scale 1 (fun m ↦ B.swirl m l)
  let P := Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)
  obtain ⟨C, hC, hCbound⟩ := exists_norm_eval_polarCosine_le P
  have hH : Tendsto (fun x : ℝ^3 ↦ H ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa [H, physicalRadialMode_zero, Function.comp_def] using
      (hasDerivAt_physicalRadialMode B.scale 1 (fun m ↦ B.swirl m l) 0).continuousAt.tendsto.comp
        (by simpa using (continuous_norm.tendsto (0 : ℝ^3)))
  have hK : IsBoundedUnder (· ≤ ·) (𝓝 (0 : ℝ^3))
      (fun x ↦ ‖P.eval (polarCosine x) •
        (WithLp.toLp 2 ![-((‖x‖⁻¹ • x) 1), (‖x‖⁻¹ • x) 0, 0] : ℝ^3)‖) := by
    apply isBoundedUnder_of
    refine ⟨C, fun x ↦ ?_⟩
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (norm_rotated_normalized_le_one x)).trans (hCbound x)
  have hlim := hH.zero_smul_isBoundedUnder_le hK
  change Tendsto (azimuthalField H (fun c ↦ P.eval c)) (𝓝 0)
    (𝓝 (azimuthalField H (fun c ↦ P.eval c) 0))
  have hzero : azimuthalField H (fun c ↦ P.eval c) 0 = 0 := by
    simp [azimuthalField]
  rw [hzero]
  exact hlim.congr' (Filter.Eventually.of_forall fun x ↦
    (azimuthalField_split H (fun c ↦ P.eval c) x).symm)

/-- The first odd harmonic converges to its constant axial value at zero. -/
private theorem continuousAt_cartesianMeridionalMode_zero_first {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) (hl : l.val = 0) :
    ContinuousAt (B.cartesianMeridionalMode l) 0 := by
  let F := physicalRadialMode B.scale l (fun m ↦ B.radial m l)
  let G := physicalPolarMode B.scale (fun m ↦ B.radial m l) l
  have hF : Tendsto (fun x : ℝ^3 ↦ F ‖x‖) (𝓝 0) (𝓝 (F 0)) := by
    exact (hasDerivAt_physicalRadialMode B.scale l (fun m ↦ B.radial m l) 0).continuousAt
      |>.tendsto.comp (by simpa using (continuous_norm.tendsto (0 : ℝ^3)))
  have hG : Tendsto (fun x : ℝ^3 ↦ G ‖x‖) (𝓝 0) (𝓝 (G 0)) := by
    exact (hasDerivAt_physicalRadialMode B.scale l
      (polarCoefficients (fun m ↦ B.radial m l) l) 0).continuousAt
      |>.tendsto.comp (by simpa using (continuous_norm.tendsto (0 : ℝ^3)))
  have hFGzero : F 0 + G 0 = 0 := by
    simp [F, G, physicalRadialMode_zero, physicalPolarMode_zero_first _ _ l hl, hl]
  have hFG : Tendsto (fun x : ℝ^3 ↦ F ‖x‖ + G ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa only [hFGzero] using hF.add hG
  have hK : IsBoundedUnder (· ≤ ·) (𝓝 (0 : ℝ^3))
      (fun x ↦ ‖polarCosine x • (‖x‖⁻¹ • x)‖) := by
    apply isBoundedUnder_of
    refine ⟨1, fun x ↦ ?_⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (PDE.Analysis.Radial.norm_normalize_le_one x)).trans
      (abs_polarCosine_le_one x)
  have hlim := (hFG.zero_smul_isBoundedUnder_le hK).sub
    (hG.smul (tendsto_const_nhds (x := EuclideanSpace.single (2 : Fin 3) 1)))
  have hsplit (x : ℝ^3) : meridionalField F G (fun c ↦ c) (fun _ ↦ 1) x =
      (F ‖x‖ + G ‖x‖) • (polarCosine x • (‖x‖⁻¹ • x)) -
        G ‖x‖ • EuclideanSpace.single (2 : Fin 3) 1 := by
    ext i
    simp only [meridionalField, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  simp only [CandidateCoefficients.cartesianMeridionalMode, angularPolynomial_first l hl,
    Polynomial.derivative_X, Polynomial.eval_X, Polynomial.eval_one]
  change Tendsto (meridionalField F G (fun c ↦ c) (fun _ ↦ 1)) (𝓝 0)
    (𝓝 (meridionalField F G (fun c ↦ c) (fun _ ↦ 1) 0))
  have hzero : meridionalField F G (fun c ↦ c) (fun _ ↦ 1) 0 =
      -(G 0) • EuclideanSpace.single (2 : Fin 3) 1 := by
    simp [meridionalField]
  rw [hzero]
  simpa only [zero_sub, neg_smul] using hlim.congr'
    (Filter.Eventually.of_forall fun x ↦ (hsplit x).symm)

/-- Every odd meridional mode is continuous through zero with its correct axial value. -/
theorem CandidateCoefficients.continuousAt_cartesianMeridionalMode_zero {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) :
    ContinuousAt (B.cartesianMeridionalMode l) 0 := by
  by_cases hl : l.val = 0
  · exact continuousAt_cartesianMeridionalMode_zero_first B l hl
  · exact continuousAt_cartesianMeridionalMode_zero_of_ne_first B l hl

/-- The Cartesian reconstruction extends continuously through the origin. -/
theorem CandidateCoefficients.continuous_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) : Continuous B.cartesianVelocity := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply tendsto_finsetSum
    intro l _
    exact (B.continuousAt_cartesianMeridionalMode_zero l).add
      (B.continuousAt_cartesianAzimuthalMode_zero l)
  · apply tendsto_finsetSum
    intro l _
    exact ((B.differentiableAt_cartesianMeridionalMode l hx).add
      (B.differentiableAt_cartesianAzimuthalMode l hx)).continuousAt

/-- The full finite reconstruction is differentiable at every nonzero point. -/
theorem CandidateCoefficients.differentiableAt_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) {x : ℝ^3} (hx : x ≠ 0) :
    DifferentiableAt ℝ B.cartesianVelocity x := by
  apply DifferentiableAt.fun_sum
  intro l _
  exact (B.differentiableAt_cartesianMeridionalMode l hx).add
    (B.differentiableAt_cartesianAzimuthalMode l hx)

end NavierStokes.SpectralProfile.Eigenpair
