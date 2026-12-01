/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactProfile
public import PDE.Analysis.InnerProductSpace.CoordinateMaps

/-!
# The Gram forms of the map-norm bounds

The bounds `hmap`, `hsup`, `hgrad` of the correction concern `g ↦ ∑ⱼ ⟪qⱼ, g⟫ φⱼ` with the capture
vectors `qⱼ` and the `H¹` velocities `φⱼ` of the finite-rank fields. They rest on two Gram forms.
The mass of a combination of the `H¹` velocities is the integral of the squared length of the
combination of the fields (`norm_massCLM_sum_smul_velocityH1_sq`), and the inner products of the
capture vectors are the ball integrals `Hᵢⱼ = ∫_B ⟪Qψ̄ᵢ, Qψ̄ⱼ⟫` over `λ̃ᵢ λ̃ⱼ`
(`inner_evenCaptureCoordinates`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace Finset
open NavierStokes.Nonuniqueness.Ball NavierStokes.SpectralProfile PDE.Analysis
open scoped RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 univ)

/-- The representative of a finite combination is the combination of the representatives,
almost everywhere. -/
theorem representative_sum_smul_ae {ι : Type*} (s : Finset ι) (c : ι → ℝ) (w : ι → H) :
    Stationary.representative (∑ i ∈ s, c i • w i) =ᵐ[volume]
      ∑ i ∈ s, c i • Stationary.representative (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Stationary.representative_zero_ae
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Stationary.representative_add_ae (c a • w a) (∑ i ∈ s, c i • w i),
      Stationary.representative_smul_ae (c a) (w a), ih] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    simp

/-- The squared mass norm of a combination of the `H¹` velocities is the integral of the squared
length of the combination of the fields. -/
theorem norm_massCLM_sum_smul_velocityH1_sq {N K n : ℕ} (F : Fin n → DecayingCoefficients N K)
    (hF : ∀ j, 0 < (F j).scale) (c : Fin n → ℝ) :
    ‖Stationary.massCLM (∑ j, c j • (F j).velocityH1 (hF j))‖ ^ 2 =
      ∫ x, ‖∑ j, c j • (F j).cartesianVelocity x‖ ^ 2 := by
  rw [← Stationary.integral_norm_representative_sq]
  refine integral_congr_ae ?_
  have hv : ∀ᵐ x ∂volume, ∀ j, Stationary.representative ((F j).velocityH1 (hF j)) x =
      (F j).cartesianVelocity x :=
    ae_all_iff.mpr fun j ↦ (F j).representative_velocityH1_ae (hF j)
  filter_upwards [representative_sum_smul_ae univ c fun j ↦ (F j).velocityH1 (hF j), hv]
    with x h1 h2
  simp only [h1, Finset.sum_apply, Pi.smul_apply, h2]

/-- The ball integrals `Hᵢⱼ = ∫_B ⟪Qψ̄ᵢ, Qψ̄ⱼ⟫` of the compensated even eigenfunctions. -/
def evenCaptureGramIntegral (i j : Fin 19) : ℝ :=
  ∫ x in Metric.ball (0 : ℝ^3) 32,
    ⟪publishedCompensation.cartesianOperator x (evenApproximateEigenfunction i x),
      publishedCompensation.cartesianOperator x (evenApproximateEigenfunction j x)⟫

/-- The inner products of the capture vectors are the ball integrals over `λ̃ᵢ λ̃ⱼ`. -/
theorem inner_evenCaptureCoordinates (i j : Fin 19) :
    ⟪evenCaptureCoordinates i, evenCaptureCoordinates j⟫ =
      evenCaptureGramIntegral i j / (evenCaptureEigenvalue i * evenCaptureEigenvalue j) := by
  unfold evenCaptureCoordinates
  rw [Lp.inner_restrictCoordinates, Lp.euclideanTupleIsometry_restrictCoordinates,
    setIntegral_univ]
  have hr := LpToLpRestrictCLM_coeFn ℝ univ (evenCaptureVector j)
  simp only [Measure.restrict_univ] at hr
  have hsupp : ∀ x ∉ Metric.ball (0 : ℝ^3) 32,
      ⟪evenCompensatedEigenfunction i x, evenCompensatedEigenfunction j x⟫ = 0 := by
    intro x hx
    have h32 : 32 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [evenCompensatedEigenfunction_eq_zero_of_le i h32, inner_zero_left]
  calc ∫ x, ⟪evenCaptureVector i x, LpToLpRestrictCLM (ℝ^3) (ℝ^3) ℝ volume 2 univ
        (evenCaptureVector j) x⟫
      = ∫ x, (evenCaptureEigenvalue i)⁻¹ * (evenCaptureEigenvalue j)⁻¹ *
          ⟪evenCompensatedEigenfunction i x, evenCompensatedEigenfunction j x⟫ := by
        refine integral_congr_ae ?_
        filter_upwards [hr, evenCaptureVector_ae i, evenCaptureVector_ae j] with x h1 h2 h3
        rw [h1, h2, h3, real_inner_smul_left, real_inner_smul_right]
        ring
    _ = _ := by
        rw [integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
        simp only [evenCaptureGramIntegral, evenCompensatedEigenfunction_apply]
        field_simp

/-- The squared norm of a combination of the capture vectors. -/
theorem norm_sum_smul_evenCaptureCoordinates_sq (a : Fin 19 → ℝ) :
    ‖∑ j, a j • evenCaptureCoordinates j‖ ^ 2 = ∑ i, ∑ j,
      evenCaptureGramIntegral i j / (evenCaptureEigenvalue i * evenCaptureEigenvalue j) *
        a i * a j := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, inner_evenCaptureCoordinates]
  ring

/-- **The mass map-norm bound from two Gram bounds.** If `Z Zᵀ` dominates the scaled ball Gram
matrix of the capture vectors (`hq`) and the combinations `ψₖ = ∑ⱼ Zⱼₖ φⱼ` of the fields have
mass at most `γ² |y|²` (`hφ`), then `‖∑ⱼ ⟪qⱼ, g⟫ φⱼ‖ ≤ γ ‖g‖` in the mass norm. -/
theorem norm_massCLM_sum_inner_smul_le {N K : ℕ} (F : Fin 19 → DecayingCoefficients N K)
    (hF : ∀ j, 0 < (F j).scale) (Z : Fin 19 → Fin 19 → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hq : ∀ a : Fin 19 → ℝ, ∑ i, ∑ j, evenCaptureGramIntegral i j /
      (evenCaptureEigenvalue i * evenCaptureEigenvalue j) * a i * a j ≤
        ∑ k, (∑ j, Z j k * a j) ^ 2)
    (hφ : ∀ y : Fin 19 → ℝ, ∫ x, ‖∑ j, (∑ k, Z j k * y k) • (F j).cartesianVelocity x‖ ^ 2 ≤
      γ ^ 2 * ∑ k, y k ^ 2) (g : M) :
    ‖Stationary.massCLM (∑ j, ⟪evenCaptureCoordinates j, g⟫ • (F j).velocityH1 (hF j))‖ ≤
      γ * ‖g‖ := by
  set φ : Fin 19 → M := fun j ↦ Stationary.massCLM ((F j).velocityH1 (hF j))
  have hlin : ∀ c : Fin 19 → ℝ, Stationary.massCLM (∑ j, c j • (F j).velocityH1 (hF j)) =
      ∑ j, c j • φ j := fun c ↦ by simp only [map_sum, map_smul, φ]
  rw [hlin]
  refine norm_sum_inner_smul_le evenCaptureCoordinates φ Z hγ (fun a ↦ ?_) (fun v ↦ ?_) g
  · rw [norm_sum_smul_evenCaptureCoordinates_sq]
    exact hq a
  · refine sum_inner_sq_le_of_norm_sum_smul_le (fun k ↦ ∑ j, Z j k • φ j) hγ (fun y ↦ ?_) v
    have hsum : ∑ k, y k • ∑ j, Z j k • φ j = ∑ j, (∑ k, Z j k * y k) • φ j := by
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by rw [mul_comm]
    rw [hsum, ← hlin, norm_massCLM_sum_smul_velocityH1_sq]
    exact hφ y

end NavierStokes.Nonuniqueness.FiniteRank
