/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Complex.Liouville

/-!
# Bounded Cauchy differentiation between closed disks

For radii `ρ < σ`, `derivativeCLM c hgap` is a bounded linear operator from `C(closedBall c σ, E)`
to `C(closedBall c ρ, E)`. At each point `z` of the smaller disk it integrates the input against the
Cauchy kernel over the circle of radius `σ - ρ` about `z`. The operator norm is at most `(σ - ρ)⁻¹`.
On inputs that extend to functions holomorphic on the open outer disk and continuous up to its
boundary, it agrees with the complex derivative (`derivativeCLM_apply_of_eq`). This gives complex
differentiation as a bounded map between sup-norm spaces of continuous functions on nested disks.
The analytic coefficient space of Appendix B.2 is built on these spaces.

## Main definitions

* `cauchyMap`: the Cauchy derivative on the disk spaces.
* `derivativeCLM`: the same map as a bounded linear operator.

## Main results

* `norm_cauchyMap_le`: the operator norm is at most `(σ - ρ)⁻¹`.
* `derivativeCLM_apply_of_eq`: on holomorphic inputs it is the complex derivative.
-/

public section

noncomputable section

open Set Metric Complex MeasureTheory
open scoped Topology Interval ContDiff

namespace NavierStokes.CauchyRestriction

/-- The closed disk of radius `r` about `c`, as a type. -/
abbrev Disk (c : ℂ) (r : ℝ) := ↥(closedBall c r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Translating a point of the radius-`ρ` disk by `(σ - ρ) e^{iθ}` lands in the radius-`σ` disk. -/
theorem translated_mem (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (z : Disk c ρ) (θ : ℝ) : z.val + circleMap 0 (σ - ρ) θ ∈ closedBall c σ := by
  refine closedBall_subset_closedBall' (x := z.val) (ε₁ := σ - ρ)
    (by linarith [mem_closedBall.mp z.property]) (mem_closedBall.mpr ?_)
  simp [dist_eq_norm, abs_of_pos (sub_pos.mpr hgap)]

/-- The translation `z ↦ z + (σ - ρ) e^{iθ}` from the smaller disk into the larger one. -/
def sample (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ) (θ : ℝ) :
    C(Disk c ρ, Disk c σ) where
  toFun z := ⟨z.val + circleMap 0 (σ - ρ) θ, translated_mem c hgap z θ⟩
  continuous_toFun := (continuous_subtypeVal.add continuous_const).subtype_mk _

/-- The Cauchy weight `i / (δ e^{iθ})` for the first derivative on a circle of radius `δ`. -/
def weight (δ θ : ℝ) : ℂ := I / circleMap 0 δ θ

/-- The Cauchy weight is continuous in the angle. -/
private theorem continuous_weight {δ : ℝ} (hδ : 0 < δ) : Continuous (weight δ) :=
  continuous_const.div (continuous_circleMap 0 δ) (fun _ ↦ circleMap_ne_center hδ.ne')

/-- The Cauchy weight has modulus `δ⁻¹`. -/
private theorem norm_weight {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : ‖weight δ θ‖ = δ⁻¹ := by
  simp [weight, norm_circleMap_zero, abs_of_pos hδ, one_div]

/-- The integrand of the Cauchy derivative at angle `θ`, as a function on the smaller disk. -/
def integrand (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (f : C(Disk c σ, E)) (θ : ℝ) : C(Disk c ρ, E) :=
  weight (σ - ρ) θ • f.comp (sample c hgap θ)

/-- The Cauchy integrand is continuous in the angle, in the sup norm. -/
private theorem continuous_integrand (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (f : C(Disk c σ, E)) : Continuous (integrand c hgap f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × Disk c ρ ↦
    weight (σ - ρ) p.1 • f ⟨p.2.val + circleMap 0 (σ - ρ) p.1,
      translated_mem c hgap p.2 p.1⟩)
  apply ((continuous_weight (sub_pos.mpr hgap)).comp continuous_fst).smul
  exact f.continuous.comp ((continuous_snd.subtypeVal.add
    ((continuous_circleMap 0 (σ - ρ)).comp continuous_fst)).subtype_mk _)

/-- The Cauchy integrand has sup norm at most `(σ - ρ)⁻¹ ‖f‖`. -/
private theorem norm_integrand_le (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (f : C(Disk c σ, E)) (θ : ℝ) :
    ‖integrand c hgap f θ‖ ≤ (σ - ρ)⁻¹ * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro z
  change ‖weight (σ - ρ) θ • f (sample c hgap θ z)‖ ≤ _
  rw [norm_smul, norm_weight (sub_pos.mpr hgap)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by positivity)

/-- The Cauchy derivative map `f ↦ (2πi)⁻¹ ∫₀^{2π} integrand f θ dθ`. -/
@[expose] def cauchyMap (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (f : C(Disk c σ, E)) : C(Disk c ρ, E) :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∫ θ : ℝ in (0)..(2 * Real.pi), integrand c hgap f θ

/-- The Cauchy derivative map is additive. -/
theorem cauchyMap_add (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (f g : C(Disk c σ, E)) :
    cauchyMap c hgap (f + g) = cauchyMap c hgap f + cauchyMap c hgap g := by
  have heq : integrand c hgap (f + g) = fun θ ↦ integrand c hgap f θ + integrand c hgap g θ := by
    funext θ
    ext z
    exact smul_add _ _ _
  rw [cauchyMap, heq, intervalIntegral.integral_add
    ((continuous_integrand c hgap f).intervalIntegrable _ _)
    ((continuous_integrand c hgap g).intervalIntegrable _ _), smul_add]
  rfl

/-- The Cauchy derivative map is complex homogeneous. -/
theorem cauchyMap_smul (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (a : ℂ) (f : C(Disk c σ, E)) : cauchyMap c hgap (a • f) = a • cauchyMap c hgap f := by
  have heq : integrand c hgap (a • f) = fun θ ↦ a • integrand c hgap f θ := by
    funext θ
    ext z
    exact smul_comm _ _ _
  rw [cauchyMap, heq, intervalIntegral.integral_smul, smul_comm]
  rfl

/-- The Cauchy derivative map has norm at most `(σ - ρ)⁻¹ ‖f‖`. -/
theorem norm_cauchyMap_le (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (f : C(Disk c σ, E)) : ‖cauchyMap c hgap f‖ ≤ (σ - ρ)⁻¹ * ‖f‖ := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * Real.pi)
    (fun θ _ ↦ norm_integrand_le c hgap f θ)
  have hnorm : ‖(2 * Real.pi * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [cauchyMap, norm_smul, hnorm]
  calc
    (2 * Real.pi)⁻¹ * ‖∫ θ : ℝ in (0)..(2 * Real.pi), integrand c hgap f θ‖ ≤
      (2 * Real.pi)⁻¹ * (((σ - ρ)⁻¹ * ‖f‖) * |2 * Real.pi - 0|) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
    _ = (σ - ρ)⁻¹ * ‖f‖ := by
      rw [sub_zero, abs_of_pos Real.two_pi_pos]
      field_simp

/-- The Cauchy derivative as a bounded linear operator between the disk spaces. -/
@[expose] def derivativeCLM (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ) :
    C(Disk c σ, E) →L[ℂ] C(Disk c ρ, E) :=
  ({ toFun := cauchyMap c hgap
     map_add' := cauchyMap_add c hgap
     map_smul' := cauchyMap_smul c hgap } :
       C(Disk c σ, E) →ₗ[ℂ] C(Disk c ρ, E)).mkContinuous
    (σ - ρ)⁻¹ (norm_cauchyMap_le c hgap)

variable [CompleteSpace E]

/-- Pointwise, the Cauchy derivative is the integral of the pointwise integrand. -/
private theorem derivativeCLM_apply_integral (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (f : C(Disk c σ, E)) (z : Disk c ρ) :
    derivativeCLM c hgap f z = (2 * Real.pi * I : ℂ)⁻¹ •
      ∫ θ : ℝ in (0)..(2 * Real.pi),
        weight (σ - ρ) θ • f (sample c hgap θ z) := by
  change cauchyMap c hgap f z = _
  rw [cauchyMap, smul_apply]
  exact congrArg _ ((ContinuousMap.evalCLM ℂ z).intervalIntegral_comp_comm
    ((continuous_integrand c hgap f).intervalIntegrable _ _)).symm

omit [CompleteSpace E] in
/-- On a circle of radius `δ` about `z`, the Cauchy derivative kernel `(w - z)⁻² w'(θ)` equals the
weight `i / (δ e^{iθ})`. -/
private theorem circle_kernel_identity {δ : ℝ} (hδ : 0 < δ) (z : ℂ) (θ : ℝ) (v : E) :
    weight δ θ • v = deriv (circleMap z δ) θ •
      ((circleMap z δ θ - z) ^ (-2 : ℤ) • v) := by
  rw [deriv_circleMap, smul_smul]
  have hsub : circleMap z δ θ - z = circleMap 0 δ θ := by simp [circleMap]
  rw [hsub]
  congr 1
  rw [weight, zpow_neg, zpow_two]
  field_simp [circleMap_ne_center (c := 0) hδ.ne' (θ := θ)]

/-- Use any holomorphic extension agreeing with the continuous outer-disk input. -/
theorem derivativeCLM_apply_of_eq (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (f : C(Disk c σ, E)) (F : ℂ → E)
    (hF : DiffContOnCl ℂ F (ball c σ))
    (hvalues : ∀ w : Disk c σ, f w = F w) (z : Disk c ρ) :
    derivativeCLM c hgap f z = deriv F z := by
  have hci := DiffContOnCl.deriv_eq_smul_circleIntegral
    (sub_pos.mpr hgap) (hF.mono (ball_subset_ball' (by linarith [mem_closedBall.mp z.property])))
  have hfactor : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  have hder : deriv F z = (2 * (Real.pi : ℂ) * I)⁻¹ •
      ∮ w in C(z, σ - ρ), (1 / (w - z) ^ 2) • F w := by
    rw [hci, inv_smul_smul₀ hfactor]
  rw [derivativeCLM_apply_integral, hder]
  congr 1
  rw [circleIntegral]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [hvalues]
  change weight (σ - ρ) θ • F ((z : ℂ) + circleMap 0 (σ - ρ) θ) = _
  have hpoint : (z : ℂ) + circleMap 0 (σ - ρ) θ = circleMap z (σ - ρ) θ := by
    simp [circleMap]
  rw [hpoint]
  simpa only [zpow_neg, zpow_two, pow_two, one_div] using
    circle_kernel_identity (sub_pos.mpr hgap) z θ (F (circleMap z (σ - ρ) θ))

end NavierStokes.CauchyRestriction
