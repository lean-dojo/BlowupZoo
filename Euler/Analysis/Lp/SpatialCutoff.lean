/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Transport.Flow.Noncompact

/-!
# Expanding spatial cutoffs

The cutoffs `χₙ(x) = χ(sₙ x)` on `R³` are smooth, compactly supported, take values in `[0, 1]` and
converge to one pointwise, while their derivatives are `O(sₙ)` and converge to zero. Multiplying a
field by `χₙ` gives compactly supported approximations whose derivatives converge pointwise to those
of the field.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace EulerLpTranslation

open MeasureTheory Euler.NoncompactTransport Filter
open scoped ContDiff Topology

/-- The cutoff `χ(sₙ x)` built from the spatial bump. -/
def cutoff (n : ℕ) (x : ℝ^3) : ℝ := spatialBump (cutoffScale n • x)

/-- The cutoffs are smooth. -/
theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
  spatialBump.contDiff.comp (contDiff_id.const_smul (cutoffScale n))

/-- The cutoffs have compact support. -/
theorem cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n) :=
  spatialBump.hasCompactSupport.comp_smul (cutoffScale_pos n).ne'

/-- The cutoffs take values in `[0, 1]`. -/
theorem cutoff_bounds (n : ℕ) (x : ℝ^3) : 0 ≤ cutoff n x ∧ cutoff n x ≤ 1 :=
  ⟨spatialBump.nonneg, spatialBump.le_one⟩

/-- `|χₙ - 1| ≤ 1`. -/
theorem cutoff_sub_one_norm (n : ℕ) (x : ℝ^3) : ‖cutoff n x - 1‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [cutoff_bounds n x]

/-- The cutoffs converge to one pointwise. -/
private theorem cutoff_tendsto (x : ℝ^3) : Tendsto (fun n ↦ cutoff n x) atTop (𝓝 1) := by
  have h := spatialBump.continuous.continuousAt.tendsto.comp (cutoffScale_tendsto.smul_const x)
  have hb : spatialBump (0 : ℝ^3) = 1 := spatialBump.one_of_mem_closedBall (by simp [spatialBump])
  simpa only [cutoff, zero_smul, hb, Function.comp_def] using h

/-- The derivatives of the cutoffs are bounded by a constant times the scale. -/
theorem cutoff_derivative_bound : ∃ M : ℝ, 0 ≤ M ∧
    ∀ n x, ‖fderiv ℝ (cutoff n) x‖ ≤ M * cutoffScale n := by
  have hs : ContDiff ℝ ∞ (spatialBump : ℝ^3 → ℝ) := spatialBump.contDiff
  obtain ⟨M, hM⟩ := (spatialBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hs.fderiv_right (m := ∞) (by simp)).continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M, hM0, ?_⟩
  intro n x
  have hder := ((hs.differentiable (by simp)) (cutoffScale n • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul (cutoffScale n))
  change HasFDerivAt (cutoff n)
    ((fderiv ℝ (spatialBump : ℝ^3 → ℝ) (cutoffScale n • x)).comp
      (cutoffScale n • ContinuousLinearMap.id ℝ ℝ^3)) x at hder
  rw [hder.fderiv]
  calc
    _ ≤ ‖fderiv ℝ (spatialBump : ℝ^3 → ℝ) (cutoffScale n • x)‖ *
        ‖cutoffScale n • ContinuousLinearMap.id ℝ ℝ^3‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ (spatialBump : ℝ^3 → ℝ) (cutoffScale n • x)‖ * cutoffScale n := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (cutoffScale_pos n), ContinuousLinearMap.norm_id,
          mul_one]
    _ ≤ M * cutoffScale n := mul_le_mul_of_nonneg_right (hM _) (cutoffScale_pos n).le

/-- The derivatives of the cutoffs converge to zero pointwise. -/
private theorem cutoff_derivative_tendsto (x : ℝ^3) :
    Tendsto (fun n ↦ fderiv ℝ (cutoff n) x) atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := cutoff_derivative_bound
  apply squeeze_zero_norm (fun n ↦ hM n x)
  simpa only [mul_zero] using cutoffScale_tendsto.const_mul M

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cutoff field `χₙ f`. -/
@[expose] def cutoffField (f : ℝ^3 → V) (n : ℕ) (x : ℝ^3) : V := cutoff n x • f x

/-- Cutoff fields of smooth fields are smooth. -/
theorem cutoffField_smooth (f : ℝ^3 → V) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (cutoffField f n) := (cutoff_smooth n).smul hf

/-- Cutoff fields have compact support. -/
theorem cutoffField_compact (f : ℝ^3 → V) (n : ℕ) : HasCompactSupport (cutoffField f n) :=
  (cutoff_compact n).smul_right

/-- Product rule for the derivative of a cutoff field. -/
theorem cutoffField_fderiv (f : ℝ^3 → V) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ^3) :
    fderiv ℝ (cutoffField f n) x = cutoff n x • fderiv ℝ f x +
      (fderiv ℝ (cutoff n) x).smulRight (f x) :=
  fderiv_fun_smul ((cutoff_smooth n).differentiable (by simp) x) (hf.differentiable (by simp) x)

/-- Cutoff fields converge pointwise to the field. -/
theorem cutoffField_tendsto (f : ℝ^3 → V) (x : ℝ^3) :
    Tendsto (fun n ↦ cutoffField f n x) atTop (𝓝 (f x)) := by
  simpa only [one_smul, cutoffField] using (cutoff_tendsto x).smul_const (f x)

/-- Derivatives of cutoff fields converge pointwise to the derivative. -/
theorem cutoffField_fderiv_tendsto (f : ℝ^3 → V) (hf : ContDiff ℝ ∞ f) (x : ℝ^3) :
    Tendsto (fun n ↦ fderiv ℝ (cutoffField f n) x) atTop (𝓝 (fderiv ℝ f x)) := by
  have hright : Tendsto (fun n ↦ (fderiv ℝ (cutoff n) x).smulRight (f x)) atTop (𝓝 0) := by
    have hc : Continuous (fun L : ℝ^3 →L[ℝ] ℝ ↦ L.smulRight (f x)) := by fun_prop
    simpa only [ContinuousLinearMap.zero_smulRight, Function.comp_def]
        using hc.continuousAt.tendsto.comp
      (cutoff_derivative_tendsto x)
  simp_rw [cutoffField_fderiv f hf]
  simpa only [one_smul, add_zero] using ((cutoff_tendsto x).smul_const (fderiv ℝ f x)).add hright

end EulerLpTranslation
