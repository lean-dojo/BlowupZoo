/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Integration.Compact.TimeIntegral
import NavierStokes.R3.Comparison.Cutoffs
import Mathlib.Analysis.Normed.Group.ZeroAtInfty

/-!
# Weak time continuity from uniform spatial `L¹` bounds

A jointly continuous scalar field with uniformly bounded spatial `L¹` norm has pairings
continuous in time against every continuous test vanishing at infinity. The test is
approximated by compactly supported tests `cutoffTest R ψ`; the field needs no support or
derivative bound.

## Main results

* `continuousOn_pairing`: continuity in time of the pairing with a test vanishing at
  infinity.
-/


noncomputable section

open Set Filter MeasureTheory
open scoped Topology ZeroAtInfty

namespace NavierStokesR3.WeakTimeContinuity

open ProblemStatement ComparisonCutoffs

/-- The compact approximation to the spatial test. -/
def cutoffTest (R : ℝ) (ψ : ℝ^3 → ℂ) (x : ℝ^3) : ℂ :=
  (cutoff R x : ℂ) * ψ x

/-- Uniform spatial `L¹` bounds upgrade compact-test continuity to continuity
for every continuous test vanishing at infinity. -/
theorem continuousOn_pairing {s : Set ℝ} {g : SpaceTime → ℝ} {M : ℝ}
    (hg : ContinuousOn g (s ×ˢ univ))
    (hints : ∀ t ∈ s, Integrable (fun x : ℝ^3 ↦ g (t, x)) volume)
    (hbound : ∀ t ∈ s, (∫ x : ℝ^3, ‖g (t, x)‖) ≤ M)
    {ψ : ℝ^3 → ℂ} (hψ : Continuous ψ)
    (hψzero : Tendsto ψ (cocompact ℝ^3) (𝓝 0)) :
    ContinuousOn (fun t ↦ ∫ x : ℝ^3, (g (t, x) : ℂ) * ψ x) s := by
  let ψ₀ : C₀(ℝ^3, ℂ) := { toFun := ψ, continuous_toFun := hψ, zero_at_infty' := hψzero }
  obtain ⟨C, hC⟩ := ψ₀.isBounded_range.exists_norm_le
  have hcont (R : ℝ) : Continuous (cutoffTest R ψ) :=
    (Complex.continuous_ofReal.comp (cutoff_smooth R).continuous).mul hψ
  have hsub (R : ℝ) (x : ℝ^3) : ‖ψ x - cutoffTest R ψ x‖ ≤ ‖ψ x‖ := by
    have heq : ψ x - cutoffTest R ψ x = ((1 - cutoff R x : ℝ) : ℂ) * ψ x := by
      simp only [cutoffTest, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (cutoff_le_one R x))]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [cutoff_nonneg R x])
  have hpairing {t : ℝ} (ht : t ∈ s) {φ : ℝ^3 → ℂ} (hφ : Continuous φ)
      (hφC : ∀ x, ‖φ x‖ ≤ C) :
      Integrable (fun x : ℝ^3 ↦ (g (t, x) : ℂ) * φ x) volume := by
    simpa only [mul_comm] using!
      (hints t ht).ofReal.bdd_mul hφ.aestronglyMeasurable (Filter.Eventually.of_forall hφC)
  -- The cut tests converge to `ψ` uniformly on all of space.
  have happrox : TendstoUniformly (fun R : ℝ ↦ cutoffTest R ψ) ψ atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    obtain ⟨A, hA⟩ := ZeroAtInftyContinuousMapClass.norm_le ψ₀ ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop A] with R hR hAR x
    rw [dist_eq_norm]
    by_cases hx : ‖x‖ ≤ R
    · simpa only [cutoffTest, cutoff_eq_one hR hx, Complex.ofReal_one, one_mul,
        sub_self, norm_zero] using hε
    · exact (hsub R x).trans_lt (hA x (lt_of_le_of_lt hAR (lt_of_not_ge hx)))
  have hpair : TendstoUniformlyOn
      (fun R : ℝ ↦ fun t ↦ ∫ x : ℝ^3, (g (t, x) : ℂ) * cutoffTest R ψ x)
      (fun t ↦ ∫ x : ℝ^3, (g (t, x) : ℂ) * ψ x) atTop s := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    have hden : 0 < max M 0 + 1 := by positivity
    have hδ : 0 < ε / (max M 0 + 1) := div_pos hε hden
    filter_upwards [Metric.tendstoUniformly_iff.1 happrox (ε / (max M 0 + 1)) hδ] with R hR t ht
    have hRC (x : ℝ^3) : ‖cutoffTest R ψ x‖ ≤ C := by
      refine le_trans ?_ (hC (ψ x) ⟨x, rfl⟩)
      simp only [cutoffTest, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cutoff_nonneg R x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one R x)
    calc
      dist (∫ x : ℝ^3, (g (t, x) : ℂ) * ψ x)
          (∫ x : ℝ^3, (g (t, x) : ℂ) * cutoffTest R ψ x)
          ≤ ∫ x : ℝ^3, ε / (max M 0 + 1) * ‖g (t, x)‖ := by
        rw [dist_eq_norm, ← integral_sub (hpairing ht hψ fun x ↦ hC (ψ x) ⟨x, rfl⟩)
          (hpairing ht (hcont R) hRC)]
        refine norm_integral_le_of_norm_le ((hints t ht).norm.const_mul _) (ae_of_all _ fun x ↦ ?_)
        rw [← mul_sub, norm_mul, Complex.norm_real, mul_comm]
        exact mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using (hR x).le)
          (norm_nonneg _)
      _ ≤ ε / (max M 0 + 1) * max M 0 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((hbound t ht).trans (le_max_left _ _)) hδ.le
      _ < ε / (max M 0 + 1) * (max M 0 + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = ε := div_mul_cancel₀ ε hden.ne'
  -- Each cut pairing is continuous, since its integrand vanishes off a fixed ball.
  refine hpair.continuousOn ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_).frequently
  refine CompactTimeIntegral.continuousOn_integral
    (F := fun z : SpaceTime ↦ (g z : ℂ) * cutoffTest R ψ z.2)
    (isCompact_closedBall (0 : ℝ^3) (2 * R))
    ((Complex.continuous_ofReal.comp_continuousOn hg).mul
      ((hcont R).comp continuous_snd).continuousOn) fun t _ x hx ↦ ?_
  have hxnorm : 2 * R ≤ ‖x‖ := by
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  simp only [cutoffTest, cutoff_eq_zero hR hxnorm, Complex.ofReal_zero, zero_mul, mul_zero]

end NavierStokesR3.WeakTimeContinuity
