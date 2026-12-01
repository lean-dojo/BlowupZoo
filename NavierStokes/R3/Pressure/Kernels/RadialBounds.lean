/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.Setup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import CAS.CEGA

/-!
# The radial majorant of the cutoff commutator

The commutator kernel of the proof of Lemma 10.5 is bounded by
`K_R(z) = |z|^{-3} min(|z|/R, 1)`. The cancellation factor makes `K_R` belong to `L^{4/3}`
in three dimensions, with `‖K_R‖_{4/3}^{4/3} = R^{-1} ‖K_1‖_{4/3}^{4/3}`. The proof uses the
layer-cake formula and the volume of balls, so no principal-value integral occurs.

## Main definitions

* `radialCommutatorKernel`: the radial majorant `K_R`.

## Main results

* `radialCommutatorKernel_memLp`: `K_R` belongs to `L^{4/3}`.
* `radialCommutatorKernel_lpNorm_scale`: the scaling of its norm in `R`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the kernel `K_R` and `‖K_R‖_{4/3}^{4/3} ≤ C R⁻¹`.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace NavierStokesR3.Comparison

open ProblemStatement

/-- The positive radial majorant after inserting the cutoff difference. -/
def radialCommutatorKernel (R : ℝ) (z : ℝ^3) : ℝ :=
  ‖z‖ ^ (-3 : ℝ) * min (‖z‖ / R) 1

/-- The radial kernel is nonnegative. -/
private theorem radialCommutatorKernel_nonneg {R : ℝ} (hR : 0 < R) (z : ℝ^3) :
    0 ≤ radialCommutatorKernel R z := by cas

/-- The radial kernel is measurable. -/
private theorem radialCommutatorKernel_measurable (R : ℝ) :
    Measurable (radialCommutatorKernel R) := by
  unfold radialCommutatorKernel
  fun_prop

/-- The radial kernel vanishes at the origin. -/
@[simp] private theorem radialCommutatorKernel_zero (R : ℝ) :
    radialCommutatorKernel R 0 = 0 := by
  simp [radialCommutatorKernel]

/-- The bounds `K_1(z)^{4/3} ≤ |z|^{-4}` and `K_1(z)^{4/3} ≤ |z|^{-8/3}`, from
`K_1(z) ≤ |z|^{-3}` and `K_1(z) ≤ |z|^{-2}`. -/
private theorem kernel_one_power_le (z : ℝ^3) :
    radialCommutatorKernel 1 z ^ (4 / 3 : ℝ) ≤ ‖z‖ ^ (-4 : ℝ) ∧
      radialCommutatorKernel 1 z ^ (4 / 3 : ℝ) ≤ ‖z‖ ^ (-(8 / 3) : ℝ) := by
  have h0 := radialCommutatorKernel_nonneg zero_lt_one z
  have h3 : radialCommutatorKernel 1 z ≤ ‖z‖ ^ (-3 : ℝ) :=
    mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (min_le_right _ _)
  have h2 : radialCommutatorKernel 1 z ≤ ‖z‖ ^ (-2 : ℝ) := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    calc
      radialCommutatorKernel 1 z ≤ ‖z‖ ^ (-3 : ℝ) * ‖z‖ ^ (1 : ℝ) := by cas
      _ = ‖z‖ ^ (-2 : ℝ) := by rw [← Real.rpow_add (norm_pos_iff.mpr hz)]; norm_num
  constructor
  · calc
      _ ≤ (‖z‖ ^ (-3 : ℝ)) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow h0 h3 (by norm_num)
      _ = _ := by rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
  · calc
      _ ≤ (‖z‖ ^ (-2 : ℝ)) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow h0 h2 (by norm_num)
      _ = _ := by rw [← Real.rpow_mul (norm_nonneg _)]; norm_num

/-- A level set of a function below `|z|^q`, `q < 0`, lies in a ball. -/
private theorem levelset_measure_le_ball {f : ℝ^3 → ℝ} {q t : ℝ}
    (hq : q < 0) (ht : 0 < t) (hf : ∀ z, f z ≤ ‖z‖ ^ q) :
    volume {z | t ≤ f z} ≤ volume (Metric.closedBall (0 : ℝ^3) (t ^ q⁻¹)) := by
  apply measure_mono
  intro z hz
  have hn : 0 < ‖z‖ := by
    by_contra hn
    have hnz : ‖z‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
    have := hz.trans (hf z)
    rw [hnz, Real.zero_rpow hq.ne] at this
    exact (not_le_of_gt ht) this
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Real.le_rpow_inv_iff_of_neg hn ht hq).mpr (hz.trans (hf z))

/-- The volume of the closed ball of radius `t^q` in `ℝ³`. -/
private theorem ball_measure_power (t q : ℝ) (ht : 0 < t) :
    volume (Metric.closedBall (0 : ℝ^3) (t ^ q)) =
      ENNReal.ofReal (t ^ (q * 3)) * volume (Metric.ball (0 : ℝ^3) 1) := by
  rw [Measure.addHaar_closedBall volume (0 : ℝ^3) (Real.rpow_nonneg ht.le _)]
  congr 2
  simp only [finrank_euclideanSpace,
    Fintype.card_fin]
  rw [Real.rpow_mul ht.le]
  exact (Real.rpow_natCast (t ^ q) 3).symm

/-- The function `K_1^{4/3}` is integrable. -/
private theorem kernel_one_power_integrable :
    Integrable (fun z : ℝ^3 ↦ radialCommutatorKernel 1 z ^ (4 / 3 : ℝ)) := by
  let f : ℝ^3 → ℝ := fun z ↦ radialCommutatorKernel 1 z ^ (4 / 3 : ℝ)
  have hm : Measurable f := (radialCommutatorKernel_measurable 1).pow_const _
  have hn : ∀ z, 0 ≤ f z := fun z ↦
    Real.rpow_nonneg (radialCommutatorKernel_nonneg (by norm_num) z) _
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change HasFiniteIntegral f volume
  rw [hasFiniteIntegral_iff_eNorm, lintegral_eNorm_of_nonneg hn,
    lintegral_eq_lintegral_meas_le volume (Filter.Eventually.of_forall hn) hm.aemeasurable]
  calc
    (∫⁻ t in Ioi (0 : ℝ), volume {z | t ≤ f z}) ≤
        ∫⁻ t in Ioc (0 : ℝ) 1 ∪ Ioi 1, volume {z | t ≤ f z} :=
      lintegral_mono_set Ioi_subset_Ioc_union_Ioi
    _ ≤ (∫⁻ t in Ioc (0 : ℝ) 1, volume {z | t ≤ f z}) +
        ∫⁻ t in Ioi (1 : ℝ), volume {z | t ≤ f z} := lintegral_union_le _ _ _
    _ < ∞ := by
      apply ENNReal.add_lt_top.mpr
      constructor
      · calc
          (∫⁻ t in Ioc (0 : ℝ) 1, volume {z | t ≤ f z}) ≤
              ∫⁻ t in Ioc (0 : ℝ) 1,
                ENNReal.ofReal (t ^ (-(3 / 4) : ℝ)) *
                  volume (Metric.ball (0 : ℝ^3) 1) := by
            apply setLIntegral_mono' measurableSet_Ioc
            intro t ht
            calc
              volume {z | t ≤ f z} ≤
                  volume (Metric.closedBall (0 : ℝ^3) (t ^ ((-4 : ℝ)⁻¹))) :=
                levelset_measure_le_ball (by norm_num) ht.1 fun z ↦ (kernel_one_power_le z).1
              _ = _ := by
                rw [ball_measure_power t _ ht.1]
                norm_num
          _ < ∞ := by
            rw [lintegral_mul_const' _ _ measure_ball_lt_top.ne]
            apply ENNReal.mul_lt_top _ measure_ball_lt_top
            apply IntegrableOn.setLIntegral_lt_top
            rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
            exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      · calc
          (∫⁻ t in Ioi (1 : ℝ), volume {z | t ≤ f z}) ≤
              ∫⁻ t in Ioi (1 : ℝ),
                ENNReal.ofReal (t ^ (-(9 / 8) : ℝ)) *
                  volume (Metric.ball (0 : ℝ^3) 1) := by
            apply setLIntegral_mono' measurableSet_Ioi
            intro t ht
            have ht0 : 0 < t := zero_lt_one.trans ht
            calc
              volume {z | t ≤ f z} ≤
                  volume (Metric.closedBall (0 : ℝ^3) (t ^ ((-(8 / 3) : ℝ)⁻¹))) :=
                levelset_measure_le_ball (by norm_num) ht0 fun z ↦ (kernel_one_power_le z).2
              _ = _ := by
                rw [ball_measure_power t _ ht0]
                norm_num
          _ < ∞ := by
            rw [lintegral_mul_const' _ _ measure_ball_lt_top.ne]
            exact ENNReal.mul_lt_top
              (IntegrableOn.setLIntegral_lt_top
                (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one))
              measure_ball_lt_top

/-- The scaling `K_R(z)^{4/3} = R^{-4} K_1(z/R)^{4/3}`. -/
private theorem kernel_power_scale {R : ℝ} (hR : 0 < R) (z : ℝ^3) :
    radialCommutatorKernel R z ^ (4 / 3 : ℝ) =
      R ^ (-4 : ℝ) * radialCommutatorKernel 1 (R⁻¹ • z) ^ (4 / 3 : ℝ) := by
  have hscale : radialCommutatorKernel R z =
      R ^ (-3 : ℝ) * radialCommutatorKernel 1 (R⁻¹ • z) := by
    simp only [radialCommutatorKernel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), div_one]
    rw [Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg z), Real.inv_rpow hR.le]
    have hpow : R ^ (-3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    simp only [div_eq_mul_inv, mul_comm R⁻¹ ‖z‖]
    field_simp
  rw [hscale, Real.mul_rpow (Real.rpow_nonneg hR.le _)
    (radialCommutatorKernel_nonneg (by norm_num) _), ← Real.rpow_mul hR.le]
  norm_num

/-- The cancellation kernel belongs to `L^(4/3)`. -/
theorem radialCommutatorKernel_memLp {R : ℝ} (hR : 0 < R) :
    MemLp (radialCommutatorKernel R) (4 / 3 : ℝ≥0∞) volume := by
  apply (integrable_norm_rpow_iff
    (radialCommutatorKernel_measurable R).aestronglyMeasurable
    (by norm_num : (4 / 3 : ℝ≥0∞) ≠ 0)
    (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne).mp
  simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat, Real.norm_eq_abs,
    abs_of_nonneg (radialCommutatorKernel_nonneg hR _), kernel_power_scale hR] using
    (kernel_one_power_integrable.comp_smul (inv_ne_zero hR.ne')).const_mul (R ^ (-4 : ℝ))

/-- The `L^{4/3}` norm of `K_R` as a power of its integral. -/
private theorem kernel_lpNorm_formula {R : ℝ} (hR : 0 < R) :
    comparisonLpNorm (4 / 3) (radialCommutatorKernel R) =
      (∫ z : ℝ^3, radialCommutatorKernel R z ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
  unfold comparisonLpNorm lpNorm
  rw [(radialCommutatorKernel_memLp hR).eLpNorm_eq_integral_rpow_norm
    (by norm_num) (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne]
  rw [show (4 / 3 : ℝ≥0∞).toReal = (4 / 3 : ℝ) by norm_num,
    show (4 / 3 : ℝ)⁻¹ = (3 / 4 : ℝ) by norm_num]
  have hnorm : (fun z : ℝ^3 ↦ ‖radialCommutatorKernel R z‖ ^ (4 / 3 : ℝ)) =
      (fun z : ℝ^3 ↦ radialCommutatorKernel R z ^ (4 / 3 : ℝ)) := by
    funext z
    rw [Real.norm_eq_abs, abs_of_nonneg (radialCommutatorKernel_nonneg hR z)]
  have hi : 0 ≤ ∫ z : ℝ^3, radialCommutatorKernel R z ^ (4 / 3 : ℝ) :=
    integral_nonneg fun z ↦ Real.rpow_nonneg (radialCommutatorKernel_nonneg hR z) _
  rw [hnorm, ENNReal.toReal_ofReal (Real.rpow_nonneg hi _)]

/-- The norm has exactly the scale required by the cutoff commutator. -/
theorem radialCommutatorKernel_lpNorm_scale {R : ℝ} (hR : 0 < R) :
    comparisonLpNorm (4 / 3) (radialCommutatorKernel R) =
      comparisonLpNorm (4 / 3) (radialCommutatorKernel 1) * R ^ (-(3 / 4) : ℝ) := by
  have hi : 0 ≤ ∫ z : ℝ^3, radialCommutatorKernel 1 z ^ (4 / 3 : ℝ) :=
    integral_nonneg fun z ↦
      Real.rpow_nonneg (radialCommutatorKernel_nonneg zero_lt_one z) _
  -- The change of variables `z = R y` gives `∫ K_R^{4/3} = R^{-1} ∫ K_1^{4/3}`.
  have hint : (∫ z : ℝ^3, radialCommutatorKernel R z ^ (4 / 3 : ℝ)) =
      R ^ (-1 : ℝ) * ∫ z : ℝ^3, radialCommutatorKernel 1 z ^ (4 / 3 : ℝ) := by
    have hpow : R ^ (-4 : ℝ) * R ^ (3 : ℕ) = R ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hR]
      norm_num
    simp_rw [kernel_power_scale hR]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
      (fun z : ℝ^3 ↦ radialCommutatorKernel 1 z ^ (4 / 3 : ℝ)) hR.le]
    simp only [finrank_euclideanSpace,
      Fintype.card_fin, smul_eq_mul, ← mul_assoc, hpow]
  rw [kernel_lpNorm_formula hR, kernel_lpNorm_formula zero_lt_one, hint,
    Real.mul_rpow (Real.rpow_nonneg hR.le _) hi, ← Real.rpow_mul hR.le]
  norm_num
  ring

end NavierStokesR3.Comparison
