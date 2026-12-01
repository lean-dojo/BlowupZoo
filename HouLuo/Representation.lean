/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HouLuo.Kernel
public import HouLuo.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import HouLuo.HalfPeriod
import CAS.ExactTactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PDE.Analysis.Calculus.Periodic

/-!
# The velocity on the half period: Lemma 4.1

For an odd vorticity `ω` of period `L`, Lemma 4.1 of Choi, Hou, Kiselev, Luo, Šverák and Yao
writes the velocity (4.1) on the half period as

`u (x) cot (μ x) = -(1 / π) ∫₀^{L/2} K (x, y) ω (y) cot (μ y) dy`, `μ = π / L`, (4.2),

with the kernel `K (x, y) = s log |(s + 1) / (s - 1)|`, `s = tan (μ y) / tan (μ x)`, (4.3), which
is `HouLuo.kernel s`.

* `HouLuo.kernel_mul_cot`: the pointwise identity behind (4.2),
  `K (x, y) cot (μ y) = -(log |sin (μ (x - y))| - log |sin (μ (x + y))|) cot (μ x)`.
* `HouLuo.velocity_mul_cot`: formula (4.2).
* `HouLuo.two_div_pi_mul_integral_le`: for `ω ≥ 0` on the half period,
  `-(u (x) cot (μ x)) ≥ (2 / π) ∫ₓ^{L/2} ω (y) cot (μ y) dy`. This is how the proof of
  Theorem 2.1 uses Lemma 4.1 (a) and (b), `K ≥ 0` and `K ≥ 2` for `x < y`.
* `HouLuo.velocity_nonpos`: for `ω ≥ 0` on the half period, `u ≤ 0` there.

The paper states (4.2) on `[0, L / 2]` for `ω` periodic and odd. The Lean statements take `ω`
continuous and, for (4.2) and the lower bound, `x` in the open half period `(0, L / 2)`.
-/

@[expose] public noncomputable section

open Set Real Function MeasureTheory
open PDE.Analysis (logSinePotential logSinePotential_eq_integral_half odd_logSinePotential
  periodic_logSinePotential intervalIntegrable_mul_log_abs_sin
  apply_half_eq_zero_of_odd_of_periodic)

namespace HouLuo

variable {L : ℝ} {f : ℝ → ℝ}

/-- For `a ≠ b` in `(0, π / 2)`, with `s = tan b / tan a`:
`log |sin (a - b)| - log |sin (a + b)| = -log |(s + 1) / (s - 1)|`. -/
theorem log_abs_sin_sub {a b : ℝ} (ha : a ∈ Ioo 0 (π / 2)) (hb : b ∈ Ioo 0 (π / 2))
    (hab : a ≠ b) :
    log |sin (a - b)| - log |sin (a + b)| =
      -log |(tan b / tan a + 1) / (tan b / tan a - 1)| := by
  have hca : 0 < cos a := cos_pos_of_mem_Ioo ⟨by cas using [ha.1, pi_pos], ha.2⟩
  have hcb : 0 < cos b := cos_pos_of_mem_Ioo ⟨by cas using [hb.1, pi_pos], hb.2⟩
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha.1 (by cas using [ha.2, pi_pos])
  have hsub : sin (a - b) ≠ 0 := fun h0 ↦ hab <| sub_eq_zero.mp <|
    (sin_eq_zero_iff_of_lt_of_lt (by cas using [ha.1, hb.2, pi_pos])
      (by cas using [ha.2, hb.1, pi_pos])).mp h0
  have hadd : sin (a + b) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by cas using [ha.1, hb.1]) (by cas using [ha.2, hb.2])).ne'
  have h1 : tan b / tan a + 1 = sin (a + b) / (sin a * cos b) := by
    cas using [hcb.ne', hsa.ne']
  have h2 : tan b / tan a - 1 = -sin (a - b) / (sin a * cos b) := by
    cas using [hca.ne', hcb.ne', hsa.ne']
  rw [h1, h2, div_div_div_cancel_right₀ (mul_pos hsa hcb).ne', abs_div, abs_neg,
    log_div (abs_ne_zero.mpr hadd) (abs_ne_zero.mpr hsub)]
  cas

/-- The pointwise identity behind (4.2): for `x ≠ y` in `(0, L / 2)`,
`K (x, y) cot (μ y) = -(log |sin (μ (x - y))| - log |sin (μ (x + y))|) cot (μ x)`. -/
theorem kernel_mul_cot (hL : 0 < L) {x y : ℝ} (hx : x ∈ Ioo 0 (L / 2)) (hy : y ∈ Ioo 0 (L / 2))
    (hxy : x ≠ y) :
    kernel (tan (π * y / L) / tan (π * x / L)) * cot (π * y / L) =
      -(log |sin (π * (x - y) / L)| - log |sin (π * (x + y) / L)|) * cot (π * x / L) := by
  have ha := pi_mul_div_mem_Ioo hL hx
  have hb := pi_mul_div_mem_Ioo hL hy
  have hab : π * x / L ≠ π * y / L := fun h ↦ hxy <| by
    have h' := (div_left_inj₀ hL.ne').mp h
    exact mul_left_cancel₀ pi_ne_zero h'
  have hta : 0 < tan (π * x / L) := tan_pos_of_pos_of_lt_pi_div_two ha.1 ha.2
  have htb : 0 < tan (π * y / L) := tan_pos_of_pos_of_lt_pi_div_two hb.1 hb.2
  have key := log_abs_sin_sub ha hb hab
  rw [show π * x / L - π * y / L = π * (x - y) / L by cas,
    show π * x / L + π * y / L = π * (x + y) / L by cas] at key
  have hcx : cot (π * x / L) = (tan (π * x / L))⁻¹ := by
    rw [cot_eq_cos_div_sin, tan_eq_sin_div_cos, inv_div]
  have hcy : cot (π * y / L) = (tan (π * y / L))⁻¹ := by
    rw [cot_eq_cos_div_sin, tan_eq_sin_div_cos, inv_div]
  rw [key, kernel, hcx, hcy]
  cas using [hta.ne', htb.ne']

/-- **Formula (4.2).** For an odd continuous vorticity `f` of period `L` and `0 < x < L / 2`,
`u (x) cot (μ x) = -(1 / π) ∫₀^{L/2} K (x, y) f (y) cot (μ y) dy`, where
`u = logSinePotential L f` and `K (x, y) = kernel (tan (μ y) / tan (μ x))`. -/
theorem velocity_mul_cot (hL : 0 < L) (hf : Continuous f) (hper : f.Periodic L) (hodd : f.Odd)
    {x : ℝ} (hx : x ∈ Ioo 0 (L / 2)) :
    logSinePotential L f x * cot (π * x / L) =
      -(π⁻¹ * ∫ y in (0 : ℝ)..(L / 2),
        kernel (tan (π * y / L) / tan (π * x / L)) * (f y * cot (π * y / L))) := by
  have hae : ∀ᵐ y ∂volume, y ∈ uIoc (0 : ℝ) (L / 2) →
      kernel (tan (π * y / L) / tan (π * x / L)) * (f y * cot (π * y / L)) =
        -(f y * (log |sin (π * (x - y) / L)| - log |sin (π * (x + y) / L)|)) *
          cot (π * x / L) := by
    have h1 : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x ∧ y ≠ L / 2 := by
      refine (Filter.Eventually.and ?_ ?_) <;> simp [ae_iff, measure_singleton]
    filter_upwards [h1] with y hy hmem
    rw [uIoc_of_le (by positivity)] at hmem
    have hy' : y ∈ Ioo 0 (L / 2) := ⟨hmem.1, lt_of_le_of_ne hmem.2 hy.2⟩
    have := kernel_mul_cot hL hx hy' (Ne.symm hy.1)
    calc kernel (tan (π * y / L) / tan (π * x / L)) * (f y * cot (π * y / L))
        = f y * (kernel (tan (π * y / L) / tan (π * x / L)) * cot (π * y / L)) := by cas
      _ = _ := by rw [this]; cas
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_mul_const,
    logSinePotential_eq_integral_half hf hper hodd x, intervalIntegral.integral_neg]
  cas

/-- **Lower bound of the velocity** (Lemma 4.1 (a) and (b) as used in the proof of Theorem 2.1).
For an odd continuous vorticity `f ≥ 0` on the half period and `0 < x < L / 2`,
`(2 / π) ∫ₓ^{L/2} f (y) cot (μ y) dy ≤ -(u (x) cot (μ x))`. -/
theorem two_div_pi_mul_integral_le (hL : 0 < L) (hf : Continuous f) (hper : f.Periodic L)
    (hodd : f.Odd) (hpos : ∀ y ∈ Icc 0 (L / 2), 0 ≤ f y) {x : ℝ} (hx : x ∈ Ioo 0 (L / 2)) :
    2 / π * ∫ y in x..(L / 2), f y * cot (π * y / L) ≤
      -(logSinePotential L f x * cot (π * x / L)) := by
  -- the integrand of (4.4), with the sign and the factor `cot (μ x)` of (4.2)
  set F : ℝ → ℝ := fun y ↦
    -(f y * (log |sin (π * (x - y) / L)| - log |sin (π * (x + y) / L)|)) * cot (π * x / L)
    with hF
  have hFint : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b ↦ by
    have h1 := intervalIntegrable_mul_log_abs_sin hf L x a b
    have h2 := intervalIntegrable_mul_log_abs_sin hf L (-x) a b
    have h3 : (fun y ↦ f y * log |sin (π * (-x - y) / L)|) =
        fun y ↦ f y * log |sin (π * (x + y) / L)| := by
      funext y
      rw [show π * (-x - y) / L = -(π * (x + y) / L) by cas, sin_neg, abs_neg]
    rw [h3] at h2
    have := ((h1.sub h2).neg).mul_const (cot (π * x / L))
    refine this.congr fun y _ ↦ ?_
    simp only [hF, Pi.neg_apply]
    cas
  have hrepr : -(logSinePotential L f x * cot (π * x / L)) =
      π⁻¹ * ∫ y in (0 : ℝ)..(L / 2), F y := by
    rw [logSinePotential_eq_integral_half hf hper hodd x, hF, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_neg]
    cas
  have hG : IntervalIntegrable (fun y ↦ 2 * (f y * cot (π * y / L))) volume x (L / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx.2.le]
    exact continuousOn_const.mul (hf.continuousOn.mul ((continuousOn_cot hL).mono fun y hy ↦
      ⟨hx.1.trans_le hy.1, hy.2.trans_lt (half_lt_self hL)⟩))
  -- on `(0, x)` the integrand is nonnegative, on `(x, L / 2)` it is at least `2 f cot`
  have hlow : ∀ y ∈ Ioo 0 (L / 2), y ≠ x → 0 ≤ F y ∧ (x < y → 2 * (f y * cot (π * y / L)) ≤ F y) :=
    fun y hy hyx ↦ by
    have hk := kernel_mul_cot hL hx hy (Ne.symm hyx)
    have ha := pi_mul_div_mem_Ioo hL hx
    have hb := pi_mul_div_mem_Ioo hL hy
    have hta : 0 < tan (π * x / L) := tan_pos_of_pos_of_lt_pi_div_two ha.1 ha.2
    have htb : 0 < tan (π * y / L) := tan_pos_of_pos_of_lt_pi_div_two hb.1 hb.2
    have hFy : F y = f y * (kernel (tan (π * y / L) / tan (π * x / L)) * cot (π * y / L)) := by
      rw [hk, hF]
      cas
    have hfy := hpos y (Ioo_subset_Icc_self hy)
    refine ⟨?_, fun hlt ↦ ?_⟩
    · rw [hFy]
      exact mul_nonneg hfy (mul_nonneg (kernel_nonneg (div_pos htb hta).le) (cot_pos hL hy).le)
    · rw [hFy]
      have hs : 1 < tan (π * y / L) / tan (π * x / L) := by
        rw [one_lt_div hta]
        exact tan_lt_tan_of_nonneg_of_lt_pi_div_two ha.1.le hb.2 (by gcongr)
      have := two_le_kernel hs
      have hc := (cot_pos hL hy).le
      cas using [mul_le_mul_of_nonneg_left this (mul_nonneg hfy hc)]
  have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x ∧ y ≠ 0 ∧ y ≠ L / 2 := by
    refine (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)) <;>
      simp [ae_iff, measure_singleton]
  have h0 : 0 ≤ ∫ y in (0 : ℝ)..x, F y := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hx.1.le ?_
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with y hy hmem
    exact (hlow y ⟨lt_of_le_of_ne hmem.1 (Ne.symm hy.2.1), hmem.2.trans_lt hx.2⟩ hy.1).1
  have h1 : ∫ y in x..(L / 2), 2 * (f y * cot (π * y / L)) ≤ ∫ y in x..(L / 2), F y := by
    refine intervalIntegral.integral_mono_ae_restrict hx.2.le hG (hFint _ _) ?_
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with y hy hmem
    have hxy : x < y := lt_of_le_of_ne hmem.1 (Ne.symm hy.1)
    exact (hlow y ⟨hx.1.trans hxy, lt_of_le_of_ne hmem.2 hy.2.2⟩ hy.1).2 hxy
  rw [hrepr, ← intervalIntegral.integral_add_adjacent_intervals (hFint 0 x) (hFint x (L / 2))]
  rw [intervalIntegral.integral_const_mul] at h1
  have hpi : 0 < π⁻¹ := inv_pos.mpr pi_pos
  calc 2 / π * ∫ y in x..(L / 2), f y * cot (π * y / L)
      = π⁻¹ * (2 * ∫ y in x..(L / 2), f y * cot (π * y / L)) := by cas
    _ ≤ π⁻¹ * ((∫ y in (0 : ℝ)..x, F y) + ∫ y in x..(L / 2), F y) := by
        gcongr
        cas

/-- **The sign of the velocity**, `-u ≥ 0` on `[0, L / 2]`, of Section 4 of the paper. The
velocity of an odd continuous vorticity `f` of period `L` with `f ≥ 0` on the half period is
nonpositive on `[0, L / 2]`. -/
theorem velocity_nonpos (hL : 0 < L) (hf : Continuous f) (hper : f.Periodic L) (hodd : f.Odd)
    (hpos : ∀ y ∈ Icc 0 (L / 2), 0 ≤ f y) {x : ℝ} (hx : x ∈ Icc 0 (L / 2)) :
    logSinePotential L f x ≤ 0 := by
  rcases hx.1.eq_or_lt with rfl | h0
  · exact (odd_logSinePotential hper hodd).map_zero.le
  rcases hx.2.eq_or_lt with rfl | h2
  · exact (apply_half_eq_zero_of_odd_of_periodic (odd_logSinePotential hper hodd)
      (periodic_logSinePotential L f)).le
  have hx' : x ∈ Ioo 0 (L / 2) := ⟨h0, h2⟩
  have h := two_div_pi_mul_integral_le hL hf hper hodd hpos hx'
  have hint : 0 ≤ ∫ y in x..(L / 2), f y * cot (π * y / L) :=
    intervalIntegral.integral_nonneg h2.le fun y hy ↦
      mul_nonneg (hpos y ⟨h0.le.trans hy.1, hy.2⟩) (cot_nonneg hL ⟨h0.le.trans hy.1, hy.2⟩)
  have h1 : 0 ≤ 2 / π * ∫ y in x..(L / 2), f y * cot (π * y / L) :=
    mul_nonneg (by positivity) hint
  by_contra hu
  have := mul_pos (not_le.mp hu) (cot_pos hL hx')
  cas

end HouLuo
