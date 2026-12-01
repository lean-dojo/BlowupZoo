/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Normalization
public import CAS.Continuum.Interval.Elementary.Log
public import Mathlib.Analysis.Real.Pi.Bounds
public import CAS.CEGA
public meta import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Normalization
public meta import CAS.Continuum.Interval.Elementary.Log
public meta import Mathlib.Analysis.Real.Pi.Bounds

/-! # The singular endpoint tail of the two moment integrals

On the final paper panel, the certified quadratic weight pole absorbs the
logarithmic trace. The elementary inequality `log z ≤ z - 1` bounds the
remaining logarithm uniformly, so this panel needs no singular quadrature.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open Profiles Set MeasureTheory _root_.DeGregorio.LinearStability.VelocityMoments
open CAS.Continuum RationalInterval

/-- A exactly checked logarithm enclosure used in the final paper panel. -/
private theorem log_sixteen_thousand_le : Real.log 16000 ≤ 10 := by
  have h := logPointIntervalWith_sound 10 16000 (by norm_num)
  have hc : (logPointIntervalWith 10 16000 (by norm_num)).hi ≤ (10 : ℚ) := by
    cega [fast]
  exact h.2.trans (by exact_mod_cast hc)

/-- Clearing the endpoint pole makes the logarithmic trace uniformly small. -/
private theorem endpoint_mul_traceLog_le {x : ℝ} (hx : x ∈ Ioo (7999 / 800) 10) :
    (10 - x) * traceLog x ≤ 1 / 80 := by
  have hr : 0 < 10 - x := sub_pos.mpr hx.2
  have hx0 : 0 < x := by linarith only [hx.1]
  have he : (20 : ℝ) / (10 - x) = 16000 * ((1 / 800) / (10 - x)) := by
    ring
  have hl := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 800) hr)
  have hsum : Real.log (20 / (10 - x)) =
      Real.log 16000 + Real.log ((1 / 800) / (10 - x)) := by
    rw [he, Real.log_mul (by norm_num) (div_ne_zero (by norm_num) hr.ne')]
  have hratio : (10 + x) / (10 - x) ≤ 20 / (10 - x) :=
    div_le_div_of_nonneg_right (by linarith only [hx.2]) hr.le
  have hmono := Real.log_le_log (div_pos (by linarith only [hx0]) hr) hratio
  have hlog : traceLog x ≤ 10 + ((1 / 800) / (10 - x) - 1) := by
    unfold traceLog
    linarith only [hmono, hsum, hl, log_sixteen_thousand_le]
  have hmul := mul_le_mul_of_nonneg_left hlog hr.le
  have hc : (10 - x) * (10 + ((1 / 800) / (10 - x) - 1)) =
      9 * (10 - x) + 1 / 800 := by
    field_simp
    ring
  rw [hc] at hmul
  linarith only [hmul, hx.1]

/-- The regularized logarithmic term is nonnegative on the support. -/
private theorem traceLog_nonneg {x : ℝ} (hx : x ∈ Ioo 0 10) : 0 ≤ traceLog x := by
  unfold traceLog
  apply Real.log_nonneg
  exact (le_div_iff₀ (sub_pos.mpr hx.2)).mpr (by linarith only [hx.1])

/-- The exact endpoint floor bounds the denominator after its pole is cleared. -/
private theorem endpoint_denominator_ge {x : ℝ} (hx : x ∈ Ioo 0 10) :
    (17 / 2000 : ℝ) ≤ (10 - x) ^ 2 * weight x := by
  have hf : (17 / 2000 : ℝ) / (x - 10) ^ 2 ≤ weight x :=
    (le_add_of_nonneg_right
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 2000) (sq_nonneg (x + 10)))).trans
        (EndpointFloor.endpointPhi_le_weight hx)
  rw [show (x - 10) ^ 2 = (10 - x) ^ 2 by ring] at hf
  exact (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hx.2))).mp hf |>.trans_eq (mul_comm _ _)

/-- The origin density has a fixed integrable bound on the final paper panel. -/
private theorem origin_density_le_tail {x : ℝ} (hx : x ∈ Ioo (7999 / 800) 10) :
    (gc 10 x + g0 x) ^ 2 / weight x ≤
      (1 / 800 + 2 / 7999) ^ 2 / (Real.pi ^ 2 * (17 / 2000)) := by
  have hx' : x ∈ Ioo 0 10 := ⟨by linarith only [hx.1], hx.2⟩
  have hr := sub_pos.mpr hx.2
  have hφ := endpoint_denominator_ge hx'
  have ht₀ : 0 ≤ (10 - x) * traceLog x / 10 :=
    div_nonneg (mul_nonneg hr.le (traceLog_nonneg hx')) (by norm_num)
  have ht₁ : (10 - x) * traceLog x / 10 ≤ 1 / 800 := by
    linarith only [endpoint_mul_traceLog_le hx]
  have hu₀ : 0 ≤ 2 * (10 - x) / x :=
    div_nonneg (mul_nonneg (by norm_num) hr.le) hx'.1.le
  have hu₁ : 2 * (10 - x) / x ≤ 2 / 7999 := by
    apply (div_le_iff₀ hx'.1).mpr
    linarith only [hx.1]
  have hs : ((10 - x) * traceLog x / 10 - 2 * (10 - x) / x) ^ 2 ≤
      (1 / 800 + 2 / 7999) ^ 2 := by
    nlinarith only [ht₀, ht₁, hu₀, hu₁,
      mul_nonneg ht₀ hu₀, sq_nonneg (1 / 800 - (10 - x) * traceLog x / 10),
      sq_nonneg (2 / 7999 - 2 * (10 - x) / x)]
  have he : (gc 10 x + g0 x) ^ 2 / weight x =
      ((10 - x) * traceLog x / 10 - 2 * (10 - x) / x) ^ 2 /
        (Real.pi ^ 2 * ((10 - x) ^ 2 * weight x)) := by
    unfold gc g0 traceLog
    have hπ := Real.pi_ne_zero
    have hx0 := hx'.1.ne'
    have hr0 := hr.ne'
    have hw := (weight_pos hx').ne'
    cas using And.intro hπ (And.intro hx0 (And.intro hr0 hw))
  rw [he]
  exact div_le_div₀ (by positivity) hs (by positivity)
    (mul_le_mul_of_nonneg_left hφ (sq_nonneg Real.pi))

/-- The endpoint density has a fixed integrable bound on the final paper panel. -/
private theorem endpoint_density_le_tail {x : ℝ} (hx : x ∈ Ioo (7999 / 800) 10) :
    (gc 10 x + gL 10 x) ^ 2 / weight x ≤
      (801 / 800) ^ 2 / (Real.pi ^ 2 * (17 / 2000)) := by
  have hx' : x ∈ Ioo 0 10 := ⟨by linarith only [hx.1], hx.2⟩
  have hr := sub_pos.mpr hx.2
  have hφ := endpoint_denominator_ge hx'
  have hy : 0 < 10 + x := by linarith only [hx'.1]
  have ht₀ : 0 ≤ (10 - x) * traceLog x / 10 :=
    div_nonneg (mul_nonneg hr.le (traceLog_nonneg hx')) (by norm_num)
  have ht₁ : (10 - x) * traceLog x / 10 ≤ 1 / 800 := by
    linarith only [endpoint_mul_traceLog_le hx]
  have hu₀ : 0 ≤ 2 * x / (10 + x) :=
    div_nonneg (mul_nonneg (by norm_num) hx'.1.le) hy.le
  have hu₁ : 2 * x / (10 + x) ≤ 1 :=
    (div_le_iff₀ hy).mpr (by linarith only [hx.2])
  have hs : ((10 - x) * traceLog x / 10 + 2 * x / (10 + x)) ^ 2 ≤
      (801 / 800) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith only [ht₁, hu₁]
  have he : (gc 10 x + gL 10 x) ^ 2 / weight x =
      ((10 - x) * traceLog x / 10 + 2 * x / (10 + x)) ^ 2 /
        (Real.pi ^ 2 * ((10 - x) ^ 2 * weight x)) := by
    unfold gc gL traceLog
    have hπ := Real.pi_ne_zero
    have hr0 := hr.ne'
    have hw := (weight_pos hx').ne'
    have hy0 := hy.ne'
    have hd : (10 : ℝ) ^ 2 - x ^ 2 ≠ 0 := by
      rw [sq_sub_sq]
      exact mul_ne_zero hy0 hr0
    field_simp
    ring
  rw [he]
  exact div_le_div₀ (by positivity) hs (by positivity)
    (mul_le_mul_of_nonneg_left hφ (sq_nonneg Real.pi))

/-- The origin integral on the last panel is bounded without quadrature. -/
private theorem integral_origin_density_tail_le :
    (∫ x in Ioo (7999 / 800) 10, (gc 10 x + g0 x) ^ 2 / weight x) ≤
      (1 / 800) * ((1 / 800 + 2 / 7999) ^ 2 / (Real.pi ^ 2 * (17 / 2000))) := by
  have hsub : Ioo (7999 / 800 : ℝ) 10 ⊆ Ioo 0 10 :=
    fun _ hx ↦ ⟨by linarith only [hx.1], hx.2⟩
  have h := setIntegral_mono_on (integrable_origin_density.mono_set hsub)
    (integrableOn_const (C := (1 / 800 + 2 / 7999) ^ 2 /
      (Real.pi ^ 2 * (17 / 2000))) measure_Ioo_lt_top.ne) measurableSet_Ioo
    (fun _ hx ↦ origin_density_le_tail hx)
  simpa only [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul,
    show max ((10 : ℝ) - 7999 / 800) 0 = 1 / 800 by norm_num] using h

/-- The endpoint integral on the last panel is bounded without quadrature. -/
private theorem integral_endpoint_density_tail_le :
    (∫ x in Ioo (7999 / 800) 10, (gc 10 x + gL 10 x) ^ 2 / weight x) ≤
      (1 / 800) * ((801 / 800) ^ 2 / (Real.pi ^ 2 * (17 / 2000))) := by
  have hsub : Ioo (7999 / 800 : ℝ) 10 ⊆ Ioo 0 10 :=
    fun _ hx ↦ ⟨by linarith only [hx.1], hx.2⟩
  have h := setIntegral_mono_on (integrable_endpoint_density.mono_set hsub)
    (integrableOn_const (C := (801 / 800) ^ 2 /
      (Real.pi ^ 2 * (17 / 2000))) measure_Ioo_lt_top.ne) measurableSet_Ioo
    (fun _ hx ↦ endpoint_density_le_tail hx)
  simpa only [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul,
    show max ((10 : ℝ) - 7999 / 800) 0 = 1 / 800 by norm_num] using h

/-- A rational budget for the complete singular tail of the origin moment. -/
theorem integral_origin_density_tail_le_rational :
    (∫ x in Ioo (7999 / 800) 10, (gc 10 x + g0 x) ^ 2 / weight x) ≤ 1 / 20000000 := by
  have hπ : (3141592 / 1000000 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by
    convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.141592) Real.pi_gt_d6.le 2 using 1
    norm_num
  have h := div_le_div_of_nonneg_left
    (by positivity : (0 : ℝ) ≤ (1 / 800 + 2 / 7999) ^ 2)
    (by positivity : (0 : ℝ) < (3141592 / 1000000) ^ 2 * (17 / 2000))
    (mul_le_mul_of_nonneg_right hπ (by norm_num : (0 : ℝ) ≤ 17 / 2000))
  exact integral_origin_density_tail_le.trans
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 800)).trans (by norm_num))

/-- A rational budget for the complete singular tail of the endpoint moment. -/
theorem integral_endpoint_density_tail_le_rational :
    (∫ x in Ioo (7999 / 800) 10, (gc 10 x + gL 10 x) ^ 2 / weight x) ≤ 3 / 200 := by
  have hπ : (3141592 / 1000000 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by
    convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.141592) Real.pi_gt_d6.le 2 using 1
    norm_num
  have h := div_le_div_of_nonneg_left
    (by positivity : (0 : ℝ) ≤ (801 / 800) ^ 2)
    (by positivity : (0 : ℝ) < (3141592 / 1000000) ^ 2 * (17 / 2000))
    (mul_le_mul_of_nonneg_right hπ (by norm_num : (0 : ℝ) ≤ 17 / 2000))
  exact integral_endpoint_density_tail_le.trans
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 800)).trans (by norm_num))

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
