/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An arctangent lifespan bound for the Hou–Luo moment inequalities

If `I' ≥ J`, `J' ≥ c I²`, `c > 0`, `I t₀ > 0`, and `J t₀ ≥ 0`, then a pair continuous
through the closed endpoint `T` satisfies `T < t₀ + π / √(c * I t₀)`.

The proof uses the cubic energy and the bounded clock
`arctan √(2 * (w - w t₀) / (3 * w t₀))`, where `w' = J` and `w ≤ I`.
Its derivative is at least `√(c * w t₀) / 2`. Continuity at the initial endpoint is enough
for the mean-value inequality; no derivative of the square root is asserted there.

This module uses Mathlib directly. It does not import the older waiting-time/Riccati comparison.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real

namespace HouLuo.ScalarComparison

/-- A Riccati inequality with a positive constant term has the arctangent horizon `π / (2a)`.
Only continuity, not differentiability, is required at the two closed endpoints. -/
theorem right_endpoint_lt_arctan_horizon {z : ℝ → ℝ} {a t₀ T : ℝ}
    (ha : 0 < a) (hz₀ : z t₀ = 0)
    (hz_cont : ContinuousOn z (Icc t₀ T))
    (hz_diff : DifferentiableOn ℝ z (Ioo t₀ T))
    (hz_deriv : ∀ t ∈ Ioo t₀ T, a * (1 + z t ^ 2) ≤ deriv z t) :
    T < t₀ + π / (2 * a) := by
  rcases le_or_gt T t₀ with hT | hT
  · exact hT.trans_lt (lt_add_of_pos_right _ (by positivity))
  have hd : ∀ t ∈ Ioo t₀ T,
      HasDerivAt (fun s ↦ arctan (z s)) (1 / (1 + z t ^ 2) * deriv z t) t := fun t ht ↦
    ((hz_diff t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt.arctan
  have hbound : ∀ t ∈ interior (Icc t₀ T), a ≤ deriv (fun s ↦ arctan (z s)) t := by
    rw [interior_Icc]
    intro t ht
    rw [(hd t ht).deriv]
    have h := (le_div_iff₀ (show 0 < 1 + z t ^ 2 by positivity)).2 (hz_deriv t ht)
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using h
  have hclock := (convex_Icc t₀ T).mul_sub_le_image_sub_of_le_deriv
    (Real.continuous_arctan.comp_continuousOn hz_cont)
    (by rw [interior_Icc]; exact fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    hbound t₀ (left_mem_Icc.2 hT.le) T (right_mem_Icc.2 hT.le) hT.le
  dsimp only [Function.comp_def] at hclock
  simp only [hz₀, arctan_zero, sub_zero] at hclock
  have h : a * (T - t₀) < π / 2 := hclock.trans_lt (arctan_lt_pi_div_two (z T))
  have h' : T - t₀ < π / (2 * a) := (lt_div_iff₀ (by positivity)).2 (by nlinarith)
  linarith

/-- Cubic energy for a primitive of the second moment. -/
theorem monotoneOn_cubic_energy {w J : ℝ → ℝ} {c t₀ T : ℝ}
    (hw_cont : ContinuousOn w (Icc t₀ T)) (hJ_cont : ContinuousOn J (Icc t₀ T))
    (hw_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt w (J t) t)
    (hJ_diff : DifferentiableOn ℝ J (Ioo t₀ T)) (hJ_nonneg : ∀ t ∈ Ioo t₀ T, 0 ≤ J t)
    (hJ_deriv : ∀ t ∈ Ioo t₀ T, c * w t ^ 2 ≤ deriv J t) :
    MonotoneOn (fun t ↦ J t ^ 2 - 2 * c / 3 * w t ^ 3) (Icc t₀ T) := by
  have hE : ∀ t ∈ Ioo t₀ T, HasDerivAt (fun t ↦ J t ^ 2 - 2 * c / 3 * w t ^ 3)
      (2 * J t * (deriv J t - c * w t ^ 2)) t := by
    intro t ht
    have hJ := ((hJ_diff t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
    convert (hJ.pow 2).sub (((hw_deriv t ht).pow 3).const_mul (2 * c / 3)) using 1; ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ T) (by fun_prop) ?_ ?_
  · rw [interior_Icc]
    exact fun t ht ↦ (hE t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hE t ht).deriv]
    exact mul_nonneg (mul_nonneg zero_le_two (hJ_nonneg t ht)) (sub_nonneg.2 (hJ_deriv t ht))

/-- **Arctangent lifespan when a primitive of `J` lies below `I`.**
The assumptions match the older quadratic-system comparison, with the sharper horizon. -/
theorem right_endpoint_lt_arctan_of_hasDerivAt {w I J : ℝ → ℝ} {c t₀ T : ℝ} (hc : 0 < c)
    (hw₀ : 0 < w t₀) (hJ₀ : 0 ≤ J t₀)
    (hw_cont : ContinuousOn w (Icc t₀ T)) (hJ_cont : ContinuousOn J (Icc t₀ T))
    (hw_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt w (J t) t)
    (hJ_diff : DifferentiableOn ℝ J (Ioo t₀ T)) (hwI : ∀ t ∈ Ioo t₀ T, w t ≤ I t)
    (hJ_deriv : ∀ t ∈ Ioo t₀ T, c * I t ^ 2 ≤ deriv J t) :
    T < t₀ + π / √(c * w t₀) := by
  rcases le_or_gt T t₀ with hT | hT
  · exact hT.trans_lt (lt_add_of_pos_right _ (by positivity))
  have ht₀ : t₀ ∈ Icc t₀ T := left_mem_Icc.2 hT.le
  have hJ_mono : MonotoneOn J (Icc t₀ T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ T) hJ_cont ?_ ?_
    · rwa [interior_Icc]
    · rw [interior_Icc]
      exact fun t ht ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hJ_deriv t ht)
  have hJ_nonneg : ∀ t ∈ Icc t₀ T, 0 ≤ J t := fun t ht ↦ hJ₀.trans (hJ_mono ht₀ ht ht.1)
  have hw_mono : MonotoneOn w (Icc t₀ T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ T) hw_cont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht ↦ (hw_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hw_deriv t ht).deriv]
      exact hJ_nonneg t (Ioo_subset_Icc_self ht)
  have hw_ge : ∀ t ∈ Icc t₀ T, w t₀ ≤ w t := fun t ht ↦ hw_mono ht₀ ht ht.1
  have hJ_deriv' : ∀ t ∈ Ioo t₀ T, c * w t ^ 2 ≤ deriv J t := fun t ht ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (hw₀.le.trans (hw_ge t (Ioo_subset_Icc_self ht))) (hwI t ht) 2) hc.le).trans (hJ_deriv t ht)
  -- Strict positivity on the open interval needs no quantitative waiting-time estimate.
  have hJ_strict : StrictMonoOn J (Icc t₀ T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₀ T) hJ_cont ?_
    rw [interior_Icc]
    intro t ht
    exact (mul_pos hc (pow_pos (hw₀.trans_le (hw_ge t (Ioo_subset_Icc_self ht))) 2)).trans_le
      (hJ_deriv' t ht)
  have hw_strict : StrictMonoOn w (Icc t₀ T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₀ T) hw_cont ?_
    rw [interior_Icc]
    intro t ht
    rw [(hw_deriv t ht).deriv]
    exact hJ₀.trans_lt (hJ_strict ht₀ (Ioo_subset_Icc_self ht) ht.1)
  have hw_pos : ∀ t ∈ Ioo t₀ T, 0 < w t - w t₀ := fun t ht ↦
    sub_pos.2 (hw_strict ht₀ (Ioo_subset_Icc_self ht) ht.1)
  -- Retain the full cubic energy, then factor it using the positive initial value.
  have hE : ∀ t ∈ Icc t₀ T, 2 * c / 3 * (w t - w t₀) * (w t + w t₀ / 2) ^ 2 ≤ J t ^ 2 := by
    intro t ht
    have h := monotoneOn_cubic_energy hw_cont hJ_cont hw_deriv hJ_diff
      (fun s hs ↦ hJ_nonneg s (Ioo_subset_Icc_self hs)) hJ_deriv' ht₀ ht ht.1
    have he : 2 * c / 3 * (w t ^ 3 - w t₀ ^ 3) ≤ J t ^ 2 := by
      nlinarith [sq_nonneg (J t₀)]
    have hf : (w t - w t₀) * (w t + w t₀ / 2) ^ 2 ≤ w t ^ 3 - w t₀ ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (w t₀)) (sub_nonneg.2 (hw_ge t ht))]
    calc
      _ = 2 * c / 3 * ((w t - w t₀) * (w t + w t₀ / 2) ^ 2) := by ring
      _ ≤ 2 * c / 3 * (w t ^ 3 - w t₀ ^ 3) :=
        mul_le_mul_of_nonneg_left hf (show 0 ≤ 2 * c / 3 by positivity)
      _ ≤ J t ^ 2 := he
  let z : ℝ → ℝ := fun t ↦ √(2 * (w t - w t₀) / (3 * w t₀))
  have hz_cont : ContinuousOn z (Icc t₀ T) := by dsimp [z]; fun_prop
  have hz₀ : z t₀ = 0 := by simp [z]
  have hz_arg : ∀ t ∈ Ioo t₀ T, 0 < 2 * (w t - w t₀) / (3 * w t₀) :=
    fun t ht ↦ by have := hw_pos t ht; positivity
  have hz_pos : ∀ t ∈ Ioo t₀ T, 0 < z t := fun t ht ↦ Real.sqrt_pos.2 (hz_arg t ht)
  have hz : ∀ t ∈ Ioo t₀ T, HasDerivAt z
      ((2 * J t / (3 * w t₀)) / (2 * z t)) t := fun t ht ↦
    ((((hw_deriv t ht).sub_const (w t₀)).const_mul 2).div_const (3 * w t₀)).sqrt
      (hz_arg t ht).ne'
  have hz_deriv : ∀ t ∈ Ioo t₀ T,
      (√(c * w t₀) / 2) * (1 + z t ^ 2) ≤ deriv z t := by
    intro t ht
    have hz2 : z t ^ 2 = 2 * (w t - w t₀) / (3 * w t₀) := Real.sq_sqrt (hz_arg t ht).le
    have hweq : w t = w t₀ + (3 * w t₀ / 2) * z t ^ 2 := by
      have heq := (eq_div_iff (show 3 * w t₀ ≠ 0 by positivity)).1 hz2
      nlinarith
    have hJbound : (√(c * w t₀) / 2) * (1 + z t ^ 2) * (3 * w t₀ * z t) ≤ J t := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (hJ_nonneg t (Ioo_subset_Icc_self ht)) ?_
      calc
        ((√(c * w t₀) / 2) * (1 + z t ^ 2) * (3 * w t₀ * z t)) ^ 2
            = 2 * c / 3 * (w t - w t₀) * (w t + w t₀ / 2) ^ 2 := by
              rw [hweq]
              simp only [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hc.le hw₀.le)]
              ring
        _ ≤ J t ^ 2 := hE t (Ioo_subset_Icc_self ht)
    rw [(hz t ht).deriv]
    rw [le_div_iff₀ (mul_pos two_pos (hz_pos t ht)), le_div_iff₀ (by positivity)]
    nlinarith [hJbound]
  have h := right_endpoint_lt_arctan_horizon (by positivity : 0 < √(c * w t₀) / 2) hz₀
    hz_cont (fun t ht ↦ (hz t ht).differentiableAt.differentiableWithinAt) hz_deriv
  simpa only [show 2 * (√(c * w t₀) / 2) = √(c * w t₀) by ring] using h

/-- **Sharper comparison for `I' ≥ J`, `J' ≥ c I²`.**
The primitive of `J` avoids differentiating the inequality `I' ≥ J`. -/
theorem right_endpoint_lt_arctan_of_deriv_ge {I J : ℝ → ℝ} {c t₀ T : ℝ} (hc : 0 < c)
    (hI₀ : 0 < I t₀) (hJ₀ : 0 ≤ J t₀)
    (hI_cont : ContinuousOn I (Icc t₀ T)) (hJ_cont : ContinuousOn J (Icc t₀ T))
    (hI_diff : DifferentiableOn ℝ I (Ioo t₀ T)) (hJ_diff : DifferentiableOn ℝ J (Ioo t₀ T))
    (hI_deriv : ∀ t ∈ Ioo t₀ T, J t ≤ deriv I t)
    (hJ_deriv : ∀ t ∈ Ioo t₀ T, c * I t ^ 2 ≤ deriv J t) :
    T < t₀ + π / √(c * I t₀) := by
  rcases le_or_gt T t₀ with hT | hT
  · exact hT.trans_lt (lt_add_of_pos_right _ (by positivity))
  have hw₀ : 0 < I t₀ + ∫ s in t₀..t₀, J s := by
    rwa [intervalIntegral.integral_same, add_zero]
  have hw_cont : ContinuousOn (fun t ↦ I t₀ + ∫ s in t₀..t, J s) (Icc t₀ T) := by
    have hint : IntegrableOn J (uIcc t₀ T) := by
      rw [uIcc_of_le hT.le]
      exact hJ_cont.integrableOn_Icc
    have h := intervalIntegral.continuousOn_primitive_interval hint
    rw [uIcc_of_le hT.le] at h
    exact h.const_add (I t₀)
  have hw_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt (fun t ↦ I t₀ + ∫ s in t₀..t, J s) (J t) t :=
    fun t ht ↦ (intervalIntegral.integral_hasDerivAt_right
      ((hJ_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hJ_cont.mono Ioo_subset_Icc_self) t ht)
      (hJ_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add (I t₀)
  have hwI : ∀ t ∈ Ioo t₀ T, I t₀ + ∫ s in t₀..t, J s ≤ I t := fun t ht ↦ by
    have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le ht.1.le
      (hI_cont.mono (Icc_subset_Icc_right ht.2.le))
      (fun s hs ↦ ((hI_diff s ⟨hs.1, hs.2.trans ht.2⟩).differentiableAt
        (Ioo_mem_nhds hs.1 (hs.2.trans ht.2))).hasDerivAt.hasDerivWithinAt)
      (hJ_cont.mono (Icc_subset_Icc_right ht.2.le)).integrableOn_Icc
      fun s hs ↦ hI_deriv s ⟨hs.1, hs.2.trans ht.2⟩
    linarith
  have h := right_endpoint_lt_arctan_of_hasDerivAt (w := fun t ↦ I t₀ + ∫ s in t₀..t, J s)
    hc hw₀ hJ₀ hw_cont hJ_cont hw_deriv hJ_diff hwI hJ_deriv
  simpa only [intervalIntegral.integral_same, add_zero] using h

end HouLuo.ScalarComparison
