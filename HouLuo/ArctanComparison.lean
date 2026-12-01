/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The arctangent bound for a quadratic system of second order

General; to move to PDEAtlas.

Let `I` and `J` be continuous on `[t₀, T]` and differentiable on `(t₀, T)`, with `I' ≥ J` and
`J' ≥ c I²` there, where `c > 0`. If `I (t₀) > 0` and `J (t₀) ≥ 0`, then

`T < t₀ + π / √(c I (t₀))`

(`right_endpoint_lt_arctan_of_deriv_ge`). The theorem holds for all real functions `I` and `J`
with these properties. It has the hypotheses of LeanPDE's
`QuadraticSystem.right_endpoint_lt_of_deriv_ge` and a smaller bound: `π < √(8 √3)`. The constant
`π` is not optimal.

## How it works

The function `w (t) = I (t₀) + ∫_{t₀}^t J` has `w' = J` and `w ≤ I`. Then `J` and `w` are
increasing, and the energy `J² - (2 c / 3) w³` is nondecreasing, so with `w₀ = w (t₀)`

`J² ≥ (2 c / 3) (w³ - w₀³) ≥ (2 c / 3) (w - w₀) (w + w₀ / 2)²`.

Hence `z = √(2 (w - w₀) / (3 w₀))` satisfies `z' ≥ (√(c w₀) / 2) (1 + z²)` on `(t₀, T)`, that is
`(arctan z)' ≥ √(c w₀) / 2`. Since `arctan z` is `0` at `t₀` and less than `π / 2` at `T`, the
mean value inequality gives `(√(c w₀) / 2) (T - t₀) < π / 2`. The square root is differentiated on
the open interval only, where `w > w₀`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real

namespace PDE.Solution.Singularity.FiniteTime.QuadraticSystem

/-- **Comparison lemma for `I' ≥ J`, `J' ≥ c I²`, with the arctangent bound.** Let `c > 0`, and
let `I` and `J` be continuous on `[t₀, T]` and differentiable on `(t₀, T)`, with `I' ≥ J` and
`J' ≥ c I²` there. If `I (t₀) > 0` and `J (t₀) ≥ 0`, then `T < t₀ + π / √(c I (t₀))`. -/
theorem right_endpoint_lt_arctan_of_deriv_ge {I J : ℝ → ℝ} {c t₀ T : ℝ} (hc : 0 < c)
    (hI₀ : 0 < I t₀) (hJ₀ : 0 ≤ J t₀)
    (hI_cont : ContinuousOn I (Icc t₀ T)) (hJ_cont : ContinuousOn J (Icc t₀ T))
    (hI_diff : DifferentiableOn ℝ I (Ioo t₀ T)) (hJ_diff : DifferentiableOn ℝ J (Ioo t₀ T))
    (hI_deriv : ∀ t ∈ Ioo t₀ T, J t ≤ deriv I t)
    (hJ_deriv : ∀ t ∈ Ioo t₀ T, c * I t ^ 2 ≤ deriv J t) :
    T < t₀ + π / √(c * I t₀) := by
  rcases le_or_gt T t₀ with hT | hT
  · exact hT.trans_lt (lt_add_of_pos_right _ (by positivity))
  have ht₀ : t₀ ∈ Icc t₀ T := left_mem_Icc.2 hT.le
  have hint : interior (Icc t₀ T) = Ioo t₀ T := interior_Icc
  -- The primitive `w` of `J` with `w (t₀) = I (t₀)` lies below `I`.
  obtain ⟨w, hw₀, hw_cont, hw_deriv, hwI⟩ : ∃ w : ℝ → ℝ, w t₀ = I t₀ ∧
      ContinuousOn w (Icc t₀ T) ∧ (∀ t ∈ Ioo t₀ T, HasDerivAt w (J t) t) ∧
      ∀ t ∈ Ioo t₀ T, w t ≤ I t := by
    refine ⟨fun t ↦ I t₀ + ∫ s in t₀..t, J s, by simp, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h := intervalIntegral.continuousOn_primitive_interval
        (show IntegrableOn J (uIcc t₀ T) by rw [uIcc_of_le hT.le]; exact hJ_cont.integrableOn_Icc)
      rw [uIcc_of_le hT.le] at h
      exact h.const_add (I t₀)
    · exact (intervalIntegral.integral_hasDerivAt_right
        ((hJ_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hJ_cont.mono Ioo_subset_Icc_self) t ht)
        (hJ_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add (I t₀)
    · have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le ht.1.le
        (hI_cont.mono (Icc_subset_Icc_right ht.2.le))
        (fun s hs ↦ ((hI_diff s ⟨hs.1, hs.2.trans ht.2⟩).differentiableAt
          (Ioo_mem_nhds hs.1 (hs.2.trans ht.2))).hasDerivAt.hasDerivWithinAt)
        (hJ_cont.mono (Icc_subset_Icc_right ht.2.le)).integrableOn_Icc
        fun s hs ↦ hI_deriv s ⟨hs.1, hs.2.trans ht.2⟩
      linarith
  rw [← hw₀] at hI₀ ⊢
  -- `J ≥ 0` and `w ≥ w (t₀)`, hence `J' ≥ c w²`; `J` and `w` are strictly increasing.
  have hJ_mono : MonotoneOn J (Icc t₀ T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t₀ T) hJ_cont (hint ▸ hJ_diff)
      (hint ▸ fun t ht ↦ (mul_nonneg hc.le (sq_nonneg _)).trans (hJ_deriv t ht))
  have hJ_nonneg : ∀ t ∈ Icc t₀ T, 0 ≤ J t := fun t ht ↦ hJ₀.trans (hJ_mono ht₀ ht ht.1)
  have hw_diff : DifferentiableOn ℝ w (Ioo t₀ T) :=
    fun t ht ↦ (hw_deriv t ht).differentiableAt.differentiableWithinAt
  have hw_ge : ∀ t ∈ Icc t₀ T, w t₀ ≤ w t := fun t ht ↦
    monotoneOn_of_deriv_nonneg (convex_Icc t₀ T) hw_cont (hint ▸ hw_diff)
      (hint ▸ fun s hs ↦ (hw_deriv s hs).deriv ▸ hJ_nonneg s (Ioo_subset_Icc_self hs)) ht₀ ht ht.1
  have hJ_deriv' : ∀ t ∈ Ioo t₀ T, c * w t ^ 2 ≤ deriv J t := fun t ht ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (hI₀.le.trans (hw_ge t (Ioo_subset_Icc_self ht))) (hwI t ht) 2) hc.le).trans (hJ_deriv t ht)
  have hJ_pos : ∀ t ∈ Ioo t₀ T, 0 < J t := fun t ht ↦ hJ₀.trans_lt
    (strictMonoOn_of_deriv_pos (convex_Icc t₀ T) hJ_cont (hint ▸ fun s hs ↦
      (mul_pos hc (pow_pos (hI₀.trans_le (hw_ge s (Ioo_subset_Icc_self hs))) 2)).trans_le
        (hJ_deriv' s hs)) ht₀ (Ioo_subset_Icc_self ht) ht.1)
  have hw_pos : ∀ t ∈ Ioo t₀ T, 0 < w t - w t₀ := fun t ht ↦ sub_pos.2
    (strictMonoOn_of_deriv_pos (convex_Icc t₀ T) hw_cont (hint ▸ fun s hs ↦
      (hw_deriv s hs).deriv ▸ hJ_pos s hs) ht₀ (Ioo_subset_Icc_self ht) ht.1)
  -- The energy `J² - (2 c / 3) w³` is nondecreasing.
  have hE : ∀ t ∈ Ioo t₀ T, 2 * c / 3 * (w t - w t₀) * (w t + w t₀ / 2) ^ 2 ≤ J t ^ 2 := by
    have hd : ∀ t ∈ Ioo t₀ T, HasDerivAt (fun t ↦ J t ^ 2 - 2 * c / 3 * w t ^ 3)
        (2 * J t * (deriv J t - c * w t ^ 2)) t := fun t ht ↦ by
      have hJ := ((hJ_diff t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
      convert (hJ.pow 2).sub (((hw_deriv t ht).pow 3).const_mul (2 * c / 3)) using 1
      ring
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t₀ T)
      (f := fun t ↦ J t ^ 2 - 2 * c / 3 * w t ^ 3) (by fun_prop)
      (hint ▸ fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
      (hint ▸ fun t ht ↦ (hd t ht).deriv ▸ mul_nonneg (mul_nonneg zero_le_two (hJ_pos t ht).le)
        (sub_nonneg.2 (hJ_deriv' t ht)))
    intro t ht
    have h := hmono ht₀ (Ioo_subset_Icc_self ht) ht.1.le
    have hf : (w t - w t₀) * (w t + w t₀ / 2) ^ 2 ≤ w t ^ 3 - w t₀ ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (w t₀)) (hw_pos t ht).le]
    nlinarith [sq_nonneg (J t₀), mul_le_mul_of_nonneg_left hf (show 0 ≤ 2 * c / 3 by positivity)]
  -- The clock `arctan z` with `z = √(2 (w - w (t₀)) / (3 w (t₀)))` runs at least at the rate `a`.
  obtain ⟨a, ha⟩ : ∃ a, a = √(c * w t₀) / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ by positivity
  have ha2 : (2 * a) ^ 2 = c * w t₀ := by
    rw [ha, mul_div_cancel₀ _ two_ne_zero, sq_sqrt (by positivity)]
  let z : ℝ → ℝ := fun t ↦ √(2 * (w t - w t₀) / (3 * w t₀))
  have hz_arg : ∀ t ∈ Ioo t₀ T, 0 < 2 * (w t - w t₀) / (3 * w t₀) :=
    fun t ht ↦ by have := hw_pos t ht; positivity
  have hd : ∀ t ∈ Ioo t₀ T, HasDerivAt (fun s ↦ arctan (z s))
      (1 / (1 + z t ^ 2) * (2 * J t / (3 * w t₀) / (2 * z t))) t := fun t ht ↦
    (((((hw_deriv t ht).sub_const (w t₀)).const_mul 2).div_const (3 * w t₀)).sqrt
      (hz_arg t ht).ne').arctan
  have hclock := (convex_Icc t₀ T).mul_sub_le_image_sub_of_le_deriv (C := a)
    (f := fun s ↦ arctan (z s)) (continuous_arctan.comp_continuousOn (f := z) (by fun_prop))
    (hint ▸ fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (hint ▸ fun t ht ↦ by
      have hz0 : 0 < z t := sqrt_pos.2 (hz_arg t ht)
      have hz2 : z t ^ 2 = 2 * (w t - w t₀) / (3 * w t₀) := sq_sqrt (hz_arg t ht).le
      have hweq : w t = w t₀ + 3 * w t₀ / 2 * z t ^ 2 := by
        have heq := (eq_div_iff (show 3 * w t₀ ≠ 0 by positivity)).1 hz2
        linarith
      have hJ : a * (1 + z t ^ 2) * (3 * w t₀ * z t) ≤ J t := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (hJ_pos t ht).le ((le_of_eq ?_).trans (hE t ht))
        rw [hweq]
        linear_combination (9 / 4 * w t₀ ^ 2 * z t ^ 2 * (1 + z t ^ 2) ^ 2) * ha2
      rw [(hd t ht).deriv, one_div_mul_eq_div, le_div_iff₀ (by positivity),
        le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
      linarith)
    t₀ ht₀ T (right_mem_Icc.2 hT.le) hT.le
  have hz₀ : arctan (z t₀) = 0 := by simp [z]
  have h : a * (T - t₀) < π / 2 := by
    simp only [hz₀, sub_zero] at hclock
    exact hclock.trans_lt (arctan_lt_pi_div_two (z T))
  rw [show √(c * w t₀) = 2 * a by rw [ha]; ring, ← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
  linarith

end PDE.Solution.Singularity.FiniteTime.QuadraticSystem
