/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import CAS.ExactTactic
import CAS.CEGA
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# An integral modulus for the singular logarithmic kernel

Translating a logarithmic kernel through a source panel does not admit a
uniform pointwise logarithm bound. Its integrated difference is finite.
Splitting at the equal-distance point gives an exact integral, and hence a
single modulus usable for every target cell and every bounded source density.
The bound below allows a displacement of half the paper mesh width.
-/

@[expose] public section

open MeasureTheory Set intervalIntegral

namespace DeGregorio.Certificates.Residual

/-- Translated logarithmic differences remain integrable across both singular points. -/
private theorem intervalIntegrable_log_translation (d a b : ℝ) :
    IntervalIntegrable (fun t ↦ |Real.log (t - d) - Real.log t|) volume a b := by
  have h : IntervalIntegrable (fun t ↦ Real.log (t - d)) volume a b := by
    simpa only [sub_add_cancel] using
      (intervalIntegrable_log' (a := a - d) (b := b - d)).comp_sub_right d
  exact (h.sub intervalIntegrable_log').abs

/-- The sign changes at the point equidistant from the two singularities. -/
private theorem log_translation_nonneg {d t : ℝ} (hd : 0 ≤ d) (ht : t ≤ d / 2)
    (ht0 : t ≠ 0) :
    0 ≤ Real.log (t - d) - Real.log t := by
  have ha : |t| ≤ |t - d| := by
    nlinarith [sq_abs t, sq_abs (t - d), abs_nonneg t, abs_nonneg (t - d)]
  have h := Real.log_le_log (abs_pos.mpr ht0) ha
  simpa only [Real.log_abs, sub_nonneg] using h

/-- On the other side of the equal-distance point the sign is reversed. -/
private theorem log_translation_nonpos {d t : ℝ} (hd : 0 ≤ d) (ht : d / 2 ≤ t)
    (htd : t ≠ d) :
    Real.log (t - d) - Real.log t ≤ 0 := by
  have ha : |t - d| ≤ |t| := by
    nlinarith [sq_abs t, sq_abs (t - d), abs_nonneg t, abs_nonneg (t - d)]
  have h := Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr htd)) ha
  simpa only [Real.log_abs, sub_nonpos] using h

/-- The primitive formula remains valid when either logarithmic singularity lies inside. -/
theorem integral_log_translation_signed (d a b : ℝ) :
    (∫ t in a..b, (Real.log (t - d) - Real.log t)) =
      (b - d) * Real.log (b - d) - (a - d) * Real.log (a - d) -
        b * Real.log b + a * Real.log a := by
  have h : IntervalIntegrable (fun t ↦ Real.log (t - d)) volume a b := by
    simpa only [sub_add_cancel] using
      (intervalIntegrable_log' (a := a - d) (b := b - d)).comp_sub_right d
  rw [intervalIntegral.integral_sub h intervalIntegrable_log',
    intervalIntegral.integral_comp_sub_right, integral_log, integral_log]
  cas

/-- An exact integral of the absolute kernel difference on the fixed enclosing interval. -/
private theorem integral_abs_log_translation_eq {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    (∫ t in (-20 : ℝ)..20, |Real.log (t - d) - Real.log t|) =
      -2 * d * Real.log (d / 2) +
        (20 + d) * Real.log (20 + d) - (20 - d) * Real.log (20 - d) := by
  have hl :
      (∫ t in (-20 : ℝ)..(d / 2), |Real.log (t - d) - Real.log t|) =
        ∫ t in (-20 : ℝ)..(d / 2), (Real.log (t - d) - Real.log t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne 0] with t ht htmem
    rw [uIoc_of_le (by linarith : (-20 : ℝ) ≤ d / 2)] at htmem
    exact abs_of_nonneg (log_translation_nonneg hd htmem.2 ht)
  have hr :
      (∫ t in (d / 2)..(20 : ℝ), |Real.log (t - d) - Real.log t|) =
        ∫ t in (d / 2)..(20 : ℝ), -(Real.log (t - d) - Real.log t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne d] with t ht htmem
    rw [uIoc_of_le (by linarith : d / 2 ≤ (20 : ℝ))] at htmem
    exact abs_of_nonpos (log_translation_nonpos hd htmem.1.le ht)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_translation d (-20) (d / 2))
    (intervalIntegrable_log_translation d (d / 2) 20), hl, hr,
    intervalIntegral.integral_neg, integral_log_translation_signed,
    integral_log_translation_signed]
  have hm : d / 2 - d = -(d / 2) := by cas
  have he : -20 - d = -(20 + d) := by cas
  rw [hm, he, Real.log_neg_eq_log, Real.log_neg_eq_log, Real.log_neg_eq_log]
  cas

/-- The kernel translation has a uniform integral bound at half a paper mesh width. -/
private theorem integral_abs_log_translation_le {d : ℝ} (hd : 0 ≤ d)
    (hsmall : d ≤ 1 / 1600) :
    (∫ t in (-20 : ℝ)..20, |Real.log (t - d) - Real.log t|) ≤ 1 / 64 := by
  have exp_lower (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) (-1)) :
      1 / 3200 ≤ Real.exp t := by cega
  have log_lower (t : ℝ) (ht : t ∈ Icc (1 / 3200 : ℝ) (1 / 3200)) :
      -81 / 10 ≤ Real.log t := by cega
  have hexp := exp_lower (-1) ⟨le_rfl, le_rfl⟩
  have hlog := log_lower (1 / 3200) ⟨le_rfl, le_rfl⟩
  have hm := Real.mul_log_strictAntiOn.antitoneOn
    (show d / 2 ∈ Icc (0 : ℝ) (Real.exp (-1)) by constructor <;> linarith)
    (show (1 / 3200 : ℝ) ∈ Icc (0 : ℝ) (Real.exp (-1)) from ⟨by norm_num, hexp⟩)
    (show d / 2 ≤ (1 / 3200 : ℝ) by linarith)
  have hmid : -2 * d * Real.log (d / 2) ≤ 81 / 8000 := by
    nlinarith
  have hderiv (t : ℝ) (ht : t ∈ Icc (19 : ℝ) 21) :
      HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log t + 1) t := by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    cas using ht0
  have hb (t : ℝ) (ht : t ∈ Icc (19 : ℝ) 21) :
      ‖deriv (fun y : ℝ ↦ y * Real.log y) t‖ ≤ 41 / 10 := by
    rw [(hderiv t ht).deriv, Real.norm_eq_abs]
    cega [enclose t in [19, 21]] (Real.log t + 1)
  have he := (convex_Icc (19 : ℝ) 21).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hderiv t ht).differentiableAt) hb
    (show 20 - d ∈ Icc (19 : ℝ) 21 by constructor <;> linarith)
    (show 20 + d ∈ Icc (19 : ℝ) 21 by constructor <;> linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ 20 + d - (20 - d))] at he
  rw [integral_abs_log_translation_eq hd (by linarith)]
  have he' := (le_abs_self _).trans he
  linarith

/-- The sharper modulus applies on the whole reflected source support for ordered targets. -/
private theorem integral_abs_log_sub_le_half_cell_ordered {x m : ℝ}
    (hm : m ∈ Icc (0 : ℝ) 10) (hmx : m ≤ x) (hxm : x - m ≤ 1 / 1600) :
    (∫ y in (-10 : ℝ)..10, |Real.log (x - y) - Real.log (m - y)|) ≤ 1 / 64 := by
  have heq (y : ℝ) :
      |Real.log (x - y) - Real.log (m - y)| =
        |Real.log ((y - m) - (x - m)) - Real.log (y - m)| := by
    rw [show (y - m) - (x - m) = -(x - y) by cas,
      show y - m = -(m - y) by cas, Real.log_neg_eq_log, Real.log_neg_eq_log]
  simp_rw [heq]
  rw [intervalIntegral.integral_comp_sub_right
    (f := fun t ↦ |Real.log (t - (x - m)) - Real.log t|)]
  calc
    _ ≤ ∫ t in (-20 : ℝ)..20, |Real.log (t - (x - m)) - Real.log t| :=
      intervalIntegral.integral_mono_interval
        (by linarith [hm.2]) (by linarith) (by linarith [hm.1])
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (intervalIntegrable_log_translation (x - m) (-20) 20)
    _ ≤ _ := integral_abs_log_translation_le (sub_nonneg.mpr hmx) hxm

/-- A single sharp integrated kernel bound covers every target cell in the positive support. -/
theorem integral_abs_log_sub_le_half_cell {x m : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 10) (hm : m ∈ Icc (0 : ℝ) 10)
    (hxm : |x - m| ≤ 1 / 1600) :
    (∫ y in (-10 : ℝ)..10, |Real.log (x - y) - Real.log (m - y)|) ≤ 1 / 64 := by
  rcases le_total m x with hmx | hmx
  · exact integral_abs_log_sub_le_half_cell_ordered hm hmx ((le_abs_self _).trans hxm)
  · simp_rw [abs_sub_comm (Real.log (x - _)) (Real.log (m - _))]
    apply integral_abs_log_sub_le_half_cell_ordered hx hmx
    rw [← abs_sub_comm] at hxm
    exact (le_abs_self _).trans hxm

end DeGregorio.Certificates.Residual
