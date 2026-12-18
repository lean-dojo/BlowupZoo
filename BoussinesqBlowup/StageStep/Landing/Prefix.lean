/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Calculus.Deriv.Prod

public import BoussinesqBlowup.StageStep.Landing.Prefix.DressingBounds

/-!
# The reduced dressed prefix

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `contDiff_one_extend_Icc`: A `C^1` function on `[a, b]` extends to a `C^1` function on the line
  that stays within `μ` of its end values outside the interval.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer ReducedSystem

/-- The derivative of `δ tanh ((x - c) / δ)`. -/
private theorem contDiff_one_extend_Icc_aux_tanh (c δ : ℝ) (hδ : δ ≠ 0) (x : ℝ) :
    HasDerivAt (fun x ↦ δ * Real.tanh ((x - c) / δ)) (1 / Real.cosh ((x - c) / δ) ^ 2) x := by
  have h1 : HasDerivAt (fun x ↦ (x - c) / δ) (1 / δ) x :=
    ((hasDerivAt_id x).sub_const c).div_const δ
  have htanh : ∀ y : ℝ, HasDerivAt Real.tanh (1 / Real.cosh y ^ 2) y := by
    intro y
    have hc : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    have h := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) hc
    have hfun : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]
    refine h.congr_deriv ?_
    have hsq := Real.cosh_sq y
    field_simp
    nlinarith [hsq]
  have h := ((htanh _).comp x h1).const_mul δ
  refine h.congr_deriv ?_
  field_simp

/-- A `C^1` function on `[a, b]` extends to a `C^1` function on the line that stays within `μ` of
its end values outside the interval. -/
theorem contDiff_one_extend_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ EqOn g f (Icc a b) ∧
      (∀ s, s ≤ a → |g s - f a| ≤ μ) ∧ (∀ s, b ≤ s → |g s - f b| ≤ μ) := by
  have hU := uniqueDiffOn_Icc hab
  set f' : ℝ → ℝ := derivWithin f (Icc a b)
  have hf'c : ContinuousOn f' (Icc a b) := hf.continuousOn_derivWithin hU le_rfl
  have hfd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x := fun x hx ↦
    (hf.differentiableOn (by simp) x hx).hasDerivWithinAt
  have hfc : ContinuousOn f (Icc a b) := hf.continuousOn
  set K : ℝ := |f' a| + |f' b| + 1
  have hKpos : 0 < K := by positivity
  set δ : ℝ := μ / K with hδ
  have hδpos : 0 < δ := div_pos hμ hKpos
  have hδa : |f' a| * δ ≤ μ := by
    rw [hδ, mul_div_assoc', div_le_iff₀ hKpos]; nlinarith [abs_nonneg (f' a), abs_nonneg (f' b)]
  have hδb : |f' b| * δ ≤ μ := by
    rw [hδ, mul_div_assoc', div_le_iff₀ hKpos]; nlinarith [abs_nonneg (f' a), abs_nonneg (f' b)]
  set P : ℝ → ℝ := fun s ↦ (projIcc a b hab.le s : ℝ) with hP
  have hPc : Continuous P := continuous_subtypeVal.comp continuous_projIcc
  have hPmem : ∀ s, P s ∈ Icc a b := fun s ↦ (projIcc a b hab.le s).property
  have hPid : ∀ s ∈ Icc a b, P s = s := fun s hs ↦ by simp only [hP, projIcc_of_mem hab.le hs]
  have hPa : ∀ s, s ≤ a → P s = a := fun s hs ↦ by simp only [hP, projIcc_of_le_left hab.le hs]
  have hPb : ∀ s, b ≤ s → P s = b := fun s hs ↦ by simp only [hP, projIcc_of_right_le hab.le hs]
  set φ : ℝ → ℝ := fun s ↦ 1 / Real.cosh ((s - P s) / δ) ^ 2 with hφ
  have hφc : Continuous φ := by
    refine continuous_const.div
        ((Real.continuous_cosh.comp ((continuous_id.sub hPc).div_const δ)).pow 2) ?_
    intro s; exact pow_ne_zero 2 (Real.cosh_pos _).ne'
  set h : ℝ → ℝ := fun s ↦ f' (P s) * φ s with hh
  have hhc : Continuous h := (hf'c.comp_continuous hPc hPmem).mul hφc
  set g : ℝ → ℝ := fun s ↦ f a + ∫ x in a..s, h x
  have hgd : ∀ s, HasDerivAt g (h s) s := fun s ↦
    (intervalIntegral.integral_hasDerivAt_right (hhc.intervalIntegrable _ _)
      hhc.stronglyMeasurable.stronglyMeasurableAtFilter hhc.continuousAt).const_add (f a)
  have hderiv : deriv g = h := funext fun s ↦ (hgd s).deriv
  refine ⟨g, contDiff_one_iff_deriv.2 ⟨fun s ↦ (hgd s).differentiableAt,
      by rw [hderiv]; exact hhc⟩, ?_, ?_, ?_⟩
  · intro s hs
    have hhs : ∀ x ∈ Icc a s, h x = f' x := fun x hx ↦ by
      have hx' : x ∈ Icc a b := ⟨hx.1, hx.2.trans hs.2⟩
      simp only [hh, hφ, hPid x hx', sub_self, zero_div, Real.cosh_zero, one_pow, div_one, mul_one]
    have hI : ∫ x in a..s, h x = f s - f a := by
      rw [intervalIntegral.integral_congr fun x hx ↦ hhs x (by rwa [uIcc_of_le hs.1] at hx)]
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (by rw [uIcc_of_le hs.1]; exact hfc.mono (Icc_subset_Icc_right hs.2))
        (fun x hx ↦ ?_) ((hf'c.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
      rw [min_eq_left hs.1, max_eq_right hs.1] at hx
      have hxI : x ∈ Icc a b := ⟨hx.1.le, hx.2.le.trans hs.2⟩
      exact ((hfd x hxI).hasDerivAt (Icc_mem_nhds hx.1 (hx.2.trans_le hs.2))).hasDerivWithinAt
    change f a + ∫ x in a..s, h x = f s
    rw [hI]; ring
  · intro s hs
    have hhx : ∀ x ∈ uIcc a s, h x = f' a * (1 / Real.cosh ((x - a) / δ) ^ 2) := fun x hx ↦ by
      rw [uIcc_of_ge hs] at hx
      simp only [hh, hφ, hPa x hx.2]
    have hF := contDiff_one_extend_Icc_aux_tanh a δ hδpos.ne'
    have hI : ∫ x in a..s, h x = f' a * (δ * Real.tanh ((s - a) / δ)) := by
      rw [intervalIntegral.integral_congr hhx, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)]
      · simp
      · exact (continuous_const.div
            ((Real.continuous_cosh.comp ((continuous_id.sub continuous_const).div_const δ)).pow 2)
          fun x ↦ pow_ne_zero 2 (Real.cosh_pos _).ne').intervalIntegrable _ _
    have hval : g s - f a = f' a * (δ * Real.tanh ((s - a) / δ)) := by
      change f a + _ - f a = _; rw [hI]; ring
    rw [hval, abs_mul, abs_mul, abs_of_pos hδpos]
    have ht : |Real.tanh ((s - a) / δ)| ≤ 1 :=
      abs_le.2 ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
    calc |f' a| * (δ * |Real.tanh ((s - a) / δ)|) ≤ |f' a| * (δ * 1) := by gcongr
      _ = |f' a| * δ := by ring
      _ ≤ μ := hδa
  · intro s hs
    have hgb : g b = f b := by
      have hhs : ∀ x ∈ Icc a b, h x = f' x := fun x hx ↦ by
        simp only [hh, hφ, hPid x hx, sub_self, zero_div, Real.cosh_zero, one_pow, div_one, mul_one]
      have hI : ∫ x in a..b, h x = f b - f a := by
        rw [intervalIntegral.integral_congr fun x hx ↦ hhs x (by rwa [uIcc_of_le hab.le] at hx)]
        refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
            (by rw [uIcc_of_le hab.le]; exact hfc)
          (fun x hx ↦ ?_) (hf'c.intervalIntegrable_of_Icc hab.le)
        rw [min_eq_left hab.le, max_eq_right hab.le] at hx
        exact ((hfd x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
      change f a + ∫ x in a..b, h x = f b
      rw [hI]; ring
    have hhx : ∀ x ∈ uIcc b s, h x = f' b * (1 / Real.cosh ((x - b) / δ) ^ 2) := fun x hx ↦ by
      rw [uIcc_of_le hs] at hx
      simp only [hh, hφ, hPb x hx.1]
    have hF := contDiff_one_extend_Icc_aux_tanh b δ hδpos.ne'
    have hsplit : g s - g b = ∫ x in b..s, h x := by
      change (f a + ∫ x in a..s, h x) - (f a + ∫ x in a..b, h x) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hhc.intervalIntegrable a b)
          (hhc.intervalIntegrable b s)]
      ring
    have hI : ∫ x in b..s, h x = f' b * (δ * Real.tanh ((s - b) / δ)) := by
      rw [intervalIntegral.integral_congr hhx, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)]
      · simp
      · exact (continuous_const.div
            ((Real.continuous_cosh.comp ((continuous_id.sub continuous_const).div_const δ)).pow 2)
          fun x ↦ pow_ne_zero 2 (Real.cosh_pos _).ne').intervalIntegrable _ _
    have hval : g s - f b = f' b * (δ * Real.tanh ((s - b) / δ)) := by rw [← hgb, hsplit, hI]
    rw [hval, abs_mul, abs_mul, abs_of_pos hδpos]
    have ht : |Real.tanh ((s - b) / δ)| ≤ 1 :=
      abs_le.2 ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
    calc |f' b| * (δ * |Real.tanh ((s - b) / δ)|) ≤ |f' b| * (δ * 1) := by gcongr
      _ = |f' b| * δ := by ring
      _ ≤ μ := hδb

end Tower
end BoussinesqBlowup
