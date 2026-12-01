/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.TransitionChecks
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.CurvatureChecks
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Quadrature
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Tail

/-! # Certified integration on the regular moment panels

The exact spline and cutoff bounds control the normalized denominator on each
paper panel. Midpoint quadrature with a proved second derivative bound then
controls the logarithmic density. The resulting integer numerator uses
a common denominator, so the remaining summation is exact rational arithmetic.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open Profiles Majorant MeasureTheory Set _root_.DeGregorio.LinearStability.VelocityMoments

/-- The canonical denominator obeys its checked bound on every regular panel. -/
private theorem normalizedDenominator_le_panel (i : Fin 7999) {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hp : x ∈ Icc ((i.val : ℝ) / 800) ((i.val + 1 : ℝ) / 800)) :
    normalizedDenominator x ≤ (denominatorNumerator i.val : ℝ) / 1000000000000 := by
  by_cases hi : 3200 ≤ i.val ∧ i.val < 4800
  · let j : Fin 1600 := ⟨i.val - 3200, by omega⟩
    have hp' : x ∈ Icc (((3200 + j.val : ℕ) : ℝ) / 800)
        (((3201 + j.val : ℕ) : ℝ) / 800) := by
      have hl : 3200 + j.val = i.val := by dsimp [j]; omega
      have hr : 3201 + j.val = i.val + 1 := by dsimp [j]; omega
      simpa only [hl, hr, Nat.cast_add, Nat.cast_one] using hp
    have h := (all_transition_row_checks j).denominator_le j (transitionRow j.val) hx hp'
    simpa only [denominatorNumerator, ite_eq_left hi, j] using h
  · let j : Fin 8000 := ⟨i.val, by omega⟩
    have hp' : x ∈ Icc (referenceMesh.panelLeft j) (referenceMesh.panelRight j) := by
      change x ∈ Icc ((i.val : ℝ) / 800) (((i.val + 1 : ℕ) : ℝ) / 800)
      simpa only [Nat.cast_add, Nat.cast_one] using hp
    have h := ((all_control_checks j).denominator_bounds j (row j.val) hx hp').2
    simp only [denominatorNumerator, ite_eq_right hi, Int.cast_mul, Int.cast_ofNat]
    convert h using 1
    cas

/-- Every recorded denominator numerator is nonnegative. -/
private theorem denominatorNumerator_nonneg (i : Fin 7999) : 0 ≤ denominatorNumerator i.val := by
  have hm : (referenceMidpoint i : ℝ) ∈ Ioo 0 10 :=
    ⟨by exact_mod_cast (referenceMidpoint_mem i).1, by exact_mod_cast (referenceMidpoint_mem i).2⟩
  have hp : (referenceMidpoint i : ℝ) ∈
      Icc ((i.val : ℝ) / 800) ((i.val + 1 : ℝ) / 800) := by
    unfold referenceMidpoint
    push_cast
    constructor <;> linarith
  have h := normalizedDenominator_le_panel i hm hp
  have hpos := normalizedDenominator_pos hm
  have hnonneg : (0 : ℝ) ≤ denominatorNumerator i.val := by linarith only [h, hpos]
  exact_mod_cast hnonneg

/-- The origin or endpoint logarithmic density for the exact canonical weight. -/
def momentDensity (endpoint : Bool) (x : ℝ) : ℝ :=
  if endpoint then (gc 10 x + gL 10 x) ^ 2 / weight x
  else (gc 10 x + g0 x) ^ 2 / weight x

/-- The corresponding fixed logarithmic kernel after removing the profile factor. -/
def momentKernel (endpoint : Bool) (x : ℝ) : ℝ :=
  if endpoint then endpointKernel x else originKernel x

/-- The certified midpoint upper bound, in units of one millionth. -/
def kernelUpper (endpoint : Bool) (i : ℕ) : ℤ :=
  if endpoint then (kernelRow i).endpointUpper else (kernelRow i).originUpper

/-- The uniform second derivative budget assigned to a regular panel. -/
def curvatureBudget (endpoint : Bool) (i : ℕ) : ℤ :=
  if endpoint ∧ 7920 ≤ i then 500000 else 10000

/-- Both densities factor into the profile denominator and a fixed kernel. -/
private theorem momentDensity_eq {x : ℝ} (hx : x ∈ Ioo 0 10) (endpoint : Bool) :
    momentDensity endpoint x = normalizedDenominator x / Real.pi ^ 2 * momentKernel endpoint x := by
  cases endpoint
  · exact origin_density_eq hx
  · exact endpoint_density_eq hx

/-- Both regularized kernels are nonnegative on the support. -/
private theorem momentKernel_nonneg (endpoint : Bool) {x : ℝ} (hx : x ∈ Icc 0 10) :
    0 ≤ momentKernel endpoint x := by
  cases endpoint
  · exact originKernel_nonneg hx
  · exact endpointKernel_nonneg hx

/-- Both moment densities are integrable on the full open support. -/
private theorem integrable_momentDensity (endpoint : Bool) :
    IntegrableOn (momentDensity endpoint) (Ioo 0 10) := by
  cases endpoint
  · exact integrable_origin_density
  · exact integrable_endpoint_density

/-- The fixed kernels are continuous away from the logarithmic endpoints. -/
private theorem continuousOn_momentKernel (endpoint : Bool) {a b : ℝ} (ha : -10 < a) (hb : b < 10) :
    ContinuousOn (momentKernel endpoint) (Icc a b) := by
  intro x hx
  have hx' : x ∈ Ioo (-10) 10 := ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  cases endpoint
  · exact (contDiffAt_originKernel hx').continuousAt.continuousWithinAt
  · exact (contDiffAt_endpointKernel hx').continuousAt.continuousWithinAt

/-- A checked midpoint row and continuum curvature bound control a whole kernel integral. -/
private theorem integral_momentKernel_panel_le (endpoint : Bool) (i : Fin 7999)
    (hK : MidpointCheck i (kernelRow i.val)) :
    (∫ x in ((i.val : ℝ) / 800)..((i.val + 1 : ℝ) / 800), momentKernel endpoint x) ≤
      (1 / 800) * ((kernelUpper endpoint i.val : ℝ) / 1000000) +
        (curvatureBudget endpoint i.val : ℝ) / (24 * 800 ^ 3) := by
  have ha : (-10 : ℝ) < (i.val : ℝ) / 800 := by
    linarith only [Nat.cast_nonneg (α := ℝ) i.val]
  have hi : (i.val : ℝ) < 7999 := by exact_mod_cast i.isLt
  have hb : ((i.val : ℝ) + 1) / 800 < 10 := by linarith only [hi]
  have hab : (i.val : ℝ) / 800 < (i.val + 1 : ℝ) / 800 := by linarith
  have hm : (((i.val : ℝ) / 800 + (i.val + 1 : ℝ) / 800) / 2) = referenceMidpoint i := by
    unfold referenceMidpoint
    push_cast
    cas
  have hw : ((i.val + 1 : ℝ) / 800) - (i.val : ℝ) / 800 = 1 / 800 := by cas
  have hku := hK.bounds i (kernelRow i.val)
  cases endpoint
  · have h := integral_originKernel_le_midpoint hab ha hb
      (fun _ hx ↦ abs_originKernelSecond_le i hx)
    rw [hm, hw] at h
    have hmul := mul_le_mul_of_nonneg_left hku.1 (by norm_num : (0 : ℝ) ≤ 1 / 800)
    simp only [momentKernel, kernelUpper, curvatureBudget, Bool.false_eq_true,
      false_and, ite_false]
    linarith only [h, hmul]
  · have h := integral_endpointKernel_le_midpoint hab ha hb
      (fun _ hx ↦ abs_endpointKernelSecond_le i hx)
    rw [hm, hw] at h
    have hmul := mul_le_mul_of_nonneg_left hku.2 (by norm_num : (0 : ℝ) ≤ 1 / 800)
    by_cases hc : 7920 ≤ i.val
    · simp only [show ¬i.val < 7920 by omega, ite_false] at h
      simp only [momentKernel, kernelUpper, curvatureBudget, true_and, ite_true]
      simp only [hc, ite_true, Int.cast_ofNat]
      linarith only [h, hmul]
    · simp only [show i.val < 7920 by omega, ite_true] at h
      simp only [momentKernel, kernelUpper, curvatureBudget, true_and, ite_true]
      simp only [hc, ite_false, Int.cast_ofNat]
      linarith only [h, hmul]

/-- Every regular open paper panel lies inside the canonical support. -/
private theorem reference_panel_subset (i : Fin 7999) :
    Ioo ((i.val : ℝ) / 800) ((i.val + 1 : ℝ) / 800) ⊆ Ioo 0 10 := by
  intro x hx
  have hi : (i.val : ℝ) < 7999 := by exact_mod_cast i.isLt
  have hn : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  constructor <;> linarith only [hx.1, hx.2, hi, hn]

/-- The density is interval integrable on every subinterval of the support. -/
theorem intervalIntegrable_momentDensity (endpoint : Bool) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    IntervalIntegrable (momentDensity endpoint) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    ((integrable_momentDensity endpoint).mono_set
      (fun _ hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩))

/-- The checked profile bound controls the density throughout the open panel. -/
private theorem momentDensity_le_panel (endpoint : Bool) (i : Fin 7999) {x : ℝ}
    (hp : x ∈ Ioo ((i.val : ℝ) / 800) ((i.val + 1 : ℝ) / 800)) :
    momentDensity endpoint x ≤
      ((denominatorNumerator i.val : ℝ) / 3141592 ^ 2) * momentKernel endpoint x := by
  have hx := reference_panel_subset i hp
  have hS := normalizedDenominator_le_panel i hx ⟨hp.1.le, hp.2.le⟩
  have hN : (0 : ℝ) ≤ denominatorNumerator i.val := by
    exact_mod_cast denominatorNumerator_nonneg i
  have hπ : (3141592 / 1000000 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by
    convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.141592) Real.pi_gt_d6.le 2 using 1
    norm_num
  have h₁ := div_le_div_of_nonneg_right hS (sq_nonneg Real.pi)
  have h₂ := div_le_div_of_nonneg_left
    (div_nonneg hN (by norm_num : (0 : ℝ) ≤ 1000000000000))
    (by norm_num : (0 : ℝ) < (3141592 / 1000000) ^ 2) hπ
  rw [momentDensity_eq hx]
  apply mul_le_mul_of_nonneg_right _ (momentKernel_nonneg endpoint ⟨hx.1.le, hx.2.le⟩)
  convert h₁.trans h₂ using 1
  cas

/-- The exact integer numerator bounds the density integral on a whole panel. -/
theorem integral_momentDensity_panel_le (endpoint : Bool) (i : Fin 7999)
    (hK : MidpointCheck i (kernelRow i.val)) :
    (∫ x in ((i.val : ℝ) / 800)..((i.val + 1 : ℝ) / 800), momentDensity endpoint x) ≤
      (momentNumerator endpoint i.val : ℝ) / (307200000000 * 3141592 ^ 2) := by
  have hi : (i.val : ℝ) < 7999 := by exact_mod_cast i.isLt
  have hn : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have hab : (i.val : ℝ) / 800 ≤ (i.val + 1 : ℝ) / 800 := by linarith
  have ha : (-10 : ℝ) < (i.val : ℝ) / 800 := by linarith only [hn]
  have hb : ((i.val : ℝ) + 1) / 800 < 10 := by linarith only [hi]
  have hN : (0 : ℝ) ≤ denominatorNumerator i.val := by
    exact_mod_cast denominatorNumerator_nonneg i
  have hC : (0 : ℝ) ≤ (denominatorNumerator i.val : ℝ) / 3141592 ^ 2 := by positivity
  have hkg := ((continuousOn_momentKernel endpoint ha hb).integrableOn_Icc (μ := volume)).mono_set
    Ioo_subset_Icc_self
  have hint := setIntegral_mono_on
    ((integrable_momentDensity endpoint).mono_set (reference_panel_subset i))
    (hkg.const_mul ((denominatorNumerator i.val : ℝ) / 3141592 ^ 2))
    measurableSet_Ioo (fun _ hx ↦ momentDensity_le_panel endpoint i hx)
  rw [integral_const_mul] at hint
  have hint' :
      (∫ x in ((i.val : ℝ) / 800)..((i.val + 1 : ℝ) / 800), momentDensity endpoint x) ≤
        ((denominatorNumerator i.val : ℝ) / 3141592 ^ 2) *
          ∫ x in ((i.val : ℝ) / 800)..((i.val + 1 : ℝ) / 800), momentKernel endpoint x := by
    simpa only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] using hint
  have hmul := mul_le_mul_of_nonneg_left (integral_momentKernel_panel_le endpoint i hK) hC
  refine (hint'.trans hmul).trans_eq ?_
  cases endpoint <;>
    simp only [momentNumerator, kernelUpper, curvatureBudget, Bool.false_eq_true,
      false_and, ite_false, true_and, Int.cast_mul, Int.cast_add,
      Int.cast_ofNat] <;>
    push_cast <;> cas

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
