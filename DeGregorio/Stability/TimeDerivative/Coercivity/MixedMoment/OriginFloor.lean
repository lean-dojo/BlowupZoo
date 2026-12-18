/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor.Checks
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor.Polynomials

/-!
# Certified origin comparison for the canonical weight

Six affine bounds for the exact spline denominator, together with the global
lower bound minus four, imply the origin weight comparison. On the first half
of the cutoff transition we use a rational lower bound for the smooth cutoff.
Every polynomial comparison covers a closed interval, including spline knots.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor

open Profiles Profiles.TimeMargin Profiles.GlobalReplay
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "D" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)
local notation "N" => singularKernel 10 (1 / 200) (1 / 250)

/-- The smooth cutoff retains at least three quarters up to `9/2`. -/
private theorem three_quarters_le_originCutoff {x : ℝ} (hx : x ≤ 9 / 2) :
    3 / 4 ≤ originCutoff x := by
  apply le_trans _ (antitone_originCutoff hx)
  rw [originCutoff_eq_logistic (by norm_num : (9 / 2 : ℝ) ∈ Ioo 4 6)]
  norm_num
  have he : 3 ≤ Real.exp (4 / 3 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 3 : ℝ)
    have hp : (4 / 3 : ℝ) ^ 4 ≤ Real.exp (1 / 3 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have hexp := Real.exp_natCast_mul 4 (1 / 3 : ℝ)
    norm_num at hexp
    rw [← hexp] at hp
    norm_num at hp
    linarith
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- The first factor receives the exact affine bound selected by the table. -/
private theorem origin_factor_on_panel (i : Fin 8000) (h : Panel i.val)
    {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hi : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    ((originRows (rowIndex i.val)).1 * x + (originRows (rowIndex i.val)).2 : ℝ) /
        1000 ≤ originProfileFactor f₀ (deriv f₀) x := by
  simpa only [originProfileFactor, Int.cast_ofNat, Int.cast_zero, zero_div, sub_zero] using
    affine_le_factor 5 0 _ _ (by norm_num) i h.1 hx hi

/-- On the cutoff transition the right factor also has checked affine controls. -/
private theorem right_factor_on_panel (i : Fin 8000) (h : Panel i.val) (hindex : 3200 ≤ i.val)
    {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hi : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    ((rightRows (rowIndex i.val)).1 * x + (rightRows (rowIndex i.val)).2 : ℝ) /
        1000 ≤ rightProfileFactor 10 f₀ (deriv f₀) x := by
  simpa only [rightProfileFactor, Int.cast_ofNat,
    show (8000 : ℝ) / 800 = 10 by norm_num] using
    affine_le_factor 3 8000 _ _ (by norm_num) i (h.2 hindex) hx hi

/-- A common lower bound is preserved by the canonical cutoff partition. -/
private theorem lower_le_combination {A x : ℝ}
    (h0 : A ≤ originProfileFactor f₀ (deriv f₀) x)
    (hL : A ≤ rightProfileFactor 10 f₀ (deriv f₀) x) : A ≤ D x := by
  have h := add_le_add
    (mul_le_mul_of_nonneg_left h0 (originCutoff_nonneg x))
    (mul_le_mul_of_nonneg_left hL (rightCutoff_nonneg x))
  rw [← add_mul, originCutoff_add_rightCutoff, one_mul] at h
  exact h

/-- The cutoff lower bound gives the sharper affine bound on `[4, 9/2]`. -/
private theorem transition_lower {x : ℝ} (hx : x ∈ Icc 4 (9 / 2))
    (h0 : (-400 * x - 1140) / 1000 ≤ originProfileFactor f₀ (deriv f₀) x)
    (hL : (500 * x - 5410) / 1000 ≤ rightProfileFactor 10 f₀ (deriv f₀) x) :
    (-175 * x - 4415 / 2) / 1000 ≤ D x := by
  have h := add_le_add
    (mul_le_mul_of_nonneg_left h0 (originCutoff_nonneg x))
    (mul_le_mul_of_nonneg_left hL (rightCutoff_nonneg x))
  have hgap : 0 ≤ (-400 * x - 1140) / 1000 - (500 * x - 5410) / 1000 := by
    linarith [hx.2]
  have hp := mul_nonneg (sub_nonneg.mpr (three_quarters_le_originCutoff hx.2)) hgap
  dsimp only [rightCutoff] at h
  change _ ≤ originCutoff x * originProfileFactor f₀ (deriv f₀) x +
    rightCutoff x * rightProfileFactor 10 f₀ (deriv f₀) x
  dsimp only [rightCutoff]
  nlinarith only [h, hp]

/-- A lower denominator bound and a numerator comparison imply the weight floor. -/
private theorem comparison_of_lower {A x : ℝ} (hx : x ∈ Ioo 0 10)
    (hd : A ≤ D x) (hn : comparisonPhi x * (-A) ≤ -N x) :
    comparisonPhi x ≤ weight x := by
  have hφ : 0 ≤ comparisonPhi x := by unfold comparisonPhi; positivity
  apply (mul_le_mul_iff_left₀ (neg_pos.mpr (profileCombination_exactSlopes_neg hx))).mp
  rw [TimeCoercivity.weight_mul_neg_denominator hx]
  have hp := mul_le_mul_of_nonneg_left hd hφ
  nlinarith only [hn, hp]

/-- The origin weight comparison holds on every certified panel left of six. -/
private theorem comparison_on_panel (i : Fin 8000) (hindex : i.val < 4800)
    {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    comparisonPhi x ≤ weight x := by
  have hcert : Panel i.val := all_panels ⟨i.val, hindex⟩
  have h0 := origin_factor_on_panel i hcert hx hpanel
  have hL := right_factor_on_panel i hcert
  have hl : (i.val : ℝ) / 800 ≤ x := hpanel.1
  have hr : x ≤ ((i.val : ℝ) + 1) / 800 := by
    simpa only [StrictKnotMesh.panelRight, referenceMesh, StrictKnotMesh.knot,
      Fin.val_succ, Nat.cast_add, Nat.cast_one] using hpanel.2
  have hregion (a b : ℕ) (ha : a ≤ i.val) (hb : i.val < b) :
      x ∈ Icc ((a : ℝ) / 800) ((b : ℝ) / 800) := by
    have ha' : (a : ℝ) ≤ i.val := by exact_mod_cast ha
    have hb' : (i.val : ℝ) + 1 ≤ b := by
      exact_mod_cast (show i.val + 1 ≤ b by omega)
    constructor <;> linarith
  have hleft {A : ℝ} (hx4 : x ≤ 4)
      (hA : A ≤ originProfileFactor f₀ (deriv f₀) x) : A ≤ D x := by
    simpa only [profileCombination, originCutoff_eq_one hx4,
      rightCutoff_eq_zero hx4, one_mul, zero_mul, add_zero] using hA
  by_cases h1 : i.val < 1600
  · have hI : x ∈ Icc 0 2 := by
      convert hregion 0 1600 (Nat.zero_le _) h1 using 1; norm_num
    norm_num [rowIndex, h1, originRows] at h0
    exact comparison_of_lower hx (hleft (by linarith [hI.2]) h0)
      (by simpa only [neg_mul] using numerator_origin hx (origin_800_nonneg hI))
  by_cases h2 : i.val < 2400
  · have hI : x ∈ Icc 2 3 := by
      convert hregion 1600 2400 (by omega) h2 using 1; norm_num
    norm_num [rowIndex, h1, h2, originRows] at h0
    exact comparison_of_lower hx (hleft (by linarith [hI.2]) h0)
      (by simpa only [neg_mul] using numerator_origin hx (origin_772_nonneg hI))
  by_cases h3 : i.val < 2800
  · have hI : x ∈ Icc 3 (7 / 2) := by
      convert hregion 2400 2800 (by omega) h3 using 1; norm_num
    norm_num [rowIndex, h1, h2, h3, originRows] at h0
    exact comparison_of_lower hx (hleft (by linarith [hI.2]) h0)
      (by simpa only [neg_mul] using numerator_origin hx (origin_734_nonneg hI))
  by_cases h4 : i.val < 3200
  · have hI : x ∈ Icc (7 / 2) 4 := by
      convert hregion 2800 3200 (by omega) h4 using 1; norm_num
    norm_num [rowIndex, h1, h2, h3, h4, originRows] at h0
    exact comparison_of_lower hx (hleft hI.2 h0)
      (by simpa only [neg_mul] using numerator_origin hx (origin_710_nonneg hI))
  have hL' := hL (by omega) hx hpanel
  by_cases h5 : i.val < 3600
  · have hI : x ∈ Icc 4 (9 / 2) := by
      convert hregion 3200 3600 (by omega) h5 using 1; norm_num
    norm_num [rowIndex, h1, h2, h3, h4, h5, originRows] at h0
    norm_num [rowIndex, h1, h2, h3, h4, h5, rightRows] at hL'
    have hd := transition_lower hI (by linarith only [h0]) (by linarith only [hL'])
    exact comparison_of_lower hx hd (by
      simpa only [sub_eq_add_neg] using numerator_affine hx (transition_nonneg hI))
  · have hI : x ∈ Icc (9 / 2) 6 := by
      convert hregion 3600 4800 (by omega) hindex using 1; norm_num
    norm_num [rowIndex, h1, h2, h3, h4, h5, originRows] at h0
    norm_num [rowIndex, h1, h2, h3, h4, h5, rightRows] at hL'
    have hd := lower_le_combination h0 hL'
    exact comparison_of_lower hx hd (by
      convert numerator_affine hx (middle_nonneg hI) using 1; ring)

/-- The origin comparison is certified for the exact canonical spline on `(0, 10)`. -/
theorem comparisonPhi_le_weight {x : ℝ} (hx : x ∈ Ioo 0 10) :
    comparisonPhi x ≤ weight x := by
  by_cases h6 : 6 ≤ x
  · apply comparison_of_lower hx (neg_four_le_profileCombination hx)
    convert numerator_affine hx (right_nonneg ⟨h6, hx.2.le⟩) using 1; norm_num
  · obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
      (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
        rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
        exact ⟨hx.1.le, hx.2.le⟩)
    have hil : (i.val : ℝ) / 800 ≤ x := hi.1
    have hindex : i.val < 4800 := by
      have : (i.val : ℝ) < 4800 := by linarith
      exact_mod_cast this
    exact comparison_on_panel i hindex hx hi

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor
