/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor.Checks
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor.Polynomials

/-!
# Certified reflected comparison for the canonical weight

The exact lower spline controls and rational numerator comparisons imply the
reflected weight floor on the whole interval. The smooth cutoff is identically
the right cutoff beyond six; to its left the uniform denominator bound suffices.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor

open Profiles Profiles.TimeMargin Profiles.GlobalReplay
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "D" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)

/-- The checked integer inequality gives the exact affine lower control. -/
private theorem affine_le_control (i : Fin 8000) (hi : 4800 ≤ i.val) (k : Fin 4) :
    (slopeNumerator i.val : ℝ) / 100 *
        (referenceMesh.panelLeft i + (k.val : ℝ) * (1 / 800) / 3) -
      10 * ((slopeNumerator i.val : ℝ) / 100) ≤
        factorControl (1 / 3) 10 exactSlopes i k := by
  have hn := (Int.cast_le (R := ℝ)).mpr (all_panels i hi k)
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_sub, Int.cast_ofNat,
    Int.cast_natCast] at hn
  have hd : (0 : ℝ) < 2400 * 3 * denominator := by norm_num [denominator]
  have he :
      (((slopeNumerator i.val : ℝ) / 100 *
          (referenceMesh.panelLeft i + (k.val : ℝ) * (1 / 800) / 3) -
        10 * ((slopeNumerator i.val : ℝ) / 100)) * (2400 * 3 * denominator)) * 100 =
      -3 * (slopeNumerator i.val : ℝ) * (24000 - 3 * i.val - k.val) * denominator := by
    change (((slopeNumerator i.val : ℝ) / 100 *
        ((i.val : ℝ) / 800 + (k.val : ℝ) * (1 / 800) / 3) -
      10 * ((slopeNumerator i.val : ℝ) / 100)) * (2400 * 3 * denominator)) * 100 = _
    cas
  have hc := (le_div_iff₀ hd).mpr (show
      ((slopeNumerator i.val : ℝ) / 100 *
          (referenceMesh.panelLeft i + (k.val : ℝ) * (1 / 800) / 3) -
        10 * ((slopeNumerator i.val : ℝ) / 100)) * (2400 * 3 * denominator) ≤
      (integerFactorLower 3 8000 i.val k : ℝ) by linarith only [hn, he])
  have ht := integerFactorLower_le_exact 3 8000 (by norm_num) i k
  simp only [Int.cast_ofNat, show (8000 : ℝ) / 800 = 10 by norm_num] at ht
  exact hc.trans ht

/-- Closed-panel Bernstein assembly transfers the lower controls to the factor. -/
private theorem affine_le_factor (i : Fin 8000) (hi : 4800 ≤ i.val)
    {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (slopeNumerator i.val : ℝ) / 100 * (x - 10) ≤
      rightProfileFactor 10 f₀ (deriv f₀) x := by
  have hh := (referenceInput exactSlopes).affine_le_factor_compactOddProfile_of_controls
    referenceMesh referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
    (1 / 3) 10 ((slopeNumerator i.val : ℝ) / 100)
    (-(10 * ((slopeNumerator i.val : ℝ) / 100))) i
    (by simpa only [referenceMesh_endpoints.2] using hx) hpanel
    (fun k ↦ by
      rw [referenceMesh_panel_width]
      simpa only [sub_eq_add_neg, factorControl, referenceInput,
        EndpointReplay.sourceRoundedValues] using affine_le_control i hi k)
  change (slopeNumerator i.val : ℝ) / 100 * (x - 10) ≤ _
  have he : (slopeNumerator i.val : ℝ) / 100 * (x - 10) =
      (slopeNumerator i.val : ℝ) / 100 * x -
        10 * ((slopeNumerator i.val : ℝ) / 100) := by ring
  rw [he]
  exact hh

/-- The panel index selects a numerator polynomial valid at every point of the panel. -/
private theorem rightPolynomial_nonneg_on_panel (i : Fin 8000) (hi : 4800 ≤ i.val)
    {x : ℝ} (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    0 ≤ rightPolynomial ((slopeNumerator i.val : ℝ) / 100) x := by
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
  unfold slopeNumerator
  split_ifs with h0 h1 h2 h3
  · exact rightPolynomial_57_nonneg (by
      convert hregion 4800 5600 hi h0 using 1; norm_num)
  · exact rightPolynomial_55_nonneg (by
      convert hregion 5600 6400 (by omega) h1 using 1; norm_num)
  · exact rightPolynomial_53_nonneg (by
      convert hregion 6400 7200 (by omega) h2 using 1; norm_num)
  · exact rightPolynomial_49_nonneg (by
      convert hregion 7200 7600 (by omega) h3 using 1; norm_num)
  · exact rightPolynomial_47_nonneg (by
      convert hregion 7600 8000 (by omega) i.isLt using 1; norm_num)

/-- The reflected weight comparison is certified for the exact canonical spline. -/
theorem endpointPhi_le_weight {x : ℝ} (hx : x ∈ Ioo 0 10) :
    endpointPhi x ≤ weight x := by
  have hφ : 0 ≤ endpointPhi x := by unfold endpointPhi; positivity
  apply (mul_le_mul_iff_left₀ (neg_pos.mpr (profileCombination_exactSlopes_neg hx))).mp
  rw [TimeCoercivity.weight_mul_neg_denominator hx]
  by_cases hleft : x ≤ 6
  · have hd := neg_four_le_profileCombination hx
    have hn := numerator_left ⟨hx.1, hleft⟩
    nlinarith [mul_nonneg hφ (show 0 ≤ D x + 4 by linarith)]
  · obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
      (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
        rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
        exact ⟨hx.1.le, hx.2.le⟩)
    have hir : x ≤ ((i.val : ℝ) + 1) / 800 := by
      simpa only [StrictKnotMesh.panelRight, referenceMesh, StrictKnotMesh.knot,
        Fin.val_succ, Nat.cast_add, Nat.cast_one] using hi.2
    have hindex : 4800 ≤ i.val := by
      have h : (4799 : ℝ) < i.val := by linarith
      have : 4799 < i.val := by exact_mod_cast h
      omega
    have hd : (slopeNumerator i.val : ℝ) / 100 * (x - 10) ≤ D x := by
      simpa only [profileCombination, originCutoff_eq_zero (le_of_not_ge hleft),
        rightCutoff_eq_one (le_of_not_ge hleft), zero_mul, one_mul, zero_add] using
        affine_le_factor i hindex hx hi
    have hn := numerator_right hx (rightPolynomial_nonneg_on_panel i hindex hi)
    have hprod := mul_le_mul_of_nonneg_left hd hφ
    nlinarith only [hn, hprod]

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor
