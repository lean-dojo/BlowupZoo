/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Approximation.Splines.HermiteFactorLowerBounds
public import DeGregorio.Certificates.WeightFloor.IntegerControls
public import DeGregorio.Profiles.EnergyWeights.Definitions
public import DeGregorio.Stability.TimeDerivative.Coercivity.Profile

/-!
# A stronger uniform canonical floor

The uniform denominator bound is used only to the left of six. To its right,
the affine endpoint bound retains the vanishing denominator. The numerator
comparisons have strictly positive Bernstein controls on both regions.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines

namespace DeGregorio.Profiles.TimeMargin

open GlobalReplay _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "D" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)

/-- Both exact denominator factors are bounded below by minus four. -/
private theorem neg_four_le_factors {x : ℝ} (hx : x ∈ Ioo 0 10) :
    -4 ≤ originProfileFactor f₀ (deriv f₀) x ∧
      -4 ≤ rightProfileFactor 10 f₀ (deriv f₀) x := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
      rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
      exact ⟨hx.1.le, hx.2.le⟩)
  have hfactor (q center : ℤ) (hq : 0 < q)
      (hc : ∀ k, -4 * (2400 * q * (denominator : ℤ)) ≤ integerFactorLower q center i k) :
      -4 ≤ f₀ x - (1 / q) * (x - (center : ℝ) / 800) * deriv f₀ x := by
    apply (referenceInput exactSlopes).le_factor_compactOddProfile_of_controls referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
      (1 / q) ((center : ℝ) / 800) (-4) i
      (by simpa only [referenceMesh_endpoints.2] using hx) hi
    intro k
    rw [referenceMesh_panel_width]
    exact neg_four_le_factorControl_of_integer q center hq i k (hc k)
  constructor
  · simpa only [originProfileFactor, Int.cast_ofNat, Int.cast_zero, zero_div, sub_zero] using
      hfactor 5 0 (by norm_num) (all_factor_lower_panels i).1
  · simpa only [rightProfileFactor, Int.cast_ofNat, show (8000 : ℝ) / 800 = 10 by norm_num]
      using hfactor 3 8000 (by norm_num) (all_factor_lower_panels i).2.1

/-- The smooth cutoff partition preserves the common lower bound. -/
theorem neg_four_le_profileCombination {x : ℝ} (hx : x ∈ Ioo 0 10) : -4 ≤ D x := by
  obtain ⟨h0, hL⟩ := neg_four_le_factors hx
  have h := add_le_add
    (mul_le_mul_of_nonneg_left h0 (originCutoff_nonneg x))
    (mul_le_mul_of_nonneg_left hL (rightCutoff_nonneg x))
  rw [← add_mul, originCutoff_add_rightCutoff, one_mul] at h
  exact h

/-- Certified affine lower control at the right endpoint. -/
private theorem endpoint_affine_le_control (i : Fin 8000) (hindex : 4800 ≤ i.val)
    (k : Fin 4) :
    (2 / 3) * (referenceMesh.panelLeft i + (k.val : ℝ) * (1 / 800) / 3) - 20 / 3 ≤
      factorControl (1 / 3) 10 exactSlopes i k := by
  have hn : -2 * (24000 - 3 * (i.val : ℝ) - k.val) * (denominator : ℝ) ≤
      (integerFactorLower 3 8000 i k : ℝ) := by
    have h := (Int.cast_le (R := ℝ)).mpr ((all_factor_lower_panels i).2.2.2 hindex k)
    simpa only [Int.cast_mul, Int.cast_neg, Int.cast_sub, Int.cast_ofNat,
      Int.cast_natCast] using h
  have hd : (0 : ℝ) < 2400 * 3 * denominator := by norm_num [denominator]
  have he :
      ((2 / 3) * ((i.val : ℝ) / 800 + k.val * (1 / 800) / 3) - 20 / 3) *
        (2400 * 3 * denominator) =
      -2 * (24000 - 3 * (i.val : ℝ) - k.val) * denominator := by
    cas
  have hc := (le_div_iff₀ hd).mpr (he ▸ hn)
  have ht := integerFactorLower_le_exact 3 8000 (by norm_num) i k
  simp only [Int.cast_ofNat, show (8000 : ℝ) / 800 = 10 by norm_num] at ht
  exact hc.trans ht

/-- Near the right endpoint the factor is at least two thirds of `x-10`. -/
private theorem endpoint_affine_le_right_factor {x : ℝ} (hx : x ∈ Ioo 6 10) :
    (2 / 3) * (x - 10) ≤ rightProfileFactor 10 f₀ (deriv f₀) x := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
      rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
      exact ⟨by linarith [hx.1], hx.2.le⟩)
  have hir : x ≤ ((i.val : ℝ) + 1) / 800 := by
    simpa only [StrictKnotMesh.panelRight, referenceMesh, StrictKnotMesh.knot,
      Fin.val_succ, Nat.cast_add, Nat.cast_one] using hi.2
  have hindex : 4800 ≤ i.val := by
    have : (4799 : ℝ) < i.val := by linarith [hx.1]
    have : 4799 < i.val := by exact_mod_cast this
    omega
  have hh := (referenceInput exactSlopes).affine_le_factor_compactOddProfile_of_controls
    referenceMesh referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
    (1 / 3) 10 (2 / 3) (-(20 / 3)) i (by simpa only [referenceMesh_endpoints.2] using
      (show x ∈ Ioo 0 10 from ⟨by linarith [hx.1], hx.2⟩)) hi
    (fun k ↦ by
      rw [referenceMesh_panel_width]
      simpa only [sub_eq_add_neg, factorControl, referenceInput,
        EndpointReplay.sourceRoundedValues] using endpoint_affine_le_control i hindex k)
  change (2 / 3) * (x - 10) ≤ _
  have he : (2 / 3 : ℝ) * (x - 10) = (2 / 3) * x + -(20 / 3) := by cas
  rw [he]
  exact hh

/-- The cutoff equals the right factor on the right endpoint region. -/
private theorem endpoint_affine_le_profileCombination {x : ℝ} (hx : x ∈ Ioo 6 10) :
    (2 / 3) * (x - 10) ≤ D x := by
  simpa only [profileCombination, originCutoff_eq_zero hx.1.le,
    rightCutoff_eq_one hx.1.le, zero_mul, one_mul, zero_add] using
      endpoint_affine_le_right_factor hx

end DeGregorio.Profiles.TimeMargin

namespace DeGregorio.Stability.TimeCoercivity

open Profiles Profiles.TimeMargin TimeDerivative.Coercivity
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "D" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)
local notation "N" => singularKernel 10 (1 / 200) (1 / 250)

/-- Multiplication by the positive denominator magnitude recovers the numerator. -/
theorem weight_mul_neg_denominator {x : ℝ} (hx : x ∈ Ioo 0 10) :
    weight x * (-D x) = -N x := by
  have hd := (profileCombination_exactSlopes_neg hx).ne
  unfold weight energyWeight
  cas using hd

/-- The numerator dominates the piecewise lower bound for the denominator magnitude. -/
private theorem uniform_floor_le_numerator {x : ℝ} (hx : x ∈ Ioo 0 10) :
    (1 / 650 : ℝ) * (if x ≤ 6 then 4 else (2 / 3) * (10 - x)) ≤ -N x := by
  by_cases hleft : x ≤ 6
  · rw [ite_eq_left hleft, show (1 / 650 : ℝ) * 4 = 4 / 650 by norm_num]
    have hxRegion : x ∈ Ioc 0 6 := ⟨hx.1, hleft⟩
    have hxClosed : x ∈ Icc 0 6 := ⟨hx.1.le, hleft⟩
    have hpoly :
        0 ≤ 80 * x ^ 5 / 13 + 3 * x ^ 4 - 8000 * x ^ 3 / 13 - 500 * x ^ 2 + 100000 := by
      let z : ℝ := (x - 0) / 6
      have hz0 : 0 ≤ z := by dsimp [z]; linarith [hxClosed.1]
      have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hxClosed.2]
      have he : 80 * x ^ 5/13 + 3 * x ^ 4 - 8000 * x ^ 3/13 - 500 * x ^ 2 + 100000 =
          100000 * z ^ 0 * (1 - z) ^ 5 +
            500000 * z ^ 1 * (1 - z) ^ 4 +
            982000 * z ^ 2 * (1 - z) ^ 3 +
            (10570000 / 13) * z ^ 3 * (1 - z) ^ 2 +
            (2392544 / 13) * z ^ 4 * (1 - z) ^ 1 +
            (10624 / 13) * z ^ 5 * (1 - z) ^ 0 := by
        dsimp [z]
        cas
      rw [he]
      positivity
    have hx0 := hxRegion.1
    have hp : 0 < 100 - x ^ 2 := by nlinarith [hxRegion.2]
    have hden : 0 < 1000 * x ^ 3 * (100 - x ^ 2) := by positivity
    have he : (-N x - 4 / 650) * (1000 * x ^ 3 * (100 - x ^ 2)) =
        80 * x ^ 5 / 13 + 3 * x ^ 4 - 8000 * x ^ 3 / 13 - 500 * x ^ 2 + 100000 := by
      unfold singularKernel
      simp only [zpow_neg]
      cas using And.intro hx0.ne' hp.ne'
    apply sub_nonneg.mp
    apply (mul_nonneg_iff_of_pos_right hden).mp
    rw [he]
    exact hpoly
  · rw [ite_eq_right hleft]
    have hxRegion : x ∈ Ioo 6 10 := ⟨lt_of_not_ge hleft, hx.2⟩
    have hxClosed : x ∈ Icc 6 10 := ⟨hxRegion.1.le, hx.2.le⟩
    have hpoly :
        0 ≤ -40 * x ^ 6 / 39 + 400 * x ^ 5 / 39 + 4117 * x ^ 4 / 39 -
          40000 * x ^ 3 / 39 - 500 * x ^ 2 + 100000 := by
      let z : ℝ := (x - 6) / 4
      have hz0 : 0 ≤ z := by dsimp [z]; linarith [hxClosed.1]
      have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith [hxClosed.2]
      have he : -40 * x ^ 6 / 39 + 400 * x ^ 5 / 39 + 4117 * x ^ 4 / 39 -
          40000 * x ^ 3 / 39 - 500 * x ^ 2 + 100000 =
          (379264 / 13) * z ^ 0 * (1 - z) ^ 6 +
            (1914048 / 13) * z ^ 1 * (1 - z) ^ 5 +
            (5140864 / 13) * z ^ 2 * (1 - z) ^ 4 +
            (2226560 / 3) * z ^ 3 * (1 - z) ^ 3 +
            (33251200 / 39) * z ^ 4 * (1 - z) ^ 2 +
            472000 * z ^ 5 * (1 - z) ^ 1 +
            80000 * z ^ 6 * (1 - z) ^ 0 := by
        dsimp [z]
        cas
      rw [he]
      positivity
    have hx0 : 0 < x := by linarith [hxRegion.1]
    have hp : 0 < 100 - x ^ 2 := by nlinarith [hxRegion.2]
    have hden : 0 < 1000 * x ^ 3 * (100 - x ^ 2) := by positivity
    have he : (-N x - (1 / 650) * ((2 / 3) * (10 - x))) *
        (1000 * x ^ 3 * (100 - x ^ 2)) =
        -40 * x ^ 6 / 39 + 400 * x ^ 5 / 39 + 4117 * x ^ 4 / 39 -
          40000 * x ^ 3 / 39 - 500 * x ^ 2 + 100000 := by
      unfold singularKernel
      simp only [zpow_neg]
      cas using And.intro hx0.ne' hp.ne'
    apply sub_nonneg.mp
    apply (mul_nonneg_iff_of_pos_right hden).mp
    rw [he]
    exact hpoly

/-- The exact canonical weight has the unconditional uniform floor `1/650`. -/
theorem one_div_650_le_weight {x : ℝ} (hx : x ∈ Ioo 0 10) :
    (1 / 650 : ℝ) ≤ weight x := by
  apply (mul_le_mul_iff_left₀ (neg_pos.mpr (profileCombination_exactSlopes_neg hx))).mp
  rw [weight_mul_neg_denominator hx]
  have hn := uniform_floor_le_numerator hx
  by_cases h : x ≤ 6
  · have hd := neg_four_le_profileCombination hx
    simp only [ite_eq_left h] at hn
    linarith
  · have hd := endpoint_affine_le_profileCombination ⟨lt_of_not_ge h, hx.2⟩
    simp only [ite_eq_right h] at hn
    linarith

end DeGregorio.Stability.TimeCoercivity
