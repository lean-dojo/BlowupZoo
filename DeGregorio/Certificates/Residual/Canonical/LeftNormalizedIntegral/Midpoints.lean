/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.OriginTransfer
public import DeGregorio.Certificates.Residual.Convolution.MidpointSquares.Weighted

/-!
# Candidate midpoint squares from the canonical table

The canonical residual enclosures include symmetric slope-error intervals.
Setting each error to zero encloses the candidate in the same interval.
Consequently the checked integer square table also bounds candidate squares;
no new convolution replay or discrete transfer loss is needed.
-/

@[expose] public section

open CAS.Numerics

open CAS.Continuum RationalInterval
open DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (candidateVelocity_sound candidateFirst_sound)

namespace DeGregorio.Certificates.Residual.Convolution

/-- Zero belongs to every symmetric error interval, including degenerate intervals. -/
private theorem zero_mem_symmetricErrorInterval {r : ℚ} (hr : 0 ≤ r) :
    (symmetricErrorInterval r hr).MemReal 0 :=
  symmetricErrorInterval_sound hr (by simpa using (Rat.cast_nonneg.mpr hr : (0 : ℝ) ≤ r))

/-- The canonical enclosure also contains the candidate, by taking all slope errors to be zero. -/
theorem residualInterval_candidate_sound (j : Fin 8000) :
    (residualInterval j).MemReal (candidatePanelResidual j (referenceMidpointQ j)) := by
  have ha := add_sound (add_sound normalizationInterval_sound (candidateFirst_sound j))
    (zero_mem_symmetricErrorInterval (by unfold slopeErrorQ; positivity : 0 ≤ 6 * slopeErrorQ))
  have hb := add_sound
    (add_sound (mul_sound normalizationInterval_sound (memReal_const (referenceMidpointQ j)))
      (candidateVelocity_sound j))
    (zero_mem_symmetricErrorInterval
      (r := 6 * slopeErrorQ * supportDistanceUpper (const (referenceMidpointQ j)))
      (mul_nonneg (by unfold slopeErrorQ; positivity) (le_max_left _ _)))
  have hp := add_sound (memReal_const (candidateCenteredCoefficients 0 j 0))
    (zero_mem_symmetricErrorInterval (by unfold slopeErrorQ; positivity : 0 ≤ slopeErrorQ / 400))
  have hq := add_sound (memReal_const (candidateCenteredCoefficients 1 j 0))
    (zero_mem_symmetricErrorInterval (by unfold slopeErrorQ; positivity : 0 ≤ 2 * slopeErrorQ))
  rw [← panelJet_midpoint 0 j] at hp
  rw [← panelJet_midpoint 1 j] at hq
  simp only [add_zero, Function.iterate_zero_apply, Function.iterate_one] at ha hb hp hq
  exact sub_sound (mul_sound ha hp) (mul_sound hb hq)

/-- A checked canonical square row bounds the candidate midpoint square as well. -/
private theorem squareCheck_candidate_sound (i : Fin 8000) (upper : ℕ)
    (h : squareCheck i.val upper = true) :
    candidatePanelResidual i (referenceMidpointQ i) ^ 2 ≤
      (upper : ℝ) / squareDenominator := by
  have hq : ((residualInterval i).powNat 2).hi ≤ (upper : ℚ) / squareDenominator := by
    simpa only [squareCheck, i.isLt, ↓reduceDIte, decide_eq_true_eq] using h
  have hr := (powNat_sound (residualInterval_candidate_sound i) 2).2.trans (Rat.cast_le.mpr hq)
  simpa only [Rat.cast_div, Rat.cast_natCast] using hr

/-- Every nonnegative rational reweighting of the stored table also bounds the candidate. -/
theorem candidate_midpoint_weighted_sum_le_of_checked (a : CoefficientTree 13)
    (hchecked : a.check squareCheck 0 = true) (w : ℕ → ℚ)
    (hw : ∀ i < 8000, 0 ≤ w i) :
    (∑ i : Fin 8000, (w i.val : ℝ) * candidatePanelResidual i (referenceMidpointQ i) ^ 2) ≤
      (a.sumMap (weightedSquare w) 0 : ℝ) / squareDenominator := by
  have hrow (i : Fin 8000) :
      (w i.val : ℝ) * candidatePanelResidual i (referenceMidpointQ i) ^ 2 ≤
        (weightedSquare w i.val (a.lookup i.val) : ℝ) /
          squareDenominator := by
    have hi : i.val < 2 ^ 13 := by omega
    have hrowcheck := a.check_sound squareCheck 0
      hchecked hi
    have hs := squareCheck_candidate_sound i (a.lookup i.val)
      (by simpa only [zero_add] using hrowcheck)
    have hc : (w i.val : ℝ) *
        (a.lookup i.val : ℝ) ≤
      (weightedSquare w i.val (a.lookup i.val) : ℝ) := by
      exact_mod_cast Nat.le_ceil (w i.val * a.lookup i.val)
    calc
      _ ≤ (w i.val : ℝ) *
          ((a.lookup i.val : ℝ) / squareDenominator) :=
        mul_le_mul_of_nonneg_left hs (Rat.cast_nonneg.mpr (hw i.val i.isLt))
      _ = ((w i.val : ℝ) *
          (a.lookup i.val : ℝ)) / squareDenominator := by
        rw [mul_div_assoc]
      _ ≤ _ := div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
  have hsum : (∑ i : Fin 8000,
      weightedSquare w i.val (a.lookup i.val)) ≤
      a.sumMap (weightedSquare w) 0 := by
    rw [a.sumMap_eq_sum_lookup,
      Fin.sum_univ_eq_sum_range
        (fun i ↦ weightedSquare w i (a.lookup i))]
    simp only [zero_add]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by norm_num : 8000 ≤ 2 ^ 13)) (by intros; exact Nat.zero_le _)
  have h : (∑ i : Fin 8000, (w i.val : ℝ) *
      candidatePanelResidual i (referenceMidpointQ i) ^ 2) ≤
      (a.sumMap (weightedSquare w) 0 : ℝ) /
        squareDenominator := by
    calc
      _ ≤ ∑ i : Fin 8000,
          (weightedSquare w i.val (a.lookup i.val) : ℝ) /
            squareDenominator := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : Fin 8000,
          weightedSquare w i.val (a.lookup i.val) : ℕ) /
            (squareDenominator : ℝ) := by
        simp only [Nat.cast_sum, Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hsum) (Nat.cast_nonneg _)
  exact h

/-- Reweighting the existing checked table controls the candidate's left midpoint sum. -/
private theorem candidate_left_midpoint_square_sum_le :
    (1 / 800 : ℝ) *
      (∑ i : Fin 8000, (leftMidpointWeight i.val : ℝ) *
        candidatePanelResidual i (referenceMidpointQ i) ^ 2) ≤
      739 / 10 ^ 12 := by
  have h := candidate_midpoint_weighted_sum_le_of_checked MidpointSquares.data
    MidpointSquares.data_checked leftMidpointWeight (fun i _ ↦ leftMidpointWeight_nonneg i)
  rw [MidpointSquares.left_weighted_integer_sum] at h
  norm_num [squareDenominator] at h ⊢
  linarith

/-- The left half of the weighted table is the ordinary midpoint sum of `F_c / x²`. -/
theorem candidate_normalized_left_midpoint_square_sum_le :
    (1 / 800 : ℝ) *
      (∑ i : Fin 4000,
        candidateLeftNormalizedResidual (referenceMidpointQ (i.castAdd 4000)) ^ 2) ≤
      739 / 10 ^ 12 := by
  have h := candidate_left_midpoint_square_sum_le
  rw [Fin.sum_univ_add (a := 4000) (b := 4000)] at h
  have hleft (i : Fin 4000) :
      (leftMidpointWeight (i.castAdd 4000).val : ℝ) *
          candidatePanelResidual (i.castAdd 4000) (referenceMidpointQ (i.castAdd 4000)) ^ 2 =
        candidateLeftNormalizedResidual (referenceMidpointQ (i.castAdd 4000)) ^ 2 := by
    rw [candidateLeftNormalizedResidual_eq_panel _
      (Set.Ioo_subset_Icc_self (referenceMidpoint_mem_panel _))]
    simp only [leftMidpointWeight, Fin.val_castAdd, i.isLt, ↓reduceIte, referenceMidpointQ,
      Rat.cast_pow, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_ofNat]
    have hi : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    cas using (show (2 : ℝ) * i.val + 1 ≠ 0 by positivity)
  have hright (i : Fin 4000) :
      (leftMidpointWeight (Fin.natAdd 4000 i).val : ℝ) *
        candidatePanelResidual (Fin.natAdd 4000 i) (referenceMidpointQ (Fin.natAdd 4000 i)) ^ 2 =
      0 := by
    simp [leftMidpointWeight]
  simpa only [hleft, hright, Finset.sum_const_zero, add_zero] using h

end DeGregorio.Certificates.Residual.Convolution
