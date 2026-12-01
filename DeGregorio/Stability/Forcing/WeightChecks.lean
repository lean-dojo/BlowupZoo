/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.NonlinearWeightBounds.Pairs
public meta import DeGregorio.Profiles.NonlinearWeightBounds.Pairs
public import CAS.Numerics.Tactic

/-!
# Natural-number checks of the forcing weight's affine factor bounds

`forcingPanelPairCheck i` evaluates the affine factor tests of the left panel `i` and the right
panel `4000 + i` on pairs of natural numbers (`controlsAbove_spec`). The tests pass for all
4000 indices, in eight ranges.
-/

@[expose] public section

namespace DeGregorio.Stability.Forcing.WeightBounds

open CAS.Numerics Profiles.NonlinearWeightBounds Profiles.GlobalReplay

/-- The four tests `f k ≤ m l_k` against the lower controls `l_k`. -/
def controlsAbove (m : ℕ) (f : ℕ → ℕ × ℕ) (L : LowerControls) : Bool :=
  pairLe (f 0) (pairSmul m L.l0) && pairLe (f 1) (pairSmul m L.l1) &&
    pairLe (f 2) (pairSmul m L.l2) && pairLe (f 3) (pairSmul m L.l3)

/-- A successful test bounds the integer lower controls from below. -/
theorem controlsAbove_spec {m : ℕ} {f : ℕ → ℕ × ℕ} {i c : ℕ} (hi : i < 8000) {a b d : ℤ}
    (h : controlsAbove m f (lowerControls a b d (hermitePairs i)
      (shiftedPairs (hermitePairs i) i c)) = true) {c' : ℤ} (hc : (c : ℤ) = c') (k : Fin 4) :
    pairValue (f k.val) ≤ m * differentialLower a b d c' i k := by
  subst hc
  obtain ⟨h0, h1, h2, h3⟩ := pairValue_lowerControls_le hi a b d c
  have hm : (0 : ℤ) ≤ m := by positivity
  simp only [controlsAbove, Bool.and_eq_true, pairLe_iff, pairValue_pairSmul] at h
  fin_cases k
  exacts [h.1.1.1.trans (mul_le_mul_of_nonneg_left h0 hm),
    h.1.1.2.trans (mul_le_mul_of_nonneg_left h1 hm), h.1.2.trans (mul_le_mul_of_nonneg_left h2 hm),
    h.2.trans (mul_le_mul_of_nonneg_left h3 hm)]

/-- The left bound `35 (3 i + k) denominator`. -/
def leftBound (i k : ℕ) : ℕ := Nat.mul (Nat.mul 35 (Nat.add (Nat.mul 3 i) k)) denominator

/-- The right bound `c (24000 - 3 i - k) denominator`, as a pair. -/
def rightBound (c i k : ℕ) : ℕ × ℕ :=
  (Nat.mul (Nat.mul c 24000) denominator, Nat.mul (Nat.mul c (Nat.add (Nat.mul 3 i) k)) denominator)

/-- The two left-panel tests of `LeftPanelCheck i` on pairs. -/
def forcingLeftPairCheck (i : ℕ) : Bool :=
  let H := hermitePairs i
  controlsAbove 12 (fun k ↦ pairOfNat (leftBound i k))
      (lowerControls (-5) 1 0 H (shiftedPairs H i 0)) &&
    controlsAbove 2 (fun k ↦ pairOfNat (leftBound i k))
      (lowerControls (-30) 8 0 H (shiftedPairs H i 5000))

/-- The two right-panel tests of `RightPanelCheck i` on pairs. -/
def forcingRightPairCheck (i : ℕ) : Bool :=
  let H := hermitePairs i
  controlsAbove 1 (rightBound 2 i) (lowerControls (-5) 1 0 H (shiftedPairs H i 0)) &&
    controlsAbove 5 (rightBound 6 i)
      (lowerControls (-3) 1 0 H (shiftedPairs H i 8000))

/-- The left tests of panel `i` and the right tests of panel `4000 + i`. -/
def forcingPanelPairCheck (i : ℕ) : Bool :=
  forcingLeftPairCheck i && forcingRightPairCheck (4000 + i)

/-- The indices `0` to `499` pass the forcing checks. -/
theorem forcing_panel_pairs_0 : natAll 500 (fun k ↦ forcingPanelPairCheck (0 + k)) = true := by
  cega [fast]

/-- The indices `500` to `999` pass the forcing checks. -/
theorem forcing_panel_pairs_1 : natAll 500 (fun k ↦ forcingPanelPairCheck (500 + k)) = true := by
  cega [fast]

/-- The indices `1000` to `1499` pass the forcing checks. -/
theorem forcing_panel_pairs_2 : natAll 500 (fun k ↦ forcingPanelPairCheck (1000 + k)) = true := by
  cega [fast]

/-- The indices `1500` to `1999` pass the forcing checks. -/
theorem forcing_panel_pairs_3 : natAll 500 (fun k ↦ forcingPanelPairCheck (1500 + k)) = true := by
  cega [fast]

/-- The indices `2000` to `2499` pass the forcing checks. -/
theorem forcing_panel_pairs_4 : natAll 500 (fun k ↦ forcingPanelPairCheck (2000 + k)) = true := by
  cega [fast]

/-- The indices `2500` to `2999` pass the forcing checks. -/
theorem forcing_panel_pairs_5 : natAll 500 (fun k ↦ forcingPanelPairCheck (2500 + k)) = true := by
  cega [fast]

/-- The indices `3000` to `3499` pass the forcing checks. -/
theorem forcing_panel_pairs_6 : natAll 500 (fun k ↦ forcingPanelPairCheck (3000 + k)) = true := by
  cega [fast]

/-- The indices `3500` to `3999` pass the forcing checks. -/
theorem forcing_panel_pairs_7 : natAll 500 (fun k ↦ forcingPanelPairCheck (3500 + k)) = true := by
  cega [fast]

end DeGregorio.Stability.Forcing.WeightBounds
