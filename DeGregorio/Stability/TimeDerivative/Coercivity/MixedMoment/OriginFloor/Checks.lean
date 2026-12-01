/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor.Controls
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor.Controls

/-!
# Certified affine lower controls near the origin

The complete comparison covers all 4800 panels. Each panel includes the
certified spline-slope uncertainty; the transition also checks the right factor.
`affineLowerPairCheck` decides `AffineLower` with natural-number arithmetic
(`affineLower_of_pair`), and CEGA checks each of the six regions of the table with its own row.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor

open Profiles.TimeMargin Profiles.GlobalReplay CAS.Numerics

/-- `AffineLower q center m b i` as natural comparisons, with `m` and `b` as pairs. -/
def affineLowerPairCheck (q center : ℕ) (m b : ℕ × ℕ) (i : ℕ) : Bool :=
  natAll 4 fun k ↦
    pairLe (pairSmul (q * denominator) (pairAdd (pairMul m (pairOfNat (3 * i + k)))
        (pairSmul 2400 b)))
      (pairSmul 1000 (factorLowerPair q center i k))

private theorem affineLower_of_pair (q center : ℕ) {m b : ℤ} {mp bp : ℕ × ℕ} (hm : pairValue mp = m)
    (hb : pairValue bp = b) {i : ℕ} (hi : i < 8000)
    (h : affineLowerPairCheck q center mp bp i = true) : AffineLower q center m b i := by
  intro k
  have hk := (pairLe_iff _ _).mp (natAll_spec h k.isLt)
  have he : pairValue (pairSmul (q * denominator) (pairAdd (pairMul mp (pairOfNat (3 * i + k.val)))
      (pairSmul 2400 bp))) = q * (m * (3 * (i : ℤ) + k.val) + 2400 * b) * (denominator : ℤ) := by
    simp only [pairValue_pairSmul, pairValue_pairAdd, pairValue_pairMul, pairValue_pairOfNat, hm,
      hb]
    push_cast
    ring
  rw [he, pairValue_pairSmul, pairValue_factorLowerPair q center hi] at hk
  exact hk

/-- One region of the table: the origin row `(m, b)` and, from `3200` on, the right row
`(mr, br)`, as pairs. -/
private def regionPairCheck (m b mr br : ℕ × ℕ) (i : ℕ) : Bool :=
  affineLowerPairCheck 5 0 m b i && (Nat.blt i 3200 || affineLowerPairCheck 3 8000 mr br i)

private theorem region_checked_0 :
    natAll 1600 (fun k ↦ regionPairCheck (0, 800) (0, 0) (0, 0) (0, 0) (0 + k)) = true := by
  cega [fast]

private theorem region_checked_1 :
    natAll 800 (fun k ↦ regionPairCheck (0, 772) (0, 0) (0, 0) (0, 0) (1600 + k)) = true := by
  cega [fast]

private theorem region_checked_2 :
    natAll 400 (fun k ↦ regionPairCheck (0, 734) (0, 0) (0, 0) (0, 0) (2400 + k)) = true := by
  cega [fast]

private theorem region_checked_3 :
    natAll 400 (fun k ↦ regionPairCheck (0, 710) (0, 0) (0, 0) (0, 0) (2800 + k)) = true := by
  cega [fast]

private theorem region_checked_4 :
    natAll 400 (fun k ↦ regionPairCheck (0, 400) (0, 1140) (500, 0) (0, 5410) (3200 + k)) =
      true := by
  cega [fast]

private theorem region_checked_5 :
    natAll 1200 (fun k ↦ regionPairCheck (0, 200) (0, 2250) (0, 200) (0, 2250) (3600 + k)) =
      true := by
  cega [fast]

/-- A checked region gives the panel predicate for its two rows. -/
private theorem panel_of_region {i : ℕ} (hi : i < 4800) {m b mr br : ℤ}
    {mp bp mrp brp : ℕ × ℕ} (hm : pairValue mp = m) (hb : pairValue bp = b)
    (hmr : pairValue mrp = mr) (hbr : pairValue brp = br)
    (horigin : originRows (rowIndex i) = (m, b)) (hright : rightRows (rowIndex i) = (mr, br))
    (h : regionPairCheck mp bp mrp brp i = true) : Panel i := by
  simp only [regionPairCheck, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  rw [Panel, horigin, hright]
  refine ⟨affineLower_of_pair 5 0 hm hb (by omega) h.1, fun hle ↦ ?_⟩
  exact affineLower_of_pair 3 8000 hmr hbr (by omega) (h.2.resolve_left (by omega))

/-- All 4800 panels to the left of six have certified lower controls. -/
theorem all_panels (i : Fin 4800) : Panel i.val := by
  have hi := i.isLt
  rcases (by omega : i.val < 1600 ∨ (1600 ≤ i.val ∧ i.val < 2400) ∨
      (2400 ≤ i.val ∧ i.val < 2800) ∨ (2800 ≤ i.val ∧ i.val < 3200) ∨
      (3200 ≤ i.val ∧ i.val < 3600) ∨ 3600 ≤ i.val) with h | h | h | h | h | h
  · have hr : rowIndex i.val = 0 := by rw [rowIndex, ite_eq_left h]
    exact panel_of_region (m := -800) (b := 0) (mr := 0) (br := 0) hi
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hr]; rfl) (by rw [hr]; rfl)
      (natAll_range_spec region_checked_0 (by omega) (by omega))
  · have hr : rowIndex i.val = 1 := by
      unfold rowIndex
      split_ifs <;> first | rfl | omega
    exact panel_of_region (m := -772) (b := 0) (mr := 0) (br := 0) hi
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hr]; rfl) (by rw [hr]; rfl)
      (natAll_range_spec region_checked_1 h.1 (by omega))
  · have hr : rowIndex i.val = 2 := by
      unfold rowIndex
      split_ifs <;> first | rfl | omega
    exact panel_of_region (m := -734) (b := 0) (mr := 0) (br := 0) hi
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hr]; rfl) (by rw [hr]; rfl)
      (natAll_range_spec region_checked_2 h.1 (by omega))
  · have hr : rowIndex i.val = 3 := by
      unfold rowIndex
      split_ifs <;> first | rfl | omega
    exact panel_of_region (m := -710) (b := 0) (mr := 0) (br := 0) hi
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hr]; rfl) (by rw [hr]; rfl)
      (natAll_range_spec region_checked_3 h.1 (by omega))
  · have hr : rowIndex i.val = 4 := by
      unfold rowIndex
      split_ifs <;> first | rfl | omega
    exact panel_of_region (m := -400) (b := -1140) (mr := 500) (br := -5410) hi
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hr]; rfl) (by rw [hr]; rfl)
      (natAll_range_spec region_checked_4 h.1 (by omega))
  · have hr : rowIndex i.val = 5 := by
      unfold rowIndex
      split_ifs <;> first | rfl | omega
    exact panel_of_region (m := -200) (b := -2250) (mr := -200) (br := -2250) hi
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hr]; rfl) (by rw [hr]; rfl)
      (natAll_range_spec region_checked_5 h (by omega))

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor
