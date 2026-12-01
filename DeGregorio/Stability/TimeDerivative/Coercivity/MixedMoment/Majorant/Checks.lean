/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.ControlPairs
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.BoxRanges
public meta import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.BoxRanges

/-!
# Certified normalized spline and coefficient bounds

The panel comparisons bound the normalized spline. Address comparisons
place those bounds in 261 rational boxes; coefficient checks include
every denominator sign and the upper bound on each entire box. The panel and address
comparisons use natural-number arithmetic on the slot tables; the panel ranges and the first
180 boxes are checked in earlier modules.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

open CAS.Numerics

/-- All 8000 reference panels have certified normalized spline control bounds. -/
theorem all_control_checks (i : Fin 8000) : PanelCheck i.val (row i.val) :=
  controlCheck_of_pair i.isLt (controlPairCheck_of_lt i.isLt)

/-- The address and row comparisons linking an original panel to its group. -/
def BoxCoverCheck (i : ℕ) : Prop :=
  let j := boxAddress i
  let b := coefficientBox j
  j < coefficientBoxes.size ∧ b.first ≤ i ∧ i < b.last ∧
    (row i).profileUpper ≤ b.bounds.profileUpper ∧
    b.bounds.denominatorLower ≤ (row i).denominatorLower ∧
    (row i).denominatorUpper ≤ b.bounds.denominatorUpper

instance (i : ℕ) : Decidable (BoxCoverCheck i) := by
  unfold BoxCoverCheck
  infer_instance

/-- `BoxCoverCheck i` for the address `j`, as natural comparisons on the slot tables. -/
def boxCoverPairs (i j : ℕ) : Bool :=
  Nat.blt j 261 && Nat.ble (blockSlot 32 128 boxFirstBlocks j) i &&
    Nat.blt i (blockSlot 32 128 boxLastBlocks j) &&
    Nat.ble (blockSlot 32 128 profileUpperBlocks i) (blockSlot 32 128 boxProfileUpperBlocks j) &&
    Nat.ble (blockSlot 32 128 boxDenominatorLowerBlocks j)
      (blockSlot 32 128 denominatorLowerBlocks i) &&
    Nat.ble (blockSlot 32 128 denominatorUpperBlocks i)
      (blockSlot 32 128 boxDenominatorUpperBlocks j)

/-- `BoxCoverCheck i` as natural comparisons on the slot tables. -/
def boxCoverPairCheck (i : ℕ) : Bool := boxCoverPairs i (blockSlot 32 128 boxAddressBlocks i)

private theorem boxCoverCheck_of_pair {i : ℕ} (hi : i < 8000) (h : boxCoverPairCheck i = true) :
    BoxCoverCheck i := by
  simp only [boxCoverPairCheck, boxCoverPairs, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hj, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  have ha : boxAddress i = blockSlot 32 128 boxAddressBlocks i := by rw [boxAddress, ite_eq_left hi]
  have hb : coefficientBox (blockSlot 32 128 boxAddressBlocks i) =
      ⟨blockSlot 32 128 boxFirstBlocks (blockSlot 32 128 boxAddressBlocks i),
        blockSlot 32 128 boxLastBlocks (blockSlot 32 128 boxAddressBlocks i),
        ⟨blockSlot 32 128 boxProfileUpperBlocks (blockSlot 32 128 boxAddressBlocks i),
          blockSlot 32 128 boxDenominatorLowerBlocks (blockSlot 32 128 boxAddressBlocks i),
          blockSlot 32 128 boxDenominatorUpperBlocks (blockSlot 32 128 boxAddressBlocks i)⟩⟩ := by
    rw [coefficientBox, ite_eq_left hj]
  simp only [BoxCoverCheck, ha, hb, row_eq hi, coefficientBoxes_size]
  exact ⟨hj, h₁, h₂, by exact_mod_cast h₃, by exact_mod_cast h₄, by exact_mod_cast h₅⟩

private theorem covers_checked_0 : natAll 4000 (fun k ↦ boxCoverPairCheck (0 + k)) = true := by
  cega [fast]

private theorem covers_checked_1 :
    natAll 4000 (fun k ↦ boxCoverPairCheck (4000 + k)) = true := by
  cega [fast]

/-- Every panel is covered by its assigned coefficient box and bounds. -/
theorem all_box_cover_checks (i : Fin 8000) : BoxCoverCheck i.val := by
  apply boxCoverCheck_of_pair i.isLt
  rcases (by omega : i.val < 4000 ∨ 4000 ≤ i.val) with h | h
  · exact natAll_range_spec covers_checked_0 (by omega) (by omega)
  · exact natAll_range_spec covers_checked_1 h (by omega)

private theorem box_coefficients_checked_180 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (180 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_195 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (195 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_210 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (210 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_225 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (225 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_240 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (240 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_255 :
    natAll 6 (fun k ↦ boxCoefficientBoolCheck (255 + k)) = true := by
  cega [fast]

/-- Every box passes its coefficient check. -/
private theorem boxCoefficientBoolCheck_of_lt_261 {j : ℕ} (hhi : j < 261) :
    boxCoefficientBoolCheck j = true := by
  rcases (by omega : j < 180 ∨ (180 ≤ j ∧ j < 195) ∨ (195 ≤ j ∧ j < 210) ∨ (210 ≤ j ∧ j < 225) ∨
      (225 ≤ j ∧ j < 240) ∨ (240 ≤ j ∧ j < 255) ∨ 255 ≤ j) with h | h | h | h | h | h | h
  · exact boxCoefficientBoolCheck_of_lt_180 h
  · exact natAll_range_spec box_coefficients_checked_180 h.1 (by omega)
  · exact natAll_range_spec box_coefficients_checked_195 h.1 (by omega)
  · exact natAll_range_spec box_coefficients_checked_210 h.1 (by omega)
  · exact natAll_range_spec box_coefficients_checked_225 h.1 (by omega)
  · exact natAll_range_spec box_coefficients_checked_240 h.1 (by omega)
  · exact natAll_range_spec box_coefficients_checked_255 h (by omega)

/-- All adaptive boxes have positive denominators and satisfy the canonical budget. -/
theorem all_box_coefficient_checks (j : Fin coefficientBoxes.size) : BoxCoefficientCheck j.val := by
  have hj : j.val < 261 := coefficientBoxes_size ▸ j.isLt
  apply of_decide_eq_true
  change boxCoefficientBoolCheck j.val = true
  exact boxCoefficientBoolCheck_of_lt_261 hj

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant
