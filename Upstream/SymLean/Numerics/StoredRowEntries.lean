/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.PackedSlots
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# A stored row read back: its width, and the entries that were packed

## Motivation

A program stores rows of signed integers as natural numbers (`biasedPack`) and reads a row of a
stored table with `slotLookup`. A kernel check then bounds the signed slots of the row that it
read. Two questions come back in every such check. Has the row that was read a bit past its
width? And is a signed slot the integer that was packed, when all that is known about the
integer is the bound of the slot that was read?

## The idea

`slotLookup` returns a slot, and a slot is below `2^w`. `biasedPack` stores an integer plus the
bias `2^(w-1)`, clamped to the slot `[0, 2^w - 1]`. An integer that does not fit is stored as
`0` or as `2^w - 1`, and its signed slot reads `-2^(w-1)` or `2^(w-1) - 1`. So a signed slot of
absolute value at most `m` with `m + 1 < 2^(w-1)` was not clamped: the integer fits, and the
signed slot is the integer.

## Main results

All hold for all widths, all counts, all rows and all bounds (scope: all).

* `CAS.Numerics.slotLookup_lt`: a row read with `slotLookup` is below `2^w`.
* `CAS.Numerics.fitsSlot_of_abs_signedSlot_biasedPack_le`: if the signed slot `k < n` of
  `biasedPack w n f` is at most `m` in absolute value and `m + 1 < slotBias w`, then `f k` fits
  the slot.
* `CAS.Numerics.signedSlot_biasedPack_of_abs_le`: under the same hypotheses the signed slot is
  `f k`.

## Relations

`slotLookup_eq`, `slot_lt`, `slot_packed_eq`, `encodeSlot`, `FitsSlot`, `signedSlot_biasedPack`
of `CAS/Numerics/PackedSlots.lean`. `signedSlot_biasedPack` takes the fit of the entry as a
hypothesis; here the fit comes from the stored slot. The residual certificates of the
nonuniqueness proof of Hou, Wang and Yang in BlowupZoo prove the case of slots of 160 bits with
a guard of 71 bits for their rows (`NavierStokes.Nonuniqueness.Determinant.signedSlot_resFamRow`,
`NavierStokes.Nonuniqueness.EvenResidual.signedSlot_evenFamRow`), and use the bound of
`slotLookup` in the size checks of their stored angular rows.

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

/-- **A row read with `slotLookup` is below `2^w`**, for every width, tree shape, table and
index: it has no bit past its width. -/
theorem slotLookup_lt (w leaf depth x i : ℕ) : slotLookup w leaf depth x i < 2 ^ w := by
  rw [slotLookup_eq]
  exact slot_lt _ _ _

/-- **A stored slot inside the range was not clamped.** For a positive width `w`, a slot
`k < n` and a bound `m` with `m + 1 < slotBias w`: if the signed slot `k` of `biasedPack w n f`
is at most `m` in absolute value, then the integer `f k` fits the slot. -/
theorem fitsSlot_of_abs_signedSlot_biasedPack_le {w n : ℕ} {f : ℕ → ℤ} {k : ℕ} {m : ℤ}
    (hw : 0 < w) (hk : k < n) (hm : m + 1 < slotBias w)
    (h : |signedSlot w k (biasedPack w n f)| ≤ m) : FitsSlot w (f k) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have hs : slot (v + 1) k (biasedPack (v + 1) n f) = encodeSlot (v + 1) (f k) := by
    rw [biasedPack, slot_packed_eq (fun j _ ↦ encodeSlot_lt (v + 1) _), ite_eq_left hk]
  have hp : (2 : ℕ) ^ (v + 1) = 2 * 2 ^ v := by ring
  have hpz : (2 : ℤ) ^ (v + 1) = 2 * ((2 ^ v : ℕ) : ℤ) := by push_cast; ring
  obtain ⟨h1, h2⟩ := abs_le.mp h
  -- After the unfolding, `h1` and `h2` bound the clamped slot
  -- `min (f k + 2 ^ v).toNat (2 * 2 ^ v - 1)` less the bias `2 ^ v` by `m` from both sides, and
  -- the goal is `0 ≤ f k + 2 ^ v ∧ f k + 2 ^ v < 2 * 2 ^ v`.
  unfold signedSlot at h1 h2
  rw [hs, slotBias_succ] at h1 h2
  unfold encodeSlot at h1 h2
  rw [slotMask_eq, slotBias_succ, hp] at h1 h2
  rw [slotBias_succ] at hm
  unfold FitsSlot
  rw [slotBias_succ, hpz]
  generalize (2 : ℕ) ^ v = B at h1 h2 hm ⊢
  generalize f k = c at h1 h2 ⊢
  omega

/-- **A stored slot inside the range is the integer that was packed.** For a positive width
`w`, a slot `k < n` and a bound `m` with `m + 1 < slotBias w`: if the signed slot `k` of
`biasedPack w n f` is at most `m` in absolute value, then it is `f k`. -/
theorem signedSlot_biasedPack_of_abs_le {w n : ℕ} {f : ℕ → ℤ} {k : ℕ} {m : ℤ} (hw : 0 < w)
    (hk : k < n) (hm : m + 1 < slotBias w) (h : |signedSlot w k (biasedPack w n f)| ≤ m) :
    signedSlot w k (biasedPack w n f) = f k :=
  signedSlot_biasedPack hk (fitsSlot_of_abs_signedSlot_biasedPack_le hw hk hm h)

end CAS.Numerics
