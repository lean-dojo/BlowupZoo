/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.Assembly
public import NavierStokes.Nonuniqueness.Ball.NodeRows.Even
public import NavierStokes.Nonuniqueness.Ball.NodeRows.Odd

/-!
# The node rows of the two sectors for the assembly

`evenNodeRowE c p i` and `oddNodeRowE c p i` read the widened node row of component `c` at node
`i` of panel `p` through the chunk of the node (`nodeRowTwo`), and `0` outside `c < 2`, `p < 24`,
`i < 32`. Every slot is below `2 ^ 62` (`evenNodeRowE_slot_lt`), and for the stored modes it is
the rounded node value plus `2 ^ 61` (`evenNodeRowE_signedSlot`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Every width-210 digit of a node-row certificate is below `2^62`, including the zero returned on
failure and digits beyond its stored modes. -/
theorem slot_nodeRowCert_lt (row n a : ℕ) : slot 210 a (nodeRowCert row n) < 2 ^ 62 := by
  unfold nodeRowCert
  split_ifs with hg
  · unfold wideNodeRow
    have hlt : ∀ a < n, nodeFactor (slot 80 a row) < 2 ^ 210 := fun a _ ↦
      lt_of_le_of_lt (Nat.sub_le _ _) ((slot_lt 80 a row).trans (by norm_num))
    rw [slot_packed_eq hlt]
    split_ifs with ha
    · have hf := fitsSlot_of_signedGuardCheck (by norm_num) hg ha
      unfold FitsSlot signedSlot at hf
      rw [show slotBias 80 = 2 ^ 79 by rw [slotBias_eq]; norm_num,
        show slotBias 62 = 2 ^ 61 by rw [slotBias_eq]; norm_num] at hf
      unfold nodeFactor
      simp only [Nat.sub_eq]
      push_cast at hf
      omega
    · norm_num
  · simp [slot_eq]

/-- For a nonzero certificate and a stored mode, subtracting the widened bias `2^61` recovers the
original signed 80-bit node value. -/
theorem signedSlot_nodeRowCert {row n a : ℕ} (h : nodeRowCert row n ≠ 0) (ha : a < n) :
    (slot 210 a (nodeRowCert row n) : ℤ) - 2 ^ 61 = signedSlot 80 a row := by
  unfold nodeRowCert at h ⊢
  split_ifs at h ⊢ with hg
  · unfold wideNodeRow
    have hlt : ∀ a < n, nodeFactor (slot 80 a row) < 2 ^ 210 := fun a _ ↦
      lt_of_le_of_lt (Nat.sub_le _ _) ((slot_lt 80 a row).trans (by norm_num))
    rw [slot_packed_eq hlt, ite_eq_left ha]
    have hf := fitsSlot_of_signedGuardCheck (by norm_num) hg ha
    unfold FitsSlot signedSlot at hf
    unfold signedSlot
    rw [show slotBias 80 = 2 ^ 79 by rw [slotBias_eq]; norm_num,
      show slotBias 62 = 2 ^ 61 by rw [slotBias_eq]; norm_num] at hf
    rw [show slotBias 80 = 2 ^ 79 by rw [slotBias_eq]; norm_num]
    unfold nodeFactor
    simp only [Nat.sub_eq]
    push_cast at hf ⊢
    omega
  · exact absurd rfl h

/-- The widened node row of component `c` at node `i` of panel `p` of the even modes. -/
def evenNodeRowE (c p i : ℕ) : ℕ :=
  if c < 2 ∧ p < 24 ∧ i < 32 then nodeRowTwo 1257 (evenNodeRowsPanel p) c i else 0

/-- The widened node row of component `c` at node `i` of panel `p` of the odd modes. -/
def oddNodeRowE (c p i : ℕ) : ℕ :=
  if c < 2 ∧ p < 24 ∧ i < 32 then nodeRowTwo 1260 (oddNodeRowsPanel p) c i else 0

/-- For `c < 2`, `p < 24` and `i < 32`, the chunked even row is exactly the widening certificate of
the first 1257 stored radial values. -/
theorem evenNodeRowE_eq {c p i : ℕ} (hc : c < 2) (hp : p < 24) (hi : i < 32) :
    evenNodeRowE c p i = nodeRowCert (evenRadialNodeValue c p i % 2 ^ (80 * 1257)) 1257 := by
  unfold evenNodeRowE
  rw [ite_eq_left ⟨hc, hp, hi⟩, nodeRowTwo_eq _ _ hc, ← evenNodeRow_eq hc hp hi]
  rfl

/-- For `c < 2`, `p < 24` and `i < 32`, the chunked odd row is exactly the widening certificate of
the first 1260 stored radial values. -/
theorem oddNodeRowE_eq {c p i : ℕ} (hc : c < 2) (hp : p < 24) (hi : i < 32) :
    oddNodeRowE c p i = nodeRowCert (oddRadialNodeValue c p i % 2 ^ (80 * 1260)) 1260 := by
  unfold oddNodeRowE
  rw [ite_eq_left ⟨hc, hp, hi⟩, nodeRowTwo_eq _ _ hc, ← oddNodeRow_eq hc hp hi]
  rfl

/-- Every digit of the even row is below `2^62` for all natural indices; out-of-domain components or
nodes use the zero row. -/
theorem evenNodeRowE_slot_lt (c p i x : ℕ) : slot 210 x (evenNodeRowE c p i) < 2 ^ 62 := by
  by_cases h : c < 2 ∧ p < 24 ∧ i < 32
  · rw [evenNodeRowE_eq h.1 h.2.1 h.2.2]
    exact slot_nodeRowCert_lt _ _ _
  · unfold evenNodeRowE
    rw [ite_eq_right h]
    simp [slot_eq]

/-- Every digit of the odd row is below `2^62` for all natural indices; out-of-domain components or
nodes use the zero row. -/
theorem oddNodeRowE_slot_lt (c p i x : ℕ) : slot 210 x (oddNodeRowE c p i) < 2 ^ 62 := by
  by_cases h : c < 2 ∧ p < 24 ∧ i < 32
  · rw [oddNodeRowE_eq h.1 h.2.1 h.2.2]
    exact slot_nodeRowCert_lt _ _ _
  · unfold oddNodeRowE
    rw [ite_eq_right h]
    simp [slot_eq]

/-- Inside the two components and 24-by-32 node grid, subtracting `2^61` from a widened even mode
digit recovers its signed 80-bit radial value. -/
theorem evenNodeRowE_signedSlot {c p i a : ℕ} (hc : c < 2) (hp : p < 24) (hi : i < 32)
    (ha : a < 1257) :
    (slot 210 a (evenNodeRowE c p i) : ℤ) - 2 ^ 61 =
      signedSlot 80 a (evenRadialNodeValue c p i % 2 ^ (80 * 1257)) := by
  have hne : evenNodeRowE c p i ≠ 0 := by
    have := evenNodeRow_pos hc hp hi
    rw [evenNodeRowE_eq hc hp hi, ← evenNodeRow_eq hc hp hi]
    omega
  rw [evenNodeRowE_eq hc hp hi] at hne ⊢
  exact signedSlot_nodeRowCert hne ha

/-- Inside the two components and 24-by-32 node grid, subtracting `2^61` from a widened odd mode
digit recovers its signed 80-bit radial value. -/
theorem oddNodeRowE_signedSlot {c p i a : ℕ} (hc : c < 2) (hp : p < 24) (hi : i < 32)
    (ha : a < 1260) :
    (slot 210 a (oddNodeRowE c p i) : ℤ) - 2 ^ 61 =
      signedSlot 80 a (oddRadialNodeValue c p i % 2 ^ (80 * 1260)) := by
  have hne : oddNodeRowE c p i ≠ 0 := by
    have := oddNodeRow_pos hc hp hi
    rw [oddNodeRowE_eq hc hp hi, ← oddNodeRow_eq hc hp hi]
    omega
  rw [oddNodeRowE_eq hc hp hi] at hne ⊢
  exact signedSlot_nodeRowCert hne ha

end NavierStokes.Nonuniqueness.Ball
