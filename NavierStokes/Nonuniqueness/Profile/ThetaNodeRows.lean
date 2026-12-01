/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals
public import CAS.Numerics.PackedSlots

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The modes at the `θ` nodes of the residual rule in packed rows

At the `613` nodes `θ_n = n π / 1224` the stored table `trigTableWords612` gives `2 ^ 62` times
`cos (i θ_n)` and `sin (i θ_n)` at index `i n` modulo `2448`. For the last stage of the separable
evaluation, the values of one frequency `i` at all nodes form one packed row of `613` signed
slots of `352` bits (`thetaCosRow`, `thetaSinRow`); the rows `i < 302` are stored in one literal
each (`thetaCosLiteral`, `thetaSinLiteral`). Once the kernel has compared the stored rows with
their definition (`Certificates.ThetaNodeRows*`), slot `n` of row `i` is the stored table entry
(`signedSlot_thetaCosRow`, `signedSlot_thetaSinRow`), within `1` of `2 ^ 62 cos (i θ_n)` and
`2 ^ 62 sin (i θ_n)` (`pairedWordEntry_trigTable_sound_mul`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The biased cosine word of frequency `i` at the node `n`. -/
def thetaNodeCos (i n : ℕ) : ℕ := slot 64 (2 * (i * n % (4 * 612))) trigTableLiteral612

/-- The biased sine word of frequency `i` at the node `n`. -/
def thetaNodeSin (i n : ℕ) : ℕ := slot 64 (2 * (i * n % (4 * 612)) + 1) trigTableLiteral612

/-- The cosines of frequency `i` at the `613` nodes, rebiased to slots of `352` bits. -/
def thetaCosRow (i : ℕ) : ℕ :=
  packSlots 352 613 fun n ↦ Nat.add (thetaNodeCos i n) (Nat.sub (slotBias 352) (2 ^ 63))

/-- The sines of frequency `i` at the `613` nodes, rebiased to slots of `352` bits. -/
def thetaSinRow (i : ℕ) : ℕ :=
  packSlots 352 613 fun n ↦ Nat.add (thetaNodeSin i n) (Nat.sub (slotBias 352) (2 ^ 63))

/-- The cosine rows of the frequencies `i < 302`. -/
def thetaCosLiteral : ℕ := nat_literal% (packSlots (352 * 613) 302 thetaCosRow)

/-- The sine rows of the frequencies `i < 302`. -/
def thetaSinLiteral : ℕ := nat_literal% (packSlots (352 * 613) 302 thetaSinRow)

private theorem rebias_lt (x : ℕ) (hx : x < 2 ^ 64) :
    Nat.add x (Nat.sub (slotBias 352) (2 ^ 63)) < 2 ^ 352 := by
  have hb : slotBias 352 = 2 ^ 351 := slotBias_succ 351
  have h1 : (2 : ℕ) ^ 64 ≤ 2 ^ 351 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h3 : (2 : ℕ) ^ 63 ≤ 2 ^ 351 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h4 : (2 : ℕ) ^ 352 = 2 ^ 351 + 2 ^ 351 := by rw [pow_succ, mul_two]
  rw [hb, Nat.add_eq, Nat.sub_eq, h4]
  generalize (2 : ℕ) ^ 351 = P at h1 h3 ⊢
  generalize (2 : ℕ) ^ 64 = R at hx h1
  omega

private theorem signedSlot_rebias {f : ℕ → ℕ} (hf : ∀ n, f n < 2 ^ 64) {n : ℕ} (hn : n < 613) :
    signedSlot 352 n (packSlots 352 613 fun n ↦ Nat.add (f n) (Nat.sub (slotBias 352) (2 ^ 63))) =
      (f n : ℤ) - 2 ^ 63 := by
  rw [signedSlot, slot_packed_eq (fun k _ ↦ rebias_lt _ (hf k)) n, ite_eq_left hn]
  have hb : slotBias 352 = 2 ^ 351 := slotBias_succ 351
  have h3 : (2 : ℕ) ^ 63 ≤ 2 ^ 351 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [hb, Nat.add_eq, Nat.sub_eq]
  generalize (2 : ℕ) ^ 351 = P at h3 ⊢
  generalize hQ : (2 : ℕ) ^ 63 = Q at h3 ⊢
  have hQ' : ((2 : ℤ) ^ 63) = (Q : ℤ) := by rw [← hQ]; push_cast
  rw [hQ']
  push_cast [Nat.cast_sub h3]
  ring

/-- Slot `n` of a cosine row is the stored cosine entry of index `i n` modulo `2448`. -/
theorem signedSlot_thetaCosRow (i : ℕ) {n : ℕ} (hn : n < 613) :
    signedSlot 352 n (thetaCosRow i) = (pairedWordEntry trigTableWords612
      ⟨i * n % (4 * 612), Nat.lt_succ_of_lt (Nat.mod_lt _ (by norm_num))⟩).1 := by
  rw [thetaCosRow, signedSlot_rebias (f := thetaNodeCos i) (fun _ ↦ slot_lt 64 _ _) hn,
    pairedWordEntry_trigTableWords612, signedSlot, slotBias_succ 63]
  rfl

/-- Slot `n` of a sine row is the stored sine entry of index `i n` modulo `2448`. -/
theorem signedSlot_thetaSinRow (i : ℕ) {n : ℕ} (hn : n < 613) :
    signedSlot 352 n (thetaSinRow i) = (pairedWordEntry trigTableWords612
      ⟨i * n % (4 * 612), Nat.lt_succ_of_lt (Nat.mod_lt _ (by norm_num))⟩).2 := by
  rw [thetaSinRow, signedSlot_rebias (f := thetaNodeSin i) (fun _ ↦ slot_lt 64 _ _) hn,
    pairedWordEntry_trigTableWords612, signedSlot, slotBias_succ 63]
  rfl

end NavierStokes.SpectralProfile
