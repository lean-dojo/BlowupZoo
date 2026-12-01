/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.GradientPrograms
public import NavierStokes.Nonuniqueness.Profile.Compensation

/-!
# What the tests of the frame matrix of the velocity derivative give

## Motivation

Outside the ball, (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) is a lower bound of
the quadratic form of the frame matrix `G` of `∇Ū` alone. The estimate of Section 7.4 asks for
the form at the nodes of a grid and for bounds of the second derivatives of `G`, which the
closure of Section 7.3 at order two takes from second differences at the nodes. What do passing
tests on the slots of the rows say about the integers that the program computes?

## The idea

The six entries of a row of the mesh are packed in six numbers, one slot for each node, with
the bias `2^511`, and the six numbers side by side in one. A slot that is not the mask
`2^512 - 1` holds its entry, so the guard of a row makes the signed slots equal to the values of
`gradientPair`. The three tests are then statements about signed slots. Sylvester's criterion
for `E + T I` bounds the quadratic form of the six slots of a node from below by `-T`. The
tests of the second differences bound `|E₂ + E₀ - 2 E₁|` for three rows, and along a row for a
node and its two neighbours, where the neighbour of an end node is the reflected one with the
sign of the parity of the entry.

## Main results

* `packRow_entryPack`, `signedSlot_packRow` (all rows of pairs): the six rows of entries are
  the slots of the number `entryPack P x`, and with a passing guard the signed slot `n` of the
  row of the entry `e` is the value of `gradientPair (x n) e`.
* `rowLower_spec` (all rows of slots): a passing lower test gives
  `-T |w|² ≤ ∑ₑ weightₑ(w) Eₑ` at every node, for every `w`.
* `rowSecondBeta_spec`, `rowSecondTheta_spec` (all rows of slots): passing tests bound the
  second differences of the signed slots, with `thetaPrevValue`, `thetaNextValue` as the
  neighbours along a row.

## Relations

The tests `rowGuard`, `rowLower`, `rowSecondBeta`, `rowSecondTheta` and the programs
`gradientPair`, `entryRow` are in `Compensation/GradientPrograms.lean`. The proofs use SymLean's
`quadForm_nonneg_of_sylvester3SlotCheck`, `slot_packed_eq`, `natAll_spec` and `cast_biasedAbs`.
The certificate of the outer bound of (4.71) (`ExactCert/Strain/`) runs the tests on the node
variables of the residual certificate of the November profile.

## What stays open

Nothing here. The statements are about the integers of a program. What these integers are for
a profile is the business of the certificate that supplies the node variables.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics Finset

/-! ### The slots of a row -/

/-- The slot of a pair is the mask `2^512 - 1`, or it is below the mask and equal to
`p + 2^511 - q` with `q ≤ p + 2^511`. -/
theorem entrySlot_cases (a : ℕ × ℕ) :
    entrySlot a = slotMask 512 ∨
      (a.2 ≤ a.1 + slotBias 512 ∧ entrySlot a = a.1 + slotBias 512 - a.2 ∧
        entrySlot a < slotMask 512) := by
  unfold entrySlot
  rcases Bool.eq_false_or_eq_true (Nat.ble a.2 (Nat.add a.1 (slotBias 512))) with h1 | h1
  · rcases Bool.eq_false_or_eq_true
      (Nat.blt (Nat.sub (Nat.add a.1 (slotBias 512)) a.2) (slotMask 512)) with h2 | h2
    · right
      rw [h1, h2]
      exact ⟨Nat.le_of_ble_eq_true h1, rfl, Nat.blt_eq.mp h2⟩
    · left
      rw [h1, h2]
      rfl
  · left
    rw [h1]
    rfl

/-- Every slot of a pair is below `2^512`. -/
theorem entrySlot_lt (a : ℕ × ℕ) : entrySlot a < 2 ^ 512 := by
  have hm : slotMask 512 < 2 ^ 512 := by
    rw [slotMask_eq]
    exact Nat.sub_lt (by positivity) one_pos
  rcases entrySlot_cases a with h | ⟨-, -, h⟩
  · rw [h]
    exact hm
  · exact h.trans hm

/-- A slot below the mask holds the value of its pair, with the bias. -/
theorem cast_entrySlot {a : ℕ × ℕ} (h : entrySlot a < slotMask 512) :
    ((entrySlot a : ℕ) : ℤ) - slotBias 512 = pairValue a := by
  rcases entrySlot_cases a with h' | ⟨h1, h2, -⟩
  · exact absurd h (by rw [h']; exact lt_irrefl _)
  · rw [h2, Nat.cast_sub h1, pairValue]
    push_cast
    ring

/-- The rows of the six entries are the slots of the number that holds them side by side. -/
theorem packRow_entryPack (P : ℕ) (x : ℕ → ℕ → ℕ × ℕ) {e : ℕ} (he : e < 6) :
    packRow P (entryPack P x) e = entryRow P x e := by
  have hlt : ∀ k < 6, entryRow P x k < 2 ^ (512 * (P + 1)) := fun k _ ↦
    packSlots_lt fun n _ ↦ entrySlot_lt _
  have := slot_packed_eq (w := 512 * (P + 1)) (n := 6) (f := entryRow P x) hlt e
  rw [ite_eq_left he] at this
  exact this

/-- **The entries of a row from its stored number.** If the guard of the six rows of
`entryPack P x` passes, the signed slot `n ≤ P` of the row of the entry `e` is the value of
`gradientPair (x n) e`. -/
theorem signedSlot_packRow {P : ℕ} {x : ℕ → ℕ → ℕ × ℕ}
    (h : rowGuard P (packRow P (entryPack P x)) = true) {n : ℕ} (hn : n ≤ P) (e : Fin 6) :
    signedSlot 512 n (packRow P (entryPack P x) e) = pairValue (gradientPair (x n) e) := by
  have hn' : n < P + 1 := Nat.lt_succ_of_le hn
  have hg : slot 512 n (packRow P (entryPack P x) e) < slotMask 512 :=
    Nat.blt_eq.mp (natAll_spec (natAll_spec h e.isLt) hn')
  have hs : slot 512 n (entryRow P x e) = entrySlot (gradientPair (x n) e) := by
    have := slot_packed_eq (w := 512) (n := P + 1)
      (f := fun k ↦ entrySlot (gradientPair (x k) e)) (fun k _ ↦ entrySlot_lt _) n
    rw [ite_eq_left hn'] at this
    exact this
  rw [packRow_entryPack P x e.isLt, hs] at hg
  rw [signedSlot, packRow_entryPack P x e.isLt, hs]
  exact cast_entrySlot hg

/-! ### The lower test -/

/-- **The lower tests on a row.** If `rowLower P T R` passes, then at every node `n ≤ P` and
for every `w` the quadratic form of the symmetric matrix with the six signed slots `n` of the
rows `R e` as entries is at least `-T |w|²`. -/
theorem rowLower_spec {P T : ℕ} {R : ℕ → ℕ} (h : rowLower P T R = true) {n : ℕ} (hn : n ≤ P)
    (w : Fin 3 → ℝ) :
    -(T : ℝ) * ∑ i, w i ^ 2 ≤
      ∑ e : Fin 6, symmetricSixWeight w e * ((signedSlot 512 n (R e) : ℤ) : ℝ) := by
  have key := quadForm_nonneg_of_sylvester3SlotCheck (natAll_spec h (Nat.lt_succ_of_le hn)) w
  simp only [Fin.sum_univ_three, Fin.sum_univ_six, symmetricSixWeight, signedSlot,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val,
    Matrix.empty_val', Nat.add_eq, Nat.cast_add, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.isValue, Int.cast_sub, Int.cast_natCast] at key ⊢
  have e3 : ((3 : Fin 6) : ℕ) = 3 := rfl
  have e4 : ((4 : Fin 6) : ℕ) = 4 := rfl
  have e5 : ((5 : Fin 6) : ℕ) = 5 := rfl
  rw [e3, e4, e5, ← sub_nonneg]
  convert key using 1
  ring

/-! ### The second differences -/

/-- The test of a second difference of natural numbers: `|a + c - 2 m| ≤ H`. -/
theorem secondDiffLe_spec {H a m c : ℕ} (h : secondDiffLe H a m c = true) :
    |(a : ℤ) + c - 2 * m| ≤ H := by
  have h1 : biasedAbs (2 * m) (a + c) ≤ H := Nat.le_of_ble_eq_true h
  have h2 := cast_biasedAbs (2 * m) (a + c)
  push_cast at h2
  rw [← h2]
  exact_mod_cast h1

/-- **The second differences across three rows.** If `rowSecondBeta P H R₀ R₁ R₂` passes, then
at every node `n ≤ P` and for every entry `e` the second difference of the signed slots of the
three rows is at most `H e` in absolute value. -/
theorem rowSecondBeta_spec {P : ℕ} {H : ℕ → ℕ} {R₀ R₁ R₂ : ℕ → ℕ}
    (h : rowSecondBeta P H R₀ R₁ R₂ = true) {n : ℕ} (hn : n ≤ P) (e : Fin 6) :
    |signedSlot 512 n (R₂ e) + signedSlot 512 n (R₀ e) - 2 * signedSlot 512 n (R₁ e)| ≤
      H e := by
  have key := secondDiffLe_spec (natAll_spec (natAll_spec h (Nat.lt_succ_of_le hn)) e.isLt)
  simp only [signedSlot]
  convert key using 2
  ring

/-- The value of the neighbour below the node `n` of a row: the signed slot `n - 1`, and for
`n = 0` the signed slot `1` with the sign of the reflection. -/
def thetaPrevValue (s : ℕ → Bool) (R : ℕ → ℕ) (n e : ℕ) : ℤ :=
  if n = 0 then cond (s e) 1 (-1) * signedSlot 512 1 (R e) else signedSlot 512 (n - 1) (R e)

/-- The value of the neighbour above the node `n` of a row with the nodes `0, …, P`: the signed
slot `n + 1`, and for `n = P` the signed slot `P - 1` with the sign of the reflection. -/
def thetaNextValue (P : ℕ) (s : ℕ → Bool) (R : ℕ → ℕ) (n e : ℕ) : ℤ :=
  if n = P then cond (s e) 1 (-1) * signedSlot 512 (P - 1) (R e)
  else signedSlot 512 (n + 1) (R e)

-- The three theorems below meet the power `2 ^ 512`, in a statement or in a definition they
-- unfold; it is above 256, the default limit up to which a power is evaluated.
set_option exponentiation.threshold 1024 in
/-- The value of a slot or of its reflection, with the bias. -/
theorem cast_slotSigned (s : Bool) {a : ℕ} (ha : a < 2 ^ 512) :
    ((slotSigned s a : ℕ) : ℤ) - slotBias 512 = cond s 1 (-1) * ((a : ℤ) - slotBias 512) := by
  have hb : slotBias 512 = 2 ^ 511 := slotBias_succ 511
  have h2 : (2 : ℤ) ^ 512 = 2 * 2 ^ 511 := by
    rw [show (512 : ℕ) = 511 + 1 from rfl, pow_succ]
    ring
  cases s
  · have e : slotSigned false a = 2 ^ 512 - a := rfl
    rw [e, Nat.cast_sub ha.le, hb, Bool.cond_false, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      h2]
    generalize (2 : ℤ) ^ 511 = X
    ring
  · have e : slotSigned true a = a := rfl
    rw [e, Bool.cond_true, one_mul]

set_option exponentiation.threshold 1024 in
/-- The neighbour below a node holds `thetaPrevValue`, with the bias. -/
theorem cast_thetaPrev (s : ℕ → Bool) (R : ℕ → ℕ) (n e : ℕ) :
    ((thetaPrev s R n e : ℕ) : ℤ) - slotBias 512 = thetaPrevValue s R n e := by
  unfold thetaPrev thetaPrevValue
  by_cases h : n = 0
  · rw [ite_eq_left h, show Nat.beq n 0 = true from Nat.beq_eq_true_eq n 0 ▸ h]
    exact cast_slotSigned _ (slot_lt _ _ _)
  · rw [ite_eq_right h, show Nat.beq n 0 = false from Bool.eq_false_iff.mpr fun e' ↦
      h (Nat.eq_of_beq_eq_true e')]
    rfl

set_option exponentiation.threshold 1024 in
/-- The neighbour above a node holds `thetaNextValue`, with the bias. -/
theorem cast_thetaNext (P : ℕ) (s : ℕ → Bool) (R : ℕ → ℕ) (n e : ℕ) :
    ((thetaNext P s R n e : ℕ) : ℤ) - slotBias 512 = thetaNextValue P s R n e := by
  unfold thetaNext thetaNextValue
  by_cases h : n = P
  · rw [ite_eq_left h, show Nat.beq n P = true from Nat.beq_eq_true_eq n P ▸ h]
    exact cast_slotSigned _ (slot_lt _ _ _)
  · rw [ite_eq_right h, show Nat.beq n P = false from Bool.eq_false_iff.mpr fun e' ↦
      h (Nat.eq_of_beq_eq_true e')]
    rfl

/-- **The second differences along a row.** If `rowSecondTheta P H s₀ s₁ R` passes, then at
every node `n ≤ P` and for every entry `e` the second difference of the signed slot `n` and of
its two neighbours `thetaPrevValue`, `thetaNextValue` is at most `H e` in absolute value. -/
theorem rowSecondTheta_spec {P : ℕ} {H : ℕ → ℕ} {s₀ s₁ : ℕ → Bool} {R : ℕ → ℕ}
    (h : rowSecondTheta P H s₀ s₁ R = true) {n : ℕ} (hn : n ≤ P) (e : Fin 6) :
    |thetaNextValue P s₁ R n e + thetaPrevValue s₀ R n e - 2 * signedSlot 512 n (R e)| ≤
      H e := by
  have key := secondDiffLe_spec (natAll_spec (natAll_spec h (Nat.lt_succ_of_le hn)) e.isLt)
  rw [← cast_thetaNext, ← cast_thetaPrev, signedSlot]
  convert key using 2
  ring

end NavierStokes.SpectralProfile
