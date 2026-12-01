/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.GradientFourth

/-!
# What the tests of the fourth differences say about the stored integers

## Motivation

The certificate modules run `rowFourthBeta`, `rowFourthTheta` and `rowMixed` of
`Compensation/GradientFourth.lean` on the stored rows and get `true`. What does a passing test
say about the integers in the slots?

## The idea

A slot read through its block is the slot of the row (`chunkSlot_eq`), so `thetaAt` holds the
signed slot of the node `k - 2`, with the sign of the reflection beyond an end
(`thetaAtValue`). The biases of the slots cancel in each of the three tests, because the
weights of each stencil add up to zero. So a passing test bounds the same combination of the
signed slots.

## Main results

* `thetaAtValue`, `cast_thetaAt` (all rows, all indices `k`): the integer that `thetaAt`
  holds.
* `fourthDiffLe_spec`, `mixedDiffLe_spec` (all natural numbers): the two tests as
  inequalities between integers.
* `rowFourthBeta_spec`, `rowFourthTheta_spec`, `rowMixed_spec` (all rows of slots, all nodes
  `n ≤ P`, all six entries): passing tests bound the fourth differences across five rows and
  along a row, and the mixed differences on three rows, of the signed slots.

## Relations

The proofs use `cast_slotSigned` of `Compensation/GradientChecks.lean` and SymLean's
`chunkSlot_eq`, `slot_lt`, `natAll_spec`. `ExactCert/Strain/Fourth.lean` turns the three
specifications into bounds of the centred differences of the six entries at the nodes, and
`ExactCert/Strain/InnerPoints.lean` reads the rows of a cell with `cast_thetaAt`
(`abs_eval_sub_readValue_le`, `rowRead_le`).

## What stays open

Nothing here. The statements are about the integers in the slots.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics


/-! ### What the tests give -/

/-- The value that `thetaAt` holds: the signed slot of the node `k - 2`, and beyond an end the
signed slot of the reflected node with the sign of the reflection. -/
def thetaAtValue (P : ℕ) (s₀ s₁ : ℕ → Bool) (R : ℕ → ℕ) (e k : ℕ) : ℤ :=
  if k < 2 then cond (s₀ e) 1 (-1) * signedSlot 512 (2 - k) (R e)
  else if P + 2 < k then cond (s₁ e) 1 (-1) * signedSlot 512 (2 * P + 2 - k) (R e)
  else signedSlot 512 (k - 2) (R e)

-- The theorem below uses `cast_slotSigned`, whose statement has the power `2 ^ 512`; it is above
-- 256, the default limit up to which a power is evaluated.
set_option exponentiation.threshold 1024 in
/-- `thetaAt` holds `thetaAtValue`, with the bias, for every row and every index `k`. A slot
read through its block is the slot of the row (`chunkSlot_eq`), and the reflected slot holds the
opposite value (`cast_slotSigned`). -/
theorem cast_thetaAt (P : ℕ) (s₀ s₁ : ℕ → Bool) (R : ℕ → ℕ) (e k : ℕ) :
    ((thetaAt P s₀ s₁ R e k : ℕ) : ℤ) - slotBias 512 = thetaAtValue P s₀ s₁ R e k := by
  unfold thetaAt thetaAtValue
  -- three rewrites, one for each slot that `thetaAt` can read; the rest is the proof of
  -- `cast_thetaPrev`, with the `cond` on a literal reduced by `Bool.cond_true`, `cond_false`.
  rw [chunkSlot_eq (by norm_num : 0 < 32), chunkSlot_eq (by norm_num : 0 < 32),
    chunkSlot_eq (by norm_num : 0 < 32)]
  by_cases h : k < 2
  · rw [ite_eq_left h, show Nat.blt k 2 = true from Nat.blt_eq.mpr h, Bool.cond_true]
    exact cast_slotSigned _ (slot_lt _ _ _)
  · rw [ite_eq_right h, show Nat.blt k 2 = false from
      Bool.eq_false_iff.mpr fun hb ↦ h (Nat.blt_eq.mp hb), Bool.cond_false]
    by_cases h' : P + 2 < k
    · rw [ite_eq_left h', show Nat.blt (Nat.add P 2) k = true from Nat.blt_eq.mpr h',
        Bool.cond_true]
      exact cast_slotSigned _ (slot_lt _ _ _)
    · rw [ite_eq_right h', show Nat.blt (Nat.add P 2) k = false from
        Bool.eq_false_iff.mpr fun hb ↦ h' (Nat.blt_eq.mp hb), Bool.cond_false]
      rfl

/-- The test of a fourth difference of natural numbers: `|a₂ + c₂ + 6 m - 4 (a₁ + c₁)| ≤ H`.
The program compares the two sums of natural numbers, and the truncated differences add up to
the absolute value. -/
theorem fourthDiffLe_spec {H a₂ a₁ m c₁ c₂ : ℕ} (h : fourthDiffLe H a₂ a₁ m c₁ c₂ = true) :
    |(a₂ : ℤ) + c₂ + 6 * m - 4 * ((a₁ : ℤ) + c₁)| ≤ H := by
  -- the type of `h1` is `biasedAbs` unfolded; the check is by definitional unfolding.
  have h1 : (a₂ + c₂ + 6 * m - 4 * (a₁ + c₁)) + (4 * (a₁ + c₁) - (a₂ + c₂ + 6 * m)) ≤ H :=
    Nat.le_of_ble_eq_true h
  rw [abs_le]
  constructor <;> omega

/-- The test of a mixed difference of natural numbers:
`|(a₀ + c₀ - 2 m₀) + (a₂ + c₂ - 2 m₂) - 2 (a₁ + c₁ - 2 m₁)| ≤ H`. -/
theorem mixedDiffLe_spec {H a₀ a₁ a₂ m₀ m₁ m₂ c₀ c₁ c₂ : ℕ}
    (h : mixedDiffLe H a₀ a₁ a₂ m₀ m₁ m₂ c₀ c₁ c₂ = true) :
    |((a₀ : ℤ) + c₀ - 2 * m₀) + ((a₂ : ℤ) + c₂ - 2 * m₂) - 2 * ((a₁ : ℤ) + c₁ - 2 * m₁)| ≤
      H := by
  -- as in `fourthDiffLe_spec`, the type of `h1` is `biasedAbs` unfolded.
  have h1 : (a₀ + c₀ + (a₂ + c₂) + 4 * m₁ - 2 * (m₀ + m₂ + (a₁ + c₁))) +
      (2 * (m₀ + m₂ + (a₁ + c₁)) - (a₀ + c₀ + (a₂ + c₂) + 4 * m₁)) ≤ H :=
    Nat.le_of_ble_eq_true h
  rw [abs_le]
  constructor <;> omega

/-- **The fourth differences across five rows.** If `rowFourthBeta P H R₀ R₁ R₂ R₃ R₄` passes,
then at every node `n ≤ P` and for every entry `e` the fourth difference of the signed slots of
the five rows is at most `H e` in absolute value. The weights `1, -4, 6, -4, 1` add up to zero,
so the biases cancel. -/
theorem rowFourthBeta_spec {P : ℕ} {H : ℕ → ℕ} {R₀ R₁ R₂ R₃ R₄ : ℕ → ℕ}
    (h : rowFourthBeta P H R₀ R₁ R₂ R₃ R₄ = true) {n : ℕ} (hn : n ≤ P) (e : Fin 6) :
    |signedSlot 512 n (R₀ e) + signedSlot 512 n (R₄ e) + 6 * signedSlot 512 n (R₂ e) -
      4 * (signedSlot 512 n (R₁ e) + signedSlot 512 n (R₃ e))| ≤ H e := by
  have key := fourthDiffLe_spec (natAll_spec (natAll_spec h (Nat.lt_succ_of_le hn)) e.isLt)
  simp only [chunkSlot_eq (by norm_num : 0 < 32)] at key
  simp only [signedSlot]
  convert key using 2
  ring

/-- **The fourth differences along a row.** If `rowFourthTheta P H s₀ s₁ R` passes, then at
every node `n ≤ P` and for every entry `e` the fourth difference of the values `thetaAtValue` at
the indices `n, …, n + 4`, which are the nodes `n - 2, …, n + 2`, is at most `H e` in absolute
value. -/
theorem rowFourthTheta_spec {P : ℕ} {H : ℕ → ℕ} {s₀ s₁ : ℕ → Bool} {R : ℕ → ℕ}
    (h : rowFourthTheta P H s₀ s₁ R = true) {n : ℕ} (hn : n ≤ P) (e : Fin 6) :
    |thetaAtValue P s₀ s₁ R e n + thetaAtValue P s₀ s₁ R e (n + 4) +
        6 * thetaAtValue P s₀ s₁ R e (n + 2) -
      4 * (thetaAtValue P s₀ s₁ R e (n + 1) + thetaAtValue P s₀ s₁ R e (n + 3))| ≤ H e := by
  have h0 := natAll_spec (natAll_spec h (Nat.lt_succ_of_le hn)) e.isLt
  -- the test has the indices `Nat.add n k`; the stated type has `n + k`, by unfolding.
  have key : |((thetaAt P s₀ s₁ R e n : ℕ) : ℤ) + (thetaAt P s₀ s₁ R e (n + 4) : ℕ) +
        6 * (thetaAt P s₀ s₁ R e (n + 2) : ℕ) -
      4 * (((thetaAt P s₀ s₁ R e (n + 1) : ℕ) : ℤ) + (thetaAt P s₀ s₁ R e (n + 3) : ℕ))| ≤
      (H e : ℕ) := fourthDiffLe_spec h0
  rw [← cast_thetaAt, ← cast_thetaAt, ← cast_thetaAt, ← cast_thetaAt, ← cast_thetaAt]
  convert key using 2
  ring

/-- **The mixed differences on three rows.** If `rowMixed P H s₀ s₁ A J C` passes, then at every
node `n ≤ P` and for every entry `e` the second difference along the row, at the indices
`n + 1, n + 2, n + 3`, of the second difference across the rows `A`, `J`, `C` of the values
`thetaAtValue` is at most `H e` in absolute value. -/
theorem rowMixed_spec {P : ℕ} {H : ℕ → ℕ} {s₀ s₁ : ℕ → Bool} {A J C : ℕ → ℕ}
    (h : rowMixed P H s₀ s₁ A J C = true) {n : ℕ} (hn : n ≤ P) (e : Fin 6) :
    |(thetaAtValue P s₀ s₁ A e (n + 1) + thetaAtValue P s₀ s₁ C e (n + 1) -
          2 * thetaAtValue P s₀ s₁ J e (n + 1)) +
        (thetaAtValue P s₀ s₁ A e (n + 3) + thetaAtValue P s₀ s₁ C e (n + 3) -
          2 * thetaAtValue P s₀ s₁ J e (n + 3)) -
      2 * (thetaAtValue P s₀ s₁ A e (n + 2) + thetaAtValue P s₀ s₁ C e (n + 2) -
          2 * thetaAtValue P s₀ s₁ J e (n + 2))| ≤ H e := by
  have h0 := natAll_spec (natAll_spec h (Nat.lt_succ_of_le hn)) e.isLt
  have key : |(((thetaAt P s₀ s₁ A e (n + 1) : ℕ) : ℤ) + (thetaAt P s₀ s₁ C e (n + 1) : ℕ) -
          2 * (thetaAt P s₀ s₁ J e (n + 1) : ℕ)) +
        (((thetaAt P s₀ s₁ A e (n + 3) : ℕ) : ℤ) + (thetaAt P s₀ s₁ C e (n + 3) : ℕ) -
          2 * (thetaAt P s₀ s₁ J e (n + 3) : ℕ)) -
      2 * (((thetaAt P s₀ s₁ A e (n + 2) : ℕ) : ℤ) + (thetaAt P s₀ s₁ C e (n + 2) : ℕ) -
          2 * (thetaAt P s₀ s₁ J e (n + 2) : ℕ))| ≤ (H e : ℕ) := mixedDiffLe_spec h0
  rw [← cast_thetaAt, ← cast_thetaAt, ← cast_thetaAt, ← cast_thetaAt, ← cast_thetaAt,
    ← cast_thetaAt, ← cast_thetaAt, ← cast_thetaAt, ← cast_thetaAt]
  convert key using 2
  ring

end NavierStokes.SpectralProfile
