/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowSpec

/-!
# The size of a stored row: a guard and the sum of the absolute values

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) multiplies
vectors of scalars with stored rows of angular coefficients. The distance of such a product
from its exact value, in the sum of absolute values, is the distance of the scalars times the
sum of the absolute values of the stored row. How does the kernel bound that sum for a stored
row, with no theory of the numbers in it?

## The idea

A stored row is a natural number with a bias in every slot. `storedSizeCheck` tests two
things on it with a few operations on large numbers: every slot fits `g` bits (`zGuard`), and
the sum of the absolute values of the slots (`zAbsSum`) is at most a cap. The guard is what
makes the sum of `zAbsSum` the true one.

## Main results

All for every width `W`, number of slots `n`, guard `g`, cap and stored row (scope: all).

* `zFits_signedSlot`: the signed slots of any number fit their slots.
* `storedSizeCheck`: the test.
* `storedSizeCheck_spec`: a passed test gives `|signedSlot W q x| ≤ 2 ^ (g - 1)` for every slot
  and `∑ q < n, |signedSlot W q x| ≤ cap`.

## Relations

`zOfBiased`, `zOfBiased_eq_zPack` (`Exact/Transport/RowPrograms.lean`, `RowSpec.lean`);
SymLean's `zGuard`, `abs_le_of_zGuard`, `zAbsSum`, `zAbsSum_zPack`
(`CAS/Numerics/PackedSignedRows.lean`). The test is run on the stored angular rows in
`ExactCert/OperatorRows/`.

## What stays open

Nothing here. The module is general and is a candidate for SymLean together with `zOfBiased`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open Finset CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (zOfBiased zOfBiased_eq_zPack)

/-- The signed slots of any number fit their slots, for every positive width. -/
theorem zFits_signedSlot {W : ℕ} (hW : 0 < W) (n x : ℕ) :
    ZFits W n fun i ↦ signedSlot W i x := fun q _ ↦ by
  have hb : (slotBias W : ℤ) = 2 ^ (W - 1) := by
    obtain ⟨w, rfl⟩ : ∃ w, W = w + 1 := ⟨W - 1, by omega⟩
    rw [slotBias_succ, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat]
  have h1 : ((slot W q x : ℕ) : ℤ) < 2 ^ W := by exact_mod_cast slot_lt W q x
  have h0 : (0 : ℤ) ≤ ((slot W q x : ℕ) : ℤ) := Int.natCast_nonneg _
  have h2 : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  simp only [signedSlot]
  rw [hb]
  constructor <;> linarith

/-- The size test of a stored row `x` of `n` biased slots of width `W`: every slot fits the
guard `g`, and the sum of the absolute values of the slots is at most `cap`. -/
def storedSizeCheck (W n g cap x : ℕ) : Bool :=
  zGuard W n g (zOfBiased W n x) && Nat.ble (zAbsSum W n (zOfBiased W n x)) cap

/-- **A passed size test of a stored row**, for every width, length, guard and cap: every
signed slot is at most `2 ^ (g - 1)` in absolute value, and the sum of the absolute values of
the signed slots is at most the cap. -/
theorem storedSizeCheck_spec {W n g cap x : ℕ} (hx : x < 2 ^ (W * n)) (hg : 0 < g)
    (hgW : g < W) (hn : n * 2 ^ (g - 1) < 2 ^ W - 1)
    (h : storedSizeCheck W n g cap x = true) :
    (∀ q < n, |signedSlot W q x| ≤ 2 ^ (g - 1)) ∧
      ∑ q ∈ range n, |signedSlot W q x| ≤ (cap : ℤ) := by
  have hW : 0 < W := by omega
  unfold storedSizeCheck at h
  obtain ⟨hG, hS⟩ := Bool.and_eq_true_iff.mp h
  rw [zOfBiased_eq_zPack hW hx] at hG hS
  have hfit := zFits_signedSlot hW n x
  have hc : ∀ q < n, |signedSlot W q x| ≤ 2 ^ (g - 1) := fun q hq ↦
    abs_le_of_zGuard hfit hG hq
  refine ⟨hc, ?_⟩
  rw [← zAbsSum_zPack (g := g - 1) (by omega) hc hn]
  exact_mod_cast Nat.le_of_ble_eq_true hS

end NavierStokes.Nonuniqueness.Exact.InverseResidual
