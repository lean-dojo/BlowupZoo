/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms

/-!
# The product of a packed matrix with a long integer column, in two limbs

## Motivation

The sums of (4.76) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) need the product of the
centre of the matrix `A` of (6.6) with the stored eigenvectors exactly. The centre is stored in
packed rows whose slots hold a product with numbers of about `50` bits, and the numerators of
the eigenvectors have `100`. How does the kernel form the exact product from the same rows?

## The idea

Cut every numerator `z` in two limbs, `z = hi · 2 ^ L + lo` with `0 ≤ lo < 2 ^ L` and
`|hi| ≤ 2 ^ L`. Each limb fits, so `∑ l, limb l • Arow l` is one packed row combination with
exact slots, and the two rows give the product: slot `k` of the high row times `2 ^ L` plus slot
`k` of the low row is `∑ l, z l · A k l`.

## Main results

All for arbitrary rows, widths and limb sizes (scope: all).

* `limb_add`: `limb L 1 z * 2 ^ L + limb L 0 z = z`.
* `natAbs_limb_le`: both limbs of `|z| ≤ 2 ^ (2 L)` are at most `2 ^ L` in absolute value.
* `signedSlot_limbRow`: the two limb rows hold the exact product.
* `natAbs_limbs_le`: a number read from two limb slots of `w` bits is at most `2 ^ (w + L)`.

## Relations

`signedSlot_productRow` (SymLean, `CAS/Numerics/LowRankLDL.lean`) is the packed row combination
with its slot bound; the product check of the certificate of (4.74) uses it with rounded
columns (`frobenius_le_of_productChecks`), which is not exact. The programs are `limb`,
`limbRow` (`Capture/SumPrograms.lean`). `ExactCert/Capture/` uses the rows for the products of
the centre with the eigenvectors.

## What stays open

Two limbs. A column longer than twice the room of a slot needs more; the proof is the same.
-/

@[expose] public section

open Finset CAS.Numerics

namespace NavierStokes.Nonuniqueness.Exact.Ball.Capture

/-- An integer is its high limb times `2 ^ L` plus its low limb. -/
theorem limb_add (L : ℕ) (z : ℤ) : limb L 1 z * 2 ^ L + limb L 0 z = z := by
  have h : ((2 ^ L : ℕ) : ℤ) = 2 ^ L := by push_cast; rfl
  change z / ((2 ^ L : ℕ) : ℤ) * 2 ^ L + z % ((2 ^ L : ℕ) : ℤ) = z
  rw [h]
  exact Int.ediv_mul_add_emod z (2 ^ L)

/-- **Both limbs are short.** If `|z| ≤ 2 ^ (2 L)`, the remainder and the quotient of `z` by
`2 ^ L` are at most `2 ^ L` in absolute value. -/
theorem natAbs_limb_le {L : ℕ} {z : ℤ} (hz : z.natAbs ≤ 2 ^ (2 * L)) (h : ℕ) :
    (limb L h z).natAbs ≤ 2 ^ L := by
  have h2 : ((2 ^ L : ℕ) : ℤ) = 2 ^ L := by push_cast; rfl
  have hpos : (0 : ℤ) < 2 ^ L := by positivity
  have hz' : |z| ≤ 2 ^ L * 2 ^ L := by
    rw [← pow_add, ← two_mul]
    have : ((z.natAbs : ℕ) : ℤ) ≤ ((2 ^ (2 * L) : ℕ) : ℤ) := by exact_mod_cast hz
    rw [Int.natCast_natAbs] at this
    exact_mod_cast this
  have hz2 := abs_le.mp hz'
  unfold limb
  rcases Nat.beq h 0 with _ | _
  · simp only [Bool.cond_false, h2]
    have h1 : z / 2 ^ L ≤ 2 ^ L := by
      rw [Int.ediv_le_iff_le_mul hpos]
      nlinarith
    have h3 : -(2 ^ L : ℤ) ≤ z / 2 ^ L := by
      rw [Int.le_ediv_iff_mul_le hpos]
      nlinarith
    have : |z / 2 ^ L| ≤ (2 : ℤ) ^ L := abs_le.mpr ⟨h3, h1⟩
    have h4 : (((z / 2 ^ L).natAbs : ℕ) : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact_mod_cast this
    exact_mod_cast h4
  · simp only [Bool.cond_true, h2]
    have h1 := Int.emod_nonneg z hpos.ne'
    have h3 := Int.emod_lt_of_pos z hpos
    have : |z % 2 ^ L| ≤ (2 : ℤ) ^ L := abs_le.mpr ⟨by linarith, h3.le⟩
    have h4 : (((z % 2 ^ L).natAbs : ℕ) : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact_mod_cast this
    exact_mod_cast h4

/-- **The two limb rows hold the exact product.** Let the rows `Arow l`, `l < N`, have `N`
signed slots of `w` bits with entries at most `BA` in absolute value, let `|z l| ≤ 2 ^ (2 L)`,
and let `2 N 2 ^ L BA < 2 ^ w`. Then for every `k < N`, slot `k` of the high limb row times
`2 ^ L` plus slot `k` of the low limb row is `∑ l < N, z l * signedSlot w k (Arow l)`: the entry
`k` of the product of the matrix with the column `z`, with no rounding. The proof applies
`signedSlot_productRow` to each limb and adds. -/
theorem signedSlot_limbRow {w N BA L : ℕ} {Arow : ℕ → ℕ} {z : ℕ → ℤ} {k : ℕ} (hk : k < N)
    (hA : ∀ l < N, Arow l < 2 ^ (w * N))
    (hAb : ∀ l < N, ∀ k' < N, (signedSlot w k' (Arow l)).natAbs ≤ BA)
    (hz : ∀ l < N, (z l).natAbs ≤ 2 ^ (2 * L)) (hfit : 2 * (N * (2 ^ L * BA)) < 2 ^ w) :
    signedSlot w k (limbRow w N L 1 Arow z) * 2 ^ L + signedSlot w k (limbRow w N L 0 Arow z) =
      ∑ l ∈ range N, z l * signedSlot w k (Arow l) := by
  have hrow : ∀ h : ℕ, signedSlot w k (limbRow w N L h Arow z) =
      ∑ l ∈ range N, limb L h (z l) * signedSlot w k (Arow l) := fun h ↦ by
    have := signedSlot_productRow (w := w) (n := N) (α := 2 ^ L) (c := 0) (Arow := Arow)
      (b := fun l ↦ limb L h (z l)) (Vj := biasRow w N) (BA := BA) (BB := 2 ^ L) (BV := 0) hk hA
      hAb (biasRow_lt w N) (fun k' hk' ↦ by rw [signedSlot_biasRow hk']; rfl)
      (fun l hl ↦ natAbs_limb_le (hz l hl) h) le_rfl (Nat.zero_le _) (by simpa using hfit)
    rw [limbRow, this]
    simp
  rw [hrow 1, hrow 0, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mul_right_comm, ← add_mul, limb_add]

/-- **The size of a number read from two limb slots.** For signed slots of `w` bits, the number
`signedSlot w k x * 2 ^ L + signedSlot w k y` is at most `2 ^ (w + L)` in absolute value. -/
theorem natAbs_limbs_le (w L k x y : ℕ) :
    (signedSlot w k x * ((2 ^ L : ℕ) : ℤ) + signedSlot w k y).natAbs ≤ 2 ^ (w + L) := by
  have hx := natAbs_signedSlot_le_slotBias w k x
  have hy := natAbs_signedSlot_le_slotBias w k y
  have hb : slotBias w * 2 ≤ 2 ^ w := by
    rw [slotBias_eq]
    exact Nat.div_mul_le_self _ _
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  calc (signedSlot w k x * ((2 ^ L : ℕ) : ℤ) + signedSlot w k y).natAbs
      ≤ (signedSlot w k x * ((2 ^ L : ℕ) : ℤ)).natAbs + (signedSlot w k y).natAbs :=
        Int.natAbs_add_le _ _
    _ = (signedSlot w k x).natAbs * 2 ^ L + (signedSlot w k y).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ slotBias w * 2 ^ L + slotBias w * 2 ^ L :=
        add_le_add (Nat.mul_le_mul_right _ hx) (hy.trans (Nat.le_mul_of_pos_right _ hL))
    _ = slotBias w * 2 * 2 ^ L := by ring
    _ ≤ 2 ^ w * 2 ^ L := Nat.mul_le_mul_right _ hb
    _ = 2 ^ (w + L) := (pow_add 2 w L).symm

end NavierStokes.Nonuniqueness.Exact.Ball.Capture
