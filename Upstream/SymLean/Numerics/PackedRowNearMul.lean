/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Upstream.SymLean.Numerics.PackedRowNear

/-!
# An integer multiple of a packed row near a real row

## Motivation

A program often moves a packed row from one scale to another by an exact factor: the row of a
table on the scale `σ` times `2^k` is the row of the same table on the scale `2^k σ`. If the
row is near a real row (`PackedRowNear`), is the multiple near the same real row over the new
scale, and with which numbers?

## The idea

Packing commutes with a multiple (`zPack_smul`), so the multiple is the packed row of the
multiplied entries. They vanish where the entries vanish, their absolute values add up to
`|m|` times the cap, and over the multiplied scale they are the same real numbers,
`(m c) / (m σ) = c / σ`, so the distance does not change. The sign of the factor plays no
part: the scale `m σ` carries it.

## Main results

* `PackedRowNear.intCast_mul` (scope: all slot widths, lengths, scales, parities, caps and
  rows, all integer factors `m ≠ 0`): `m X` is near `φ` over the scale `m σ` with the cap
  `|m| · cap` and the same distance.
* `PackedRowNear.natCast_mul` (the same scope, all natural factors `m > 0`): its case for a
  natural factor, with the cap `m · cap`.

## Relations

`PackedRowNear` (`PackedRowNear.lean`), next to which the two statements belong, and its sum
`PackedRowNear.add` (`PackedRowNearAdd.lean`); `zPack_smul` of SymLean's
`CAS/Numerics/PackedSignedRows.lean`. `PackedRowNear.exists_mul_sub_mul`
(`PackedRowWindow.lean`) is the combination `a X - b Y` of two rows over two scales, stated
through the entries and without the parity of the occupied slots; the statements here keep the
proposition `PackedRowNear`, with its parity. The first user is the row of the table part of
the residual of the solve of (4.87) of Hou, Wang and Yang in BlowupZoo, moved from the scale
`22² · 2^222` to the scale `484 · 2^283` of the table program of the ball
(`NavierStokes/Nonuniqueness/ExactCert/AuxSolve/BallBlock.lean`).

## What stays open

The factor `0` is not stated: it has no scale.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

/-- **An integer multiple of a packed row near a real row.** If `X` is near `φ` over the scale
`σ`, with the cap `cap` and the distance `ε`, then for every integer `m ≠ 0` the integer `m X`
is near `φ` over the scale `m σ`, with the cap `|m| · cap` and the same distance `ε`, at the
same slot width, length and parity. The entries of `m X` over `m σ` are the entries of `X`
over `σ`, also for a negative `m`. -/
theorem PackedRowNear.intCast_mul {W n r cap : ℕ} {σ ε : ℝ} {X : ℤ} {φ : ℕ → ℝ}
    (h : PackedRowNear W n σ r cap X φ ε) {m : ℤ} (hm : m ≠ 0) :
    PackedRowNear W n ((m : ℝ) * σ) r (m.natAbs * cap) (m * X) φ ε := by
  obtain ⟨c, rfl, hr, hcap, hε⟩ := h
  have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  refine ⟨fun q ↦ m * c q, zPack_smul W n m c,
    fun q hq ↦ hr q fun h0 ↦ hq (by simp only [h0, mul_zero]), ?_, ?_⟩
  · calc ∑ q ∈ range n, |m * c q| = |m| * ∑ q ∈ range n, |c q| := by
          rw [mul_sum]
          exact sum_congr rfl fun q _ ↦ abs_mul m (c q)
      _ ≤ |m| * (cap : ℤ) := mul_le_mul_of_nonneg_left hcap (abs_nonneg m)
      _ = ((m.natAbs * cap : ℕ) : ℤ) := by rw [Nat.cast_mul, Int.natCast_natAbs]
  · refine le_of_eq_of_le (sum_congr rfl fun q _ ↦ ?_) hε
    rw [Int.cast_mul, mul_div_mul_left _ _ hm0]

/-- **A natural multiple of a packed row near a real row.** If `X` is near `φ` over the scale
`σ`, with the cap `cap` and the distance `ε`, then for every natural number `m > 0` the integer
`m X` is near `φ` over the scale `m σ`, with the cap `m · cap` and the same distance `ε`, at
the same slot width, length and parity. It is `PackedRowNear.intCast_mul` at the integer
`m`. -/
theorem PackedRowNear.natCast_mul {W n r cap : ℕ} {σ ε : ℝ} {X : ℤ} {φ : ℕ → ℝ}
    (h : PackedRowNear W n σ r cap X φ ε) {m : ℕ} (hm : 0 < m) :
    PackedRowNear W n ((m : ℝ) * σ) r (m * cap) ((m : ℤ) * X) φ ε := by
  have h' := h.intCast_mul (m := (m : ℤ)) (Int.natCast_ne_zero_iff_pos.mpr hm)
  rwa [Int.cast_natCast, Int.natAbs_natCast] at h'

end CAS.Numerics
