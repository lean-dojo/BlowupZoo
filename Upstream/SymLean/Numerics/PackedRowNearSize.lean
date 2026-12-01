/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Upstream.SymLean.Numerics.PackedRowNear
public import Upstream.SymLean.Numerics.RowExprSize

/-!
# A smaller cap of a packed row from a kernel check of its size

## Motivation

A program that hands over a packed row near a real row (`PackedRowNear`) states one cap for
all the rows that it can produce. A user that multiplies two rows pays the product of a
distance and a cap, so the cap of the program, which is generous, is the wrong number to pay
with. Can the user replace it by the size of the row at hand?

## The idea

Yes, with one more kernel check. The sum of the absolute values of the entries of a packed row
is the number `zAbsSum W n X`, as soon as the entries fit `g` bits with `g + 1 < W` and
`n 2^g < 2^W - 1`; the cap of the program gives that. So a check `zAbsSum W n X ≤ cap'` puts
`cap'` in the place of the cap, and nothing else of the proposition changes.

## Main results

* `PackedRowNear.of_zAbsSum_le` (scope: all slot widths, lengths, scales, parities, caps and
  rows): a packed row near `φ` with a cap `cap ≤ 2^g`, `g + 1 < W`, `n 2^g < 2^W - 1`, whose
  checked size `zAbsSum W n X` is at most `cap'`, is near `φ` with the cap `cap'`.

## Relations

`PackedRowNear` (`PackedRowNear.lean`), `sum_abs_le_of_zAbsSum_zPack_le` (`RowExprSize.lean`),
`zAbsSum` of SymLean's `CAS/Numerics/PackedSignedRows.lean`. `PackedRowNear.mono` raises a cap;
this lowers one. The first user is the pairing of the rows of two tables at the nodes of a
period in the nonuniqueness proof of Hou, Wang and Yang in BlowupZoo
(`NavierStokes/Nonuniqueness/Exact/RowPairing/`).

## What stays open

Nothing.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

/-- **A smaller cap of a packed row from its checked size.** Let `X` be a packed row of `n`
slots of width `W` near `φ` with the cap `cap ≤ 2^g`, where `g + 1 < W` and
`n 2^g < 2^W - 1`. If the kernel number `zAbsSum W n X` is at most `cap'`, then `X` is near `φ`
with the cap `cap'`, at the same scale, parity and distance: under the cap the entries fit `g`
bits, so `zAbsSum` is the sum of their absolute values. -/
theorem PackedRowNear.of_zAbsSum_le {W n r cap cap' g : ℕ} {σ ε : ℝ} {X : ℤ} {φ : ℕ → ℝ}
    (h : PackedRowNear W n σ r cap X φ ε) (hg : g + 1 < W) (hcap : cap ≤ 2 ^ g)
    (hn : n * 2 ^ g < 2 ^ W - 1) (hs : zAbsSum W n X ≤ cap') :
    PackedRowNear W n σ r cap' X φ ε := by
  obtain ⟨c, rfl, hr, hc, hd⟩ := h
  refine ⟨c, rfl, hr, sum_abs_le_of_zAbsSum_zPack_le hg le_rfl (fun q hq ↦ ?_) hn hs, hd⟩
  have h1 : |c q| ≤ ∑ i ∈ range n, |c i| :=
    single_le_sum (fun i _ ↦ abs_nonneg (c i)) (mem_range.mpr hq)
  have h2 : (cap : ℤ) ≤ 2 ^ g := by exact_mod_cast hcap
  exact (h1.trans hc).trans h2

end CAS.Numerics
