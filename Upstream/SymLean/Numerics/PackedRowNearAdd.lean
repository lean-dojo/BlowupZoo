/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Upstream.SymLean.Numerics.PackedRowNear

/-!
# The sum of two packed rows near two real rows

## Motivation

A table is often a sum of two tables whose rows come from two runs of a program, with
different data. Each run hands over a packed row near the row of its table (`PackedRowNear`).
Is the sum of the two integers a packed row near the row of the sum, and with which numbers?

## The idea

Packing is additive (`zPack_add`), so the sum of the two integers is the packed row of the
entrywise sums. The entries of the sum vanish where both vanish, their absolute values add up
to at most the sum of the two caps, and the distances add.

## Main results

* `PackedRowNear.add` (scope: all slot widths, lengths, scales and parities, all pairs of
  packed rows with one scale and one parity): `X + Y` is near `φ + ψ` with the cap
  `cap₁ + cap₂` and the distance `ε₁ + ε₂`.

## Relations

`PackedRowNear` with `of_zPack`, `mono` (`PackedRowNear.lean`), next to which the lemma
belongs; `zPack_add` of SymLean's `CAS/Numerics/PackedSignedRows.lean`. The cap of the sum can
be lowered to its checked size afterwards. The first user is the row of the residual of the
solve of (4.87) of Hou, Wang and Yang in BlowupZoo, the sum of a row of the eigenfunction and
a row of the trial (`NavierStokes/Nonuniqueness/Exact/AuxSolve/`).

## What stays open

Differences and integer multiples are not stated; the proofs are the same with `zPack_sub` and
`zPack_smul`.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

/-- **The sum of two packed rows near two real rows.** If `X` is near `φ` with the cap `cap₁`
and the distance `ε₁`, and `Y` is near `ψ` with `cap₂` and `ε₂`, at one slot width, length,
scale and parity, then `X + Y` is near `φ + ψ` with the cap `cap₁ + cap₂` and the distance
`ε₁ + ε₂`. -/
theorem PackedRowNear.add {W n r cap₁ cap₂ : ℕ} {σ ε₁ ε₂ : ℝ} {X Y : ℤ} {φ ψ : ℕ → ℝ}
    (hX : PackedRowNear W n σ r cap₁ X φ ε₁) (hY : PackedRowNear W n σ r cap₂ Y ψ ε₂) :
    PackedRowNear W n σ r (cap₁ + cap₂) (X + Y) (fun q ↦ φ q + ψ q) (ε₁ + ε₂) := by
  obtain ⟨c, rfl, hrc, hcc, hdc⟩ := hX
  obtain ⟨d, rfl, hrd, hcd, hdd⟩ := hY
  refine ⟨fun q ↦ c q + d q, zPack_add W n c d, fun q hq ↦ ?_, ?_, ?_⟩
  · by_cases hc0 : c q = 0
    · exact hrd q fun hd0 ↦ hq (by simp only [hc0, hd0, add_zero])
    · exact hrc q hc0
  · calc ∑ q ∈ range n, |c q + d q| ≤ ∑ q ∈ range n, (|c q| + |d q|) :=
          sum_le_sum fun q _ ↦ abs_add_le _ _
      _ = ∑ q ∈ range n, |c q| + ∑ q ∈ range n, |d q| := sum_add_distrib
      _ ≤ ((cap₁ + cap₂ : ℕ) : ℤ) := by
          push_cast
          exact add_le_add hcc hcd
  · calc ∑ q ∈ range n, |((c q + d q : ℤ) : ℝ) / σ - (φ q + ψ q)|
        ≤ ∑ q ∈ range n, (|(c q : ℝ) / σ - φ q| + |(d q : ℝ) / σ - ψ q|) :=
          sum_le_sum fun q _ ↦ by
            have e : ((c q + d q : ℤ) : ℝ) / σ - (φ q + ψ q) =
                ((c q : ℝ) / σ - φ q) + ((d q : ℝ) / σ - ψ q) := by
              push_cast
              ring
            rw [e]
            exact abs_add_le _ _
      _ = ∑ q ∈ range n, |(c q : ℝ) / σ - φ q| + ∑ q ∈ range n, |(d q : ℝ) / σ - ψ q| :=
          sum_add_distrib
      _ ≤ ε₁ + ε₂ := add_le_add hdc hdd

end CAS.Numerics
