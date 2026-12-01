/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.PairChecks

/-!
# Stored rows compared with the rows of a program, a block at a time

## Motivation

A table of rows is computed once by compiled code and stored as one literal. The kernel can
compute the same rows, but for a large table not in one declaration within a useful time. How
is the comparison cut into blocks, and what does a passed block give?

## The idea

A block is the finite test `natAll count fun i ↦ Nat.beq (stored row start + i) (row (start +
i))`, with the stored row read by `slotLookup`. The kernel evaluates it by `decide +kernel`, one
declaration a block, and the blocks of a table are checked in parallel. A passed block gives
the equality of every row of its range.

## Main results

* `slotLookup_eq_of_natAll` (scope: all literals, widths, ranges and row programs): a passed
  block gives `slotLookup w leaf depth lit l = row l` for every `l` of its range.

## Relations

`natAll`, `natAll_range_spec` (`CAS/Numerics/MatrixPositivity.lean`, `PairChecks.lean`),
`slotLookup` (`CAS/Numerics/PackedSlots.lean`). Staged for SymLean. Used by the checks of the
stored angular rows of `NavierStokes/Nonuniqueness/ExactCert/OperatorRows/`.

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

/-- **A passed block of a row comparison gives its rows**, for all literals, widths, ranges and
row programs: if the stored rows `start, …, start + count - 1` of `lit` pass the comparison with
`row`, then the stored row `l` is `row l` for every `l` of that range. -/
theorem slotLookup_eq_of_natAll {w leaf depth lit start count : ℕ} {row : ℕ → ℕ}
    (h : natAll count (fun i ↦ Nat.beq (slotLookup w leaf depth lit (start + i))
      (row (start + i))) = true)
    {l : ℕ} (hlo : start ≤ l) (hhi : l < start + count) :
    slotLookup w leaf depth lit l = row l :=
  Nat.eq_of_beq_eq_true
    (natAll_range_spec (p := fun l ↦ Nat.beq (slotLookup w leaf depth lit l) (row l)) h hlo hhi)

end CAS.Numerics
