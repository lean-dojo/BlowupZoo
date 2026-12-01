/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.MassPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenWideRows

/-!
# The kernel programs of the mass pairings with the eigenfunction

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is a bound for the
gradients of the odd inverse fields after the late projection `φ_j = -(Φ_j - b_j v̄)`,
`b_j = ⟨Φ_j, v̄⟩`. It needs the 25 numbers `b_j` to be small and the mass of the stored
eigenfunction from below. Which programs does the kernel run for the 25 mass pairings of the
odd inverse fields with the eigenfunction and for the mass of the eigenfunction?

## The idea

The eigenfunction is a 26th field of the mass programs. Its rows `eigenRad`, `eigenSw` are
exact numerators on the grid `2⁻¹²⁷` in slots of 202 bits, and its first stage is rounded by
`2⁷⁵`, so that its rounded rows are on the grid `2⁻⁵²` of the rounded rows of the 25 odd inverse
fields (grid `2⁻¹¹¹`, rounded by `2⁵⁹`). The second stage is the one of the mass rows
(`rowGramOf` with the matrices `massCol`), but only the column of the eigenfunction is
computed: the 26 entries `(i, 25)` of the row Gram matrices. The `β` rows `1` to `303` of the
mass rule are cut into the 76 batches of the mass rows. The stored value of a batch is the 26
weighted partial sums divided by `2²⁷²` and rounded, computed once by compiled code, and the
check of the batch is that the kernel finds every one within `2²⁷²` of `2²⁷²` times the stored
value.

This module has definitions only, so that a change in a proof does not make the kernel repeat a
check.

## Main results

Definitions only (one example, the November data).

* `crossRow`: the rounded first-stage row of the field `j` (the eigenfunction for `j ≥ 25`) and
  component `c` at the `β` row `a`.
* `crossPartial`, `crossCheck`: the partial sums of the column of the eigenfunction in batch
  `t` and their check against a stored value.
* `crossSumsOf`: the stored value of batch `t`, for compiled code.

## Relations

`rowStage`, `massCol` are those of `Exact/OddFields/StagePrograms.lean`; `massRow` is the row of
`MassPrograms.lean`; `rowPartialOf`, `rowPartialArr` those of `Exact/Trial/MassRowPrograms.lean`;
`massRangeCount` is level 8's; `eigenRad`, `eigenSw` are the rows of `EigenWideRows.lean`. The
check of all pairs of the 25 fields is `massCheck` (`MassPrograms.lean`). The batches are
`CrossRows00.lean` to `CrossRows75.lean` of this folder.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile (trigTableLiteral606)

/-- The rounded first-stage row of the field `j` and component `c` at the `β` row `a` of the
mass rule, for the 26 fields: the row `massRow` of the odd inverse field `j` for `j < 25`, and
for any other `j` the row of the eigenfunction, the first stage in slots of 202 bits rounded by
`2⁷⁵` into slots of 127 bits. All rows are on the grid `2⁻⁵²`. -/
def crossRow (j c a : ℕ) : ℕ :=
  cond (Nat.blt j 25) (massRow j c a)
    (rowStage 202 75 trigTableLiteral606 (fun _ ↦ eigenRad) (fun _ ↦ eigenSw) 0 c a)

/-- The weighted partial sum of the row Gram entries of the field `i` and the eigenfunction
(the field `25`) over the `β` rows of batch `t`, `1 + 4t ≤ a < 1 + 4t + massRangeCount t`. -/
def crossPartial (t i : ℕ) : ℤ :=
  rowPartialOf trigTableLiteral606 crossRow massCol (1 + 4 * t) (massRangeCount t) i 25

/-- **The check of batch `t`.** The 26 partial sums of the batch are within `2²⁷²` of `2²⁷²`
times the signed slots of width `128` of `S`, slot `i` for the field `i`. -/
def crossCheck (t S : ℕ) : Bool :=
  natAll 26 fun i ↦ decide (|crossPartial t i - 2 ^ 272 * signedSlot 128 i S| ≤ 2 ^ 272)

/-- The stored value of batch `t`: the 26 partial sums of the batch divided by `2²⁷²` and
rounded, in signed slots of width `128`. Compiled code computes the partial sums of all pairs
of the 26 fields once and keeps the column of the eigenfunction; it proves nothing, and the
kernel tests the value with `crossCheck`. -/
def crossSumsOf (t : ℕ) : ℕ :=
  let A := rowPartialArr 26 trigTableLiteral606 crossRow massCol (1 + 4 * t) (massRangeCount t)
  biasedPack 128 26 fun i ↦ (A.getD (26 * i + 25) 0 + 2 ^ 271) / 2 ^ 272

end NavierStokes.Nonuniqueness.Exact.OddFields
