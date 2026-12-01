/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WordRows
public import NavierStokes.Nonuniqueness.Exact.Data.Eigenpair
public import CAS.Numerics.NatLiteral
meta import NavierStokes.Nonuniqueness.ExactCert.Interaction.WordRows
meta import NavierStokes.Nonuniqueness.Exact.Data.Eigenpair

/-!
# Wide data rows of the November eigenfunction

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) bounds the number
`d₀ = ‖∇v̄‖²` of the approximate eigenfunction `v̄` of Assumption 1 (pp. 5-6). Which integers
does a certificate read for the raw eigenfunction of the authors' file `up_eig.mat`?

## The idea

The radial and swirl coefficients of the field are binary64 numbers, so they are exact integers
over `2^127`. `fieldWideChunk` packs 32 rows of 150 such numerators, in slots of 202 bits, into
one natural number, and `nat_literal%` evaluates it once, when this module is elaborated, from
the stored words of the data library. `eigenWideRow` selects the chunk of a row and cuts out
the row.

## Main results

Definitions only (one example, the November data).

* `eigenWideChunk_‹A›_‹c›`: rows `32 c` to `32 c + 31` of the radial (`A = 0`) or swirl
  (`A = 2`) array of the eigenfunction.
* `eigenWideChunks`: the chunks of an array, in order.
* `eigenRad m`, `eigenSw m`: row `m < 300` of the radial and of the swirl array, 150 signed
  slots of 202 bits on the grid `2^127`.

## Relations

The producer is `fieldWideChunk` of `ExactCert/Interaction/WordRows.lean`, which is stated for
every field file. `EigenFieldWide.lean` checks in the kernel that the rows are the numerators of
the stored words; the literals themselves prove nothing. `EigenFields.lean` states what the rows
are for `November.rawEigenfunction`. The twin for the 25 odd inverse fields is
`WideRows‹n›.lean` with `WideRows.lean`. The rows `EigenResidual.eigenRad`, `EigenResidual.eigenSw`
of `ExactCert/EigenResidual/` are other rows of the same file: numerators rounded toward zero
on a coarser grid, the radial rows without their first column.

## What stays open

Nothing is proved in this module. The polar array is not stored: for this layout it is an
overwrite computed from the radial array (`Eigenpair.CandidateCoefficients.overwrittenPolar`),
with another stencil than the one `fieldWideChunk` has for `A = 1`.
Written by `Computation/Exact/generate-odd-field-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.Exact

/-- Rows `0` to `31` of array `0` of the eigenfunction. -/
def eigenWideChunk_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 0 0)

/-- Rows `32` to `63` of array `0` of the eigenfunction. -/
def eigenWideChunk_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 0 1)

/-- Rows `64` to `95` of array `0` of the eigenfunction. -/
def eigenWideChunk_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 0 2)

/-- Rows `96` to `127` of array `0` of the eigenfunction. -/
def eigenWideChunk_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 0 3)

/-- Rows `128` to `159` of array `0` of the eigenfunction. -/
def eigenWideChunk_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 0 4)

/-- Rows `160` to `191` of array `0` of the eigenfunction. -/
def eigenWideChunk_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 0 5)

/-- Rows `192` to `223` of array `0` of the eigenfunction. -/
def eigenWideChunk_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 0 6)

/-- Rows `224` to `255` of array `0` of the eigenfunction. -/
def eigenWideChunk_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 0 7)

/-- Rows `256` to `287` of array `0` of the eigenfunction. -/
def eigenWideChunk_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 0 8)

/-- Rows `288` to `319` of array `0` of the eigenfunction. -/
def eigenWideChunk_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 0 9)

/-- Rows `0` to `31` of array `2` of the eigenfunction. -/
def eigenWideChunk_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 2 0)

/-- Rows `32` to `63` of array `2` of the eigenfunction. -/
def eigenWideChunk_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 2 1)

/-- Rows `64` to `95` of array `2` of the eigenfunction. -/
def eigenWideChunk_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 2 2)

/-- Rows `96` to `127` of array `2` of the eigenfunction. -/
def eigenWideChunk_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 2 3)

/-- Rows `128` to `159` of array `2` of the eigenfunction. -/
def eigenWideChunk_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 2 4)

/-- Rows `160` to `191` of array `2` of the eigenfunction. -/
def eigenWideChunk_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 2 5)

/-- Rows `192` to `223` of array `2` of the eigenfunction. -/
def eigenWideChunk_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 2 6)

/-- Rows `224` to `255` of array `2` of the eigenfunction. -/
def eigenWideChunk_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 2 7)

/-- Rows `256` to `287` of array `2` of the eigenfunction. -/
def eigenWideChunk_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 2 8)

/-- Rows `288` to `319` of array `2` of the eigenfunction. -/
def eigenWideChunk_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 202 127 300 150 Data.Eigenpair.field 2 9)

/-- The chunks of the radial (`A = 0`) and of the swirl array (any other `A`) of the
eigenfunction. -/
def eigenWideChunks (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [eigenWideChunk_0_0, eigenWideChunk_0_1, eigenWideChunk_0_2, eigenWideChunk_0_3,
    eigenWideChunk_0_4, eigenWideChunk_0_5, eigenWideChunk_0_6, eigenWideChunk_0_7,
    eigenWideChunk_0_8, eigenWideChunk_0_9]
    [eigenWideChunk_2_0, eigenWideChunk_2_1, eigenWideChunk_2_2, eigenWideChunk_2_3,
    eigenWideChunk_2_4, eigenWideChunk_2_5, eigenWideChunk_2_6, eigenWideChunk_2_7,
    eigenWideChunk_2_8, eigenWideChunk_2_9]

/-- Row `m` of the array `A` of the eigenfunction. -/
def eigenWideRow (A m : ℕ) : ℕ := slot (202 * 150) (m % 32) ((eigenWideChunks A).getD (m / 32) 0)

/-- The radial row `m` of the eigenfunction, cut out of its chunk. -/
def eigenRad (m : ℕ) : ℕ := eigenWideRow 0 m

/-- The swirl row `m` of the eigenfunction, cut out of its chunk. -/
def eigenSw (m : ℕ) : ℕ := eigenWideRow 2 m

end NavierStokes.Nonuniqueness.Exact.OddFields
