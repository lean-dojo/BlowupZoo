/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WordRows
public import NavierStokes.Nonuniqueness.Exact.Data.Auxiliary
public import CAS.Numerics.NatLiteral
meta import NavierStokes.Nonuniqueness.ExactCert.Interaction.WordRows
meta import NavierStokes.Nonuniqueness.Exact.Data.Auxiliary

/-!
# Wide data rows of the trial of (4.87) of the November data

## Motivation

(4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) bounds `M₅^v` with a
trial field `w̄`, the velocity of the authors' file `up_w.mat`. Which integers does a
certificate read for it?

## The idea

The radial and swirl coefficients of the field are binary64 numbers, so they are exact integers
over `2^111`. `fieldWideChunk` packs 32 rows of 150 such numerators, in slots of 186 bits, into
one natural number, and `nat_literal%` evaluates it once, when this module is elaborated, from
the stored words of the data library. `auxiliaryWideRow` selects the chunk of a row and cuts
out the row. The grid and the slot width are those of the 25 odd inverse fields, so the
programs of that layout read the trial as a family of one field.

## Main results

Definitions only (one example, the November data).

* `auxiliaryWideChunk_‹A›_‹c›`: rows `32 c` to `32 c + 31` of the radial (`A = 0`) or swirl
  (`A = 2`) array of the trial.
* `auxiliaryWideChunks`: the chunks of an array, in order.
* `auxiliaryRad m`, `auxiliarySw m`: row `m < 300` of the radial and of the swirl array, 150
  signed slots of 186 bits on the grid `2^111`.

## Relations

The producer is `fieldWideChunk` of `ExactCert/Interaction/WordRows.lean`, which is stated for
every field file. `AuxiliaryFieldWide.lean` checks in the kernel that the rows are the
numerators of the stored words; the literals themselves prove nothing. `AuxiliaryFields.lean`
states what the rows are for `November.rawAuxiliary`. The twins are `WideRows‹n›.lean` with
`WideRows.lean` for the 25 odd inverse fields and `EigenWideRows.lean` for the eigenfunction.

## What stays open

Nothing is proved in this module. No program reads these rows yet. The polar array is not
stored: for this layout it is an overwrite computed from the radial array
(`Eigenpair.CandidateCoefficients.overwrittenPolar`), with another stencil than the one
`fieldWideChunk` has for `A = 1`.
Written by `Computation/Exact/generate-odd-field-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.Exact

/-- Rows `0` to `31` of array `0` of the trial. -/
def auxiliaryWideChunk_0_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 0 0)

/-- Rows `32` to `63` of array `0` of the trial. -/
def auxiliaryWideChunk_0_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 0 1)

/-- Rows `64` to `95` of array `0` of the trial. -/
def auxiliaryWideChunk_0_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 0 2)

/-- Rows `96` to `127` of array `0` of the trial. -/
def auxiliaryWideChunk_0_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 0 3)

/-- Rows `128` to `159` of array `0` of the trial. -/
def auxiliaryWideChunk_0_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 0 4)

/-- Rows `160` to `191` of array `0` of the trial. -/
def auxiliaryWideChunk_0_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 0 5)

/-- Rows `192` to `223` of array `0` of the trial. -/
def auxiliaryWideChunk_0_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 0 6)

/-- Rows `224` to `255` of array `0` of the trial. -/
def auxiliaryWideChunk_0_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 0 7)

/-- Rows `256` to `287` of array `0` of the trial. -/
def auxiliaryWideChunk_0_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 0 8)

/-- Rows `288` to `319` of array `0` of the trial. -/
def auxiliaryWideChunk_0_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 0 9)

/-- Rows `0` to `31` of array `2` of the trial. -/
def auxiliaryWideChunk_2_0 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 2 0)

/-- Rows `32` to `63` of array `2` of the trial. -/
def auxiliaryWideChunk_2_1 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 2 1)

/-- Rows `64` to `95` of array `2` of the trial. -/
def auxiliaryWideChunk_2_2 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 2 2)

/-- Rows `96` to `127` of array `2` of the trial. -/
def auxiliaryWideChunk_2_3 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 2 3)

/-- Rows `128` to `159` of array `2` of the trial. -/
def auxiliaryWideChunk_2_4 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 2 4)

/-- Rows `160` to `191` of array `2` of the trial. -/
def auxiliaryWideChunk_2_5 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 2 5)

/-- Rows `192` to `223` of array `2` of the trial. -/
def auxiliaryWideChunk_2_6 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 2 6)

/-- Rows `224` to `255` of array `2` of the trial. -/
def auxiliaryWideChunk_2_7 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 2 7)

/-- Rows `256` to `287` of array `2` of the trial. -/
def auxiliaryWideChunk_2_8 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 2 8)

/-- Rows `288` to `319` of array `2` of the trial. -/
def auxiliaryWideChunk_2_9 : ℕ :=
  nat_literal% (fieldWideChunk 186 111 300 150 Data.Auxiliary.field 2 9)

/-- The chunks of the radial (`A = 0`) and of the swirl array (any other `A`) of the trial. -/
def auxiliaryWideChunks (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [auxiliaryWideChunk_0_0, auxiliaryWideChunk_0_1, auxiliaryWideChunk_0_2, auxiliaryWideChunk_0_3,
    auxiliaryWideChunk_0_4, auxiliaryWideChunk_0_5, auxiliaryWideChunk_0_6, auxiliaryWideChunk_0_7,
    auxiliaryWideChunk_0_8, auxiliaryWideChunk_0_9]
    [auxiliaryWideChunk_2_0, auxiliaryWideChunk_2_1, auxiliaryWideChunk_2_2, auxiliaryWideChunk_2_3,
    auxiliaryWideChunk_2_4, auxiliaryWideChunk_2_5, auxiliaryWideChunk_2_6, auxiliaryWideChunk_2_7,
    auxiliaryWideChunk_2_8, auxiliaryWideChunk_2_9]

/-- Row `m` of the array `A` of the trial. -/
def auxiliaryWideRow (A m : ℕ) : ℕ :=
  slot (186 * 150) (m % 32) ((auxiliaryWideChunks A).getD (m / 32) 0)

/-- The radial row `m` of the trial, cut out of its chunk. -/
def auxiliaryRad (m : ℕ) : ℕ := auxiliaryWideRow 0 m

/-- The swirl row `m` of the trial, cut out of its chunk. -/
def auxiliarySw (m : ℕ) : ℕ := auxiliaryWideRow 2 m

end NavierStokes.Nonuniqueness.Exact.OddFields
