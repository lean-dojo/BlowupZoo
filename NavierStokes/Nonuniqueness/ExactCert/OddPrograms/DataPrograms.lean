/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WordRows
public import NavierStokes.Nonuniqueness.Exact.Candidates.Inverse

/-!
# The pressure rows of a stored odd field, from the words of its file

## Motivation

The residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5, pp. 42-43) contains the gradient of the stored pressure. The
row program of the residual reads the coefficients of a field as integers in packed rows. The
radial and the swirl array have such rows; which rows hold the pressure array, and what do they
say about the pressure coefficients of the field?

## The idea

A pressure coefficient is a binary64 word, so it is an integer over a power of two.
`pressureWideRow` packs the numerators of a row of the pressure array on the grid `2^-D` into
signed slots, and `pressureWordsCheck` is the kernel test that given rows hold these
numerators: every word is finite, lies on the grid, and its slot is its numerator. A passed
test gives the pressure coefficients of the field, read as a stored odd field, as the slots
over `2^D`, with no rounding.

## Main results

All for every field file, every grid, every slot width and all sizes (scope: all).

* `pressureWideRow`, `pressureWideChunk`: a row of numerators, and 32 rows packed.
* `pressureWordsCheck`: the kernel test of given rows.
* `Data.Field.oddCandidateOf_pressure_of_wordsCheck`: after a passed test the pressure
  coefficient `(m, l)` of the field is the signed slot `l` of the row `m` over `2^D`.

## Relations

The twins for the radial and the swirl array are `fieldWideRow`, `fieldWideChunk`,
`fieldWordsCheck` (`ExactCert/Interaction/WordRows.lean`) with
`Data.Field.oddCandidateOf_radial_of_wordsCheck`, `oddCandidateOf_swirl_of_wordsCheck`
(`ExactCert/OddFields/Fields.lean`). The decoding is SymLean's `decodeWordToGrid` with
`gridSlotCheck` and `cast_binary64DyadicValue_of_gridSlotCheck`. The generated modules
`DataRows‹n›.lean`, `EigenDataRows.lean`, `AuxiliaryDataRows.lean` of this folder apply the
producers to the November data, and `DataCheck‹j›.lean` run the tests.

## What stays open

Nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- The row `m` of the pressure array of a field file, in `L` signed slots of width `w`: the
numerators on the grid `2^D`, rounded toward zero; exact when the words lie on the grid. -/
def pressureWideRow (w D L : ℕ) (F : Data.Field) (m : ℕ) : ℕ :=
  biasedPack w L fun l ↦ decodeWordToGrid D (Data.word F.p m l)

/-- The rows `32 c, …, 32 c + 31` of the pressure array, packed. -/
def pressureWideChunk (w D L : ℕ) (F : Data.Field) (c : ℕ) : ℕ :=
  packSlots (w * L) 32 fun i ↦ pressureWideRow w D L F (32 * c + i)

/-- The check that the rows `pr` hold the exact numerators on the grid `2^D` of the pressure
words of a field file: every word is finite and on the grid, and its slot of width `w` is its
numerator. -/
def pressureWordsCheck (w D M L : ℕ) (F : Data.Field) (pr : ℕ → ℕ) : Bool :=
  natAll M fun m ↦ natAll L fun l ↦ gridSlotCheck w D (pr m) l (Data.word F.p m l)

/-- **The pressure coefficients of a field file, read as a stored odd field, are the
numerators of its rows.** If the rows `pr` pass `pressureWordsCheck` on the grid `2^D` in slots
of width `w`, then for `m < M`, `l < L` the pressure coefficient `(m, l)` of
`F.oddCandidateOf M L` is the signed slot `l` of `pr m` over `2^D`. -/
theorem Data.Field.oddCandidateOf_pressure_of_wordsCheck {F : Data.Field} {M L D w : ℕ}
    {pr : ℕ → ℕ} (h : pressureWordsCheck w D M L F pr = true) (m : Fin M) (l : Fin L) :
    (F.oddCandidateOf M L).pressure m l = (signedSlot w l (pr m) : ℝ) / 2 ^ D :=
  cast_binary64DyadicValue_of_gridSlotCheck (natAll_spec (natAll_spec h m.isLt) l.isLt)

end NavierStokes.Nonuniqueness.Exact
