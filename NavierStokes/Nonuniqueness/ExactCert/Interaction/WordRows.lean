/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.InverseEven
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionTables
public import CAS.Numerics.Binary64Grid

/-!
# The coefficients of a field file as rows of exact numerators

## Motivation

The certificates of level 8 read the coefficients of a field as integers on a binary grid, one
packed row for each radial mode. The November data are binary64 words. How does a table of
words become such rows, with no rounding, and how does the kernel know that the rows are the
table?

## The idea

A binary64 number is an integer over a power of two, so every entry of a table is an integer
over `2^D` once `D` is large enough for the whole table. `fieldWideRow` computes these
numerators for the radial and the swirl array of a field file, and for the polar array the
three-term stencil of the radial numerators that the divergence relation gives. The rows are
computed once, by compiled code, when the module that stores them is elaborated. Nothing is
trusted in that step: `fieldWordsCheck` is a finite test, run by the kernel, that every word of
the two arrays is a finite number on the grid and that the stored slot is its numerator
(`CAS.Numerics.gridSlotCheck`), and level 8's `fieldRowsCheck` tests the sizes, the bounds and
the stencil. Two passing checks give the hypothesis `FieldRows` of level 8's interaction
certificate for the field of the file (`fieldRows_decaying`).

## Main results

All for every field file, all sizes `M`, `L`, every grid `2^D` and slot width `w` (scope: all).

* `fieldNumer`, `fieldWideRow`, `fieldWideChunk`: the numerators and their packed rows.
* `fieldWordsCheck`: the finite test that rows hold the numerators of the words.
* `fieldRows_decaying`: `FieldRows (F.decaying M L) D w d rad pol sw` from the two checks.

## Relations

`fieldWideRow` is level 8's `FiniteRank.storedWideRow` for a table of binary64 words in place
of a table of short numerators, and `fieldRows_decaying` is `FiniteRank.fieldRows_storedEvenField`
for it. The word of an entry is `Data.word`, which undoes the flipped top bit of `pinned_hex%`.
The exact decoding is `CAS.Numerics.binary64DyadicValue_eq_toRat_of_gridSlotCheck`.

## What stays open

The pressure array is not read: the interaction certificate does not use it.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- The numerator on the grid `2^D` of the entry `(m, l)` of the radial (`A = 0`) or swirl
(`A ≠ 0`) array of a field file, rounded toward zero; exact when the word lies on the grid. -/
def fieldNumer (D : ℕ) (F : Data.Field) (A m l : ℕ) : ℤ :=
  decodeWordToGrid D (Data.word (cond (Nat.beq A 0) F.u1 F.u3) m l)

/-- The radial numerator, zero outside the `M` modes. -/
def fieldRadialExt (D M : ℕ) (F : Data.Field) (k l : ℕ) : ℤ :=
  if k < M then fieldNumer D F 0 k l else 0

/-- The wide row `m` of the array `A` (`0` radial, `1` polar overwrite, `2` swirl) of a field
file, in `L` slots of width `w`: the numerators on the grid `2^D`, and for the polar array the
stencil `-(6 c_m + (2m+1) c_{m-1} - (2m+3) c_{m+1})` of the radial numerators. -/
def fieldWideRow (w D M L : ℕ) (F : Data.Field) (A m : ℕ) : ℕ :=
  biasedPack w L fun l ↦ cond (Nat.beq A 1)
    (-(6 * fieldRadialExt D M F m l +
      (if 1 ≤ m then (2 * (m : ℤ) + 1) * fieldRadialExt D M F (m - 1) l else 0) -
      (2 * (m : ℤ) + 3) * fieldRadialExt D M F (m + 1) l))
    (fieldNumer D F A m l)

/-- The wide rows `32 c, …, 32 c + 31` of the array `A`, packed. -/
def fieldWideChunk (w D M L : ℕ) (F : Data.Field) (A c : ℕ) : ℕ :=
  packSlots (w * L) 32 fun i ↦ fieldWideRow w D M L F A (32 * c + i)

/-- The check that the rows `rad` and `sw` hold the exact numerators on the grid `2^D` of the
radial and swirl words of a field file: every word is finite and on the grid, and its slot of
width `w` is its numerator. -/
def fieldWordsCheck (w D M L : ℕ) (F : Data.Field) (rad sw : ℕ → ℕ) : Bool :=
  natAll M fun m ↦ natAll L fun l ↦
    gridSlotCheck w D (rad m) l (Data.word F.u1 m l) &&
      gridSlotCheck w D (sw m) l (Data.word F.u3 m l)

/-- A passing slot check gives the real value of the word as the stored numerator over `2^D`. -/
theorem cast_binary64DyadicValue_of_gridSlotCheck {w D x k word : ℕ}
    (h : gridSlotCheck w D x k word = true) :
    ((binary64DyadicValue word : ℚ) : ℝ) = (signedSlot w k x : ℝ) / 2 ^ D := by
  rw [binary64DyadicValue_eq_toRat_of_gridSlotCheck h,
    FloatLib.Numerics.Interval.BinaryGrid.toRat_eq_div]
  push_cast
  rfl

/-- **The rows of a field file are the coefficients of its field**: if the radial and swirl rows
pass `fieldWordsCheck` and the three arrays pass level 8's `fieldRowsCheck`, the rows satisfy
`FieldRows` for the field of the file read in boundary set 3. -/
theorem fieldRows_decaying {F : Data.Field} {M L D w d : ℕ} {rad pol sw : ℕ → ℕ}
    (h₁ : fieldWordsCheck w D M L F rad sw = true)
    (h₂ : fieldRowsCheck M L w d rad pol sw = true) :
    FieldRows (F.decaying M L) D w d rad pol sw := by
  have hm : ∀ (m : Fin M) (l : Fin L),
      gridSlotCheck w D (rad m) l (Data.word F.u1 m l) = true ∧
        gridSlotCheck w D (sw m) l (Data.word F.u3 m l) = true := by
    intro m l
    have := natAll_spec (natAll_spec h₁ m.isLt) l.isLt
    simpa only [Bool.and_eq_true] using this
  exact fieldRows_of_check (fun m l ↦ cast_binary64DyadicValue_of_gridSlotCheck (hm m l).1)
    (fun m l ↦ cast_binary64DyadicValue_of_gridSlotCheck (hm m l).2) h₂

end NavierStokes.Nonuniqueness.Exact
