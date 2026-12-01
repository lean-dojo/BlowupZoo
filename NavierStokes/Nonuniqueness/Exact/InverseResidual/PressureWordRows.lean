/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WordRows

/-!
# The pressure of a field file as rows of exact numerators

## Motivation

The rows of the radial and the swirl array of a field file are tested against the words of the
file by `fieldWordsCheck`, which does not read the pressure array. The operator rows of (4.77)
of arXiv:2509.25116v3 (p. 43) need the pressure of the 18 even inverse fields. How does the
kernel know that stored rows hold the pressure words of a file, when the rows of several files
lie side by side?

## The idea

The same finite test as for the velocity, slot by slot (`CAS.Numerics.gridSlotCheck`): the word
is finite, it lies on the grid `2^D`, and the slot `off + l` of the row `m` is its numerator.
The offset `off` places the `L` slots of one file inside a row that holds several files.

## Main results

All for every field file, all sizes `M`, `L`, every grid `2^D`, slot width `w` and offset
(scope: all).

* `pressWordsCheck`: the finite test.
* `cast_value_of_pressWordsCheck`: a passed test gives the value of each pressure word as its
  signed slot over `2^D`.

## Relations

`fieldWordsCheck`, `cast_binary64DyadicValue_of_gridSlotCheck`
(`ExactCert/Interaction/WordRows.lean`); `Data.value` (`Exact/Data/Layout.lean`). The pressure
coefficient of `Data.Field.decaying` (`Exact/Candidates/InverseEven.lean`) is `Data.value F.p m
l`. The test is run for the 18 even inverse fields in `ExactCert/OperatorRows/`.

## What stays open

Nothing here. This module is a candidate for `ExactCert/Interaction/WordRows.lean`, next to
the test of the velocity arrays.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact

open CAS.Numerics

/-- The check that the slots `off, …, off + L - 1` of the rows `pr m`, `m < M`, hold the exact
numerators on the grid `2^D` of the pressure words of a field file: every word is finite and on
the grid, and its slot of width `w` is its numerator. -/
def pressWordsCheck (w D M L off : ℕ) (F : Data.Field) (pr : ℕ → ℕ) : Bool :=
  natAll M fun m ↦ natAll L fun l ↦
    gridSlotCheck w D (pr m) (Nat.add off l) (Data.word F.p m l)

/-- **A passed pressure check gives the pressure words as slots**, for every field file: the
value of the entry `(m, l)` of the pressure array is the signed slot `off + l` of the row `m`
over `2^D`. -/
theorem cast_value_of_pressWordsCheck {w D M L off : ℕ} {F : Data.Field} {pr : ℕ → ℕ}
    (h : pressWordsCheck w D M L off F pr = true) {m l : ℕ} (hm : m < M) (hl : l < L) :
    ((Data.value F.p m l : ℚ) : ℝ) = (signedSlot w (off + l) (pr m) : ℝ) / 2 ^ D :=
  cast_binary64DyadicValue_of_gridSlotCheck (natAll_spec (natAll_spec h hm) hl)

end NavierStokes.Nonuniqueness.Exact
