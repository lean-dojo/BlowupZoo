/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Data.Layout
public import CAS.Numerics.Binary64Grid
public import CAS.Numerics.MatrixPositivity

/-!
# The programs of the capture certificate that read the stored eigenvectors

## Motivation

The tests (4.74) and (4.75) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) use the stored
eigenvectors and eigenvalues of `eig.mat`, which are binary64 numbers. The matrix certificate
reads them as integers on a binary grid. Which program turns a row of words into such integers,
and which finite test shows that nothing was rounded?

## The idea

A binary64 number is an integer over a power of two. `gridRow` computes, for a row of a table
of words, the numerators on the grid `2⁻ᴰ` in signed slots of `w` bits. `storedRowCheck` is the
finite test that a stored row is this row with no rounding: every word is a finite number on
the grid, its numerator fits the slot, and the slot holds it. This module has the two
definitions only, so that a certificate module depends on them and not on the proofs.

## Main results

Definitions only (scope: all tables, widths, grids and row lengths).

* `gridRow`: the row of numerators of a row of words.
* `storedRowCheck`: the finite test of a stored row.

## Relations

`Capture/Grid.lean` proves what a passing test gives. The decoding is SymLean's
`decodeWordToGrid` with `gridSlotCheck` (`CAS/Numerics/Binary64Grid.lean`); a word is read by
`Data.word`, which undoes the flipped top bit of the stored slot. SymLean's `gridRowCheck` is
the same test for a row whose words are stored as they are; the tables of `Exact/Data/` store
them with the top bit flipped, so the test here flips it back. The coefficient rows of the
compensation matrix, `wideRow` and `wideRowCheck` of `Pairing/Programs.lean`, are the case of
`150` slots of `222` bits on the grid `2⁻¹²⁸` with one more test, the bound `1` of the numbers
(`Capture/Grid.lean`, `wideRow_eq_gridRow`).

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

open CAS.Numerics

namespace NavierStokes.Nonuniqueness.Exact.Ball.Capture

/-- The row `m` of a table of binary64 words as numerators on the grid `2 ^ (-D)`, rounded
toward zero, in `L` signed slots of `w` bits. They are exact when the words lie on the grid. -/
def gridRow (w D L : ℕ) (rows : ℕ → ℕ) (m : ℕ) : ℕ :=
  biasedPack w L fun l ↦ decodeWordToGrid D (Data.word rows m l)

/-- The test that `lit` is the row of numerators of the packed row `row` of `L` stored words:
every word is a finite number on the grid `2 ^ (-D)` whose numerator fits a signed slot of `w`
bits and is in its slot. -/
def storedRowCheck (w D L : ℕ) (row lit : ℕ) : Bool :=
  natAll L fun l ↦ gridSlotCheck w D lit l (Nat.xor (slot 64 l row) 9223372036854775808)

end NavierStokes.Nonuniqueness.Exact.Ball.Capture
