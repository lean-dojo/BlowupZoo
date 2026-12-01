/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.DataRows

/-!
# The data rows of the stored odd layout

## Motivation

The row program of the eigenpair residual reads the stored eigenfunction as packed rows of
numerators on the grid `2^-120`. The stored layout treats the first angular column apart, and
its polar coefficients are not in the file: they are the overwrite of the radial ones by the
divergence relation. Which natural-number programs produce the rows?

## The idea

Each row has a definition that compiled code evaluates once, when the module that stores the
row is elaborated.

* `laterRowOf`: the `L` words of a radial row as truncated numerators, with slot `0` set to the
  biased zero. These are the columns `l ≥ 1`.
* `oddPolarRoundRowOf`: the polar row `m` of the columns `l ≥ 1`, from the stored radial rows.
  With `μ_l = (2l+1)(2l+2)` the polar coefficient is
  `((2m+3) a_{m+1} - 6 a_m - (2m+1) a_{m-1}) / (4 μ_l)`, rounded to the nearest integer; rows
  outside `0 ≤ i < M` count as zero.
* `firstRowOf`: the first word of a radial row as a row of one slot. This is column 0.
* `firstPolarRoundRowOf`: the polar number `m` of column 0, from the stored rows of one slot:
  `((m+1) a_{m+1} - 3 a_m - m a_{m-1}) / 4`, rounded to the nearest integer.

## Main results

All for every number of modes and all words (scope: all).

* `laterRowOf`, `oddPolarRoundRowOf`: the rows of the columns `l ≥ 1`.
* `firstRowOf`, `firstPolarRoundRowOf`: the rows of column 0.

## Relations

These are the twins of `truncRowOf` and `polarRoundRowOf` of `Residual.DataRows` for the layout
`Eigenpair.CandidateCoefficients`. The swirl and pressure rows of the stored eigenfunction are
`truncRowOf` as it is. The two stencils are those of the Python mirror, `later_polar` and
`first_polar` in `Computation/Exact/generate-eigen-residual.py`. The stored rows of the
November eigenpair are in `EigenResidual.EigenRadRows`, `EigenPolRows`, `EigenA0Rows` and
`EigenB0Rows`.

## What stays open

Nothing is proved here. The rounded polar rows are compared with the overwrite of
`Eigenpair.CandidateCoefficients` in `EigenResidual.LaterPolarRound` and `LaterPolarData` (the
columns `l ≥ 1`) and in `EigenResidual.FirstPolarRound` and `FirstPolarData` (column 0).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics NavierStokes.SpectralProfile

/-! ### The columns `l ≥ 1` -/

/-- The `L` words `word l` of a radial row as numerators on the grid `2^-120`, rounded toward
zero, in biased slots of width 224, with slot `0` set to the biased zero: the row without its
first column. -/
def laterRowOf (L : ℕ) (word : ℕ → ℕ) : ℕ :=
  packSlots 224 L fun l ↦ cond (Nat.beq l 0) (slotBias 224) (biasedGridWord 224 120 (word l))

/-- The polar row `m` of the columns `l ≥ 1` from the radial rows `row` (with `M` rows of `L`
slots): `((2m+3) x_(m+1) - 6 x_m - (2m+1) x_(m-1)) / (4 μ_l)` with `μ_l = (2l+1)(2l+2)`, rounded
to the nearest integer, in biased slots. Rows outside `0 ≤ i < M` count as zero, and slot `0`
is the biased zero. The three radial rows are read once. -/
def oddPolarRoundRowOf (L M : ℕ) (row : ℕ → ℕ) (m : ℕ) : ℕ :=
  let r₀ := row (m - 1)
  let r₁ := row m
  let r₂ := row (m + 1)
  packSlots 224 L fun l ↦
    let X : ℕ → ℕ → ℤ := fun i r ↦
      ((cond (Nat.blt i M) (slot 224 l r) (slotBias 224) : ℕ) : ℤ) - slotBias 224
    let μ : ℤ := (2 * l + 1) * (2 * l + 2)
    let N : ℤ := (2 * m + 3) * X (m + 1) r₂ - 6 * X m r₁ -
      (2 * m + 1) * cond (Nat.beq m 0) (0 : ℤ) (X (m - 1) r₀)
    cond (Nat.beq l 0) (slotBias 224) (Int.toNat ((N + 2 * μ) / (4 * μ) + slotBias 224))

/-! ### Column 0 -/

/-- The first word of a radial row as a numerator on the grid `2^-120`, rounded toward zero and
biased: a row of one slot of width 224. -/
def firstRowOf (word : ℕ → ℕ) : ℕ := biasedGridWord 224 120 (word 0)

/-- The polar number `m` of column 0 from the rows `row` of one slot (`M` rows):
`((m+1) x_(m+1) - 3 x_m - m x_(m-1)) / 4`, rounded to the nearest integer and biased. Rows
outside `0 ≤ i < M` count as zero. -/
def firstPolarRoundRowOf (M : ℕ) (row : ℕ → ℕ) (m : ℕ) : ℕ :=
  let X : ℕ → ℤ := fun i ↦
    ((cond (Nat.blt i M) (row i) (slotBias 224) : ℕ) : ℤ) - slotBias 224
  let N : ℤ := (m + 1) * X (m + 1) - 3 * X m - m * X (m - 1)
  Int.toNat ((N + 2) / 4 + slotBias 224)

end NavierStokes.Nonuniqueness.Exact.EigenResidual
