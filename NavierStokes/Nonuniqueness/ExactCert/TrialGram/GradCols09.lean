/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.GradPrograms
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.Trial.GradPrograms

/-!
# The columns of the angular Gram matrix `9` of the gradient rows

## Motivation

The row Gram matrices of the gradients of the even inverse fields
(`Exact/Trial/GradRowPrograms.lean`) need the Gram matrix of level 8's angular rows of the kinds
`6` and `6` at the 613 nodes of the rule in `θ`. Which numbers are stored?

## The idea

The weights of the nodes are
the upper sine weights times the squares of the upper cosine words.
The 150 columns of the Gram matrix, divided by `2²¹⁸` and rounded, are computed once by
compiled code when this module is elaborated, eight columns to a chunk. Nothing in this module
checks them.

## Main results

* `trialGradChunk09_00` to `trialGradChunk09_18` (one example): the chunks of the columns.
* `trialGradChunks09` (one example): the list of the 19 chunks.

## Relations

`trialGradChunkOf` is that of `Exact/Trial/GradPrograms.lean`, where `trialGradColumnOf 9` says
what a column is meant to be. `GradColumns.lean` collects the eleven matrices. Level 8's twins
for the mass are `Profile/FiniteRank/EvenMass/Columns0.lean` to `Columns2.lean`.

## What stays open

That slot `t` of chunk `c` is `trialGradColumnOf 9 (8 c + t)`, and that the entries are at most
`2²¹⁶`, is not checked. Written by `Computation/Exact/generate-trial-grad.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The columns `0` to `7` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `0 + t`. Computed during elaboration. -/
def trialGradChunk09_00 : ℕ :=
  computed_nat% (trialGradChunkOf 9 0 8)

/-- The columns `8` to `15` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `8 + t`. Computed during elaboration. -/
def trialGradChunk09_01 : ℕ :=
  computed_nat% (trialGradChunkOf 9 1 8)

/-- The columns `16` to `23` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `16 + t`. Computed during elaboration. -/
def trialGradChunk09_02 : ℕ :=
  computed_nat% (trialGradChunkOf 9 2 8)

/-- The columns `24` to `31` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `24 + t`. Computed during elaboration. -/
def trialGradChunk09_03 : ℕ :=
  computed_nat% (trialGradChunkOf 9 3 8)

/-- The columns `32` to `39` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `32 + t`. Computed during elaboration. -/
def trialGradChunk09_04 : ℕ :=
  computed_nat% (trialGradChunkOf 9 4 8)

/-- The columns `40` to `47` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `40 + t`. Computed during elaboration. -/
def trialGradChunk09_05 : ℕ :=
  computed_nat% (trialGradChunkOf 9 5 8)

/-- The columns `48` to `55` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `48 + t`. Computed during elaboration. -/
def trialGradChunk09_06 : ℕ :=
  computed_nat% (trialGradChunkOf 9 6 8)

/-- The columns `56` to `63` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `56 + t`. Computed during elaboration. -/
def trialGradChunk09_07 : ℕ :=
  computed_nat% (trialGradChunkOf 9 7 8)

/-- The columns `64` to `71` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `64 + t`. Computed during elaboration. -/
def trialGradChunk09_08 : ℕ :=
  computed_nat% (trialGradChunkOf 9 8 8)

/-- The columns `72` to `79` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `72 + t`. Computed during elaboration. -/
def trialGradChunk09_09 : ℕ :=
  computed_nat% (trialGradChunkOf 9 9 8)

/-- The columns `80` to `87` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `80 + t`. Computed during elaboration. -/
def trialGradChunk09_10 : ℕ :=
  computed_nat% (trialGradChunkOf 9 10 8)

/-- The columns `88` to `95` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `88 + t`. Computed during elaboration. -/
def trialGradChunk09_11 : ℕ :=
  computed_nat% (trialGradChunkOf 9 11 8)

/-- The columns `96` to `103` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `96 + t`. Computed during elaboration. -/
def trialGradChunk09_12 : ℕ :=
  computed_nat% (trialGradChunkOf 9 12 8)

/-- The columns `104` to `111` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `104 + t`. Computed during elaboration. -/
def trialGradChunk09_13 : ℕ :=
  computed_nat% (trialGradChunkOf 9 13 8)

/-- The columns `112` to `119` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `112 + t`. Computed during elaboration. -/
def trialGradChunk09_14 : ℕ :=
  computed_nat% (trialGradChunkOf 9 14 8)

/-- The columns `120` to `127` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `120 + t`. Computed during elaboration. -/
def trialGradChunk09_15 : ℕ :=
  computed_nat% (trialGradChunkOf 9 15 8)

/-- The columns `128` to `135` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `128 + t`. Computed during elaboration. -/
def trialGradChunk09_16 : ℕ :=
  computed_nat% (trialGradChunkOf 9 16 8)

/-- The columns `136` to `143` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `136 + t`. Computed during elaboration. -/
def trialGradChunk09_17 : ℕ :=
  computed_nat% (trialGradChunkOf 9 17 8)

/-- The columns `144` to `149` of the angular Gram matrix `9`, slot `t` of width
`368 * 150` for the column `144 + t`. Computed during elaboration. -/
def trialGradChunk09_18 : ℕ :=
  computed_nat% (trialGradChunkOf 9 18 6)

/-- The 19 chunks of the columns of the angular Gram matrix `9`. -/
def trialGradChunks09 : List ℕ :=
  [trialGradChunk09_00, trialGradChunk09_01, trialGradChunk09_02, trialGradChunk09_03,
    trialGradChunk09_04, trialGradChunk09_05, trialGradChunk09_06, trialGradChunk09_07,
    trialGradChunk09_08, trialGradChunk09_09, trialGradChunk09_10, trialGradChunk09_11,
    trialGradChunk09_12, trialGradChunk09_13, trialGradChunk09_14, trialGradChunk09_15,
    trialGradChunk09_16, trialGradChunk09_17, trialGradChunk09_18]

end NavierStokes.Nonuniqueness.Exact.November
