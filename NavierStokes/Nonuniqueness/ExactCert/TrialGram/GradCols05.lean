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
# The columns of the angular Gram matrix `5` of the gradient rows

## Motivation

The row Gram matrices of the gradients of the even inverse fields
(`Exact/Trial/GradRowPrograms.lean`) need the Gram matrix of level 8's angular rows of the kinds
`2` and `1` at the 613 nodes of the rule in `θ`. Which numbers are stored?

## The idea

The weights of the nodes are
the upper sine weights.
The 150 columns of the Gram matrix, divided by `2⁹⁴` and rounded, are computed once by
compiled code when this module is elaborated, eight columns to a chunk. Nothing in this module
checks them.

## Main results

* `trialGradChunk05_00` to `trialGradChunk05_18` (one example): the chunks of the columns.
* `trialGradChunks05` (one example): the list of the 19 chunks.

## Relations

`trialGradChunkOf` is that of `Exact/Trial/GradPrograms.lean`, where `trialGradColumnOf 5` says
what a column is meant to be. `GradColumns.lean` collects the eleven matrices. Level 8's twins
for the mass are `Profile/FiniteRank/EvenMass/Columns0.lean` to `Columns2.lean`.

## What stays open

That slot `t` of chunk `c` is `trialGradColumnOf 5 (8 c + t)`, and that the entries are at most
`2²¹⁶`, is not checked. Written by `Computation/Exact/generate-trial-grad.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The columns `0` to `7` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `0 + t`. Computed during elaboration. -/
def trialGradChunk05_00 : ℕ :=
  computed_nat% (trialGradChunkOf 5 0 8)

/-- The columns `8` to `15` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `8 + t`. Computed during elaboration. -/
def trialGradChunk05_01 : ℕ :=
  computed_nat% (trialGradChunkOf 5 1 8)

/-- The columns `16` to `23` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `16 + t`. Computed during elaboration. -/
def trialGradChunk05_02 : ℕ :=
  computed_nat% (trialGradChunkOf 5 2 8)

/-- The columns `24` to `31` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `24 + t`. Computed during elaboration. -/
def trialGradChunk05_03 : ℕ :=
  computed_nat% (trialGradChunkOf 5 3 8)

/-- The columns `32` to `39` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `32 + t`. Computed during elaboration. -/
def trialGradChunk05_04 : ℕ :=
  computed_nat% (trialGradChunkOf 5 4 8)

/-- The columns `40` to `47` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `40 + t`. Computed during elaboration. -/
def trialGradChunk05_05 : ℕ :=
  computed_nat% (trialGradChunkOf 5 5 8)

/-- The columns `48` to `55` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `48 + t`. Computed during elaboration. -/
def trialGradChunk05_06 : ℕ :=
  computed_nat% (trialGradChunkOf 5 6 8)

/-- The columns `56` to `63` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `56 + t`. Computed during elaboration. -/
def trialGradChunk05_07 : ℕ :=
  computed_nat% (trialGradChunkOf 5 7 8)

/-- The columns `64` to `71` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `64 + t`. Computed during elaboration. -/
def trialGradChunk05_08 : ℕ :=
  computed_nat% (trialGradChunkOf 5 8 8)

/-- The columns `72` to `79` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `72 + t`. Computed during elaboration. -/
def trialGradChunk05_09 : ℕ :=
  computed_nat% (trialGradChunkOf 5 9 8)

/-- The columns `80` to `87` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `80 + t`. Computed during elaboration. -/
def trialGradChunk05_10 : ℕ :=
  computed_nat% (trialGradChunkOf 5 10 8)

/-- The columns `88` to `95` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `88 + t`. Computed during elaboration. -/
def trialGradChunk05_11 : ℕ :=
  computed_nat% (trialGradChunkOf 5 11 8)

/-- The columns `96` to `103` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `96 + t`. Computed during elaboration. -/
def trialGradChunk05_12 : ℕ :=
  computed_nat% (trialGradChunkOf 5 12 8)

/-- The columns `104` to `111` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `104 + t`. Computed during elaboration. -/
def trialGradChunk05_13 : ℕ :=
  computed_nat% (trialGradChunkOf 5 13 8)

/-- The columns `112` to `119` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `112 + t`. Computed during elaboration. -/
def trialGradChunk05_14 : ℕ :=
  computed_nat% (trialGradChunkOf 5 14 8)

/-- The columns `120` to `127` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `120 + t`. Computed during elaboration. -/
def trialGradChunk05_15 : ℕ :=
  computed_nat% (trialGradChunkOf 5 15 8)

/-- The columns `128` to `135` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `128 + t`. Computed during elaboration. -/
def trialGradChunk05_16 : ℕ :=
  computed_nat% (trialGradChunkOf 5 16 8)

/-- The columns `136` to `143` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `136 + t`. Computed during elaboration. -/
def trialGradChunk05_17 : ℕ :=
  computed_nat% (trialGradChunkOf 5 17 8)

/-- The columns `144` to `149` of the angular Gram matrix `5`, slot `t` of width
`368 * 150` for the column `144 + t`. Computed during elaboration. -/
def trialGradChunk05_18 : ℕ :=
  computed_nat% (trialGradChunkOf 5 18 6)

/-- The 19 chunks of the columns of the angular Gram matrix `5`. -/
def trialGradChunks05 : List ℕ :=
  [trialGradChunk05_00, trialGradChunk05_01, trialGradChunk05_02, trialGradChunk05_03,
    trialGradChunk05_04, trialGradChunk05_05, trialGradChunk05_06, trialGradChunk05_07,
    trialGradChunk05_08, trialGradChunk05_09, trialGradChunk05_10, trialGradChunk05_11,
    trialGradChunk05_12, trialGradChunk05_13, trialGradChunk05_14, trialGradChunk05_15,
    trialGradChunk05_16, trialGradChunk05_17, trialGradChunk05_18]

end NavierStokes.Nonuniqueness.Exact.November
