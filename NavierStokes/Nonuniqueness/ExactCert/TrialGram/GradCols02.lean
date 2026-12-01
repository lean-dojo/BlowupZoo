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
# The columns of the angular Gram matrix `2` of the gradient rows

## Motivation

The row Gram matrices of the gradients of the even inverse fields
(`Exact/Trial/GradRowPrograms.lean`) need the Gram matrix of level 8's angular rows of the kinds
`4` and `4` at the 613 nodes of the rule in `θ`. Which numbers are stored?

## The idea

The weights of the nodes are
the upper sine weights.
The 150 columns of the Gram matrix, divided by `2⁹⁴` and rounded, are computed once by
compiled code when this module is elaborated, eight columns to a chunk. Nothing in this module
checks them.

## Main results

* `trialGradChunk02_00` to `trialGradChunk02_18` (one example): the chunks of the columns.
* `trialGradChunks02` (one example): the list of the 19 chunks.

## Relations

`trialGradChunkOf` is that of `Exact/Trial/GradPrograms.lean`, where `trialGradColumnOf 2` says
what a column is meant to be. `GradColumns.lean` collects the eleven matrices. Level 8's twins
for the mass are `Profile/FiniteRank/EvenMass/Columns0.lean` to `Columns2.lean`.

## What stays open

That slot `t` of chunk `c` is `trialGradColumnOf 2 (8 c + t)`, and that the entries are at most
`2²¹⁶`, is not checked. Written by `Computation/Exact/generate-trial-grad.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The columns `0` to `7` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `0 + t`. Computed during elaboration. -/
def trialGradChunk02_00 : ℕ :=
  computed_nat% (trialGradChunkOf 2 0 8)

/-- The columns `8` to `15` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `8 + t`. Computed during elaboration. -/
def trialGradChunk02_01 : ℕ :=
  computed_nat% (trialGradChunkOf 2 1 8)

/-- The columns `16` to `23` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `16 + t`. Computed during elaboration. -/
def trialGradChunk02_02 : ℕ :=
  computed_nat% (trialGradChunkOf 2 2 8)

/-- The columns `24` to `31` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `24 + t`. Computed during elaboration. -/
def trialGradChunk02_03 : ℕ :=
  computed_nat% (trialGradChunkOf 2 3 8)

/-- The columns `32` to `39` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `32 + t`. Computed during elaboration. -/
def trialGradChunk02_04 : ℕ :=
  computed_nat% (trialGradChunkOf 2 4 8)

/-- The columns `40` to `47` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `40 + t`. Computed during elaboration. -/
def trialGradChunk02_05 : ℕ :=
  computed_nat% (trialGradChunkOf 2 5 8)

/-- The columns `48` to `55` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `48 + t`. Computed during elaboration. -/
def trialGradChunk02_06 : ℕ :=
  computed_nat% (trialGradChunkOf 2 6 8)

/-- The columns `56` to `63` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `56 + t`. Computed during elaboration. -/
def trialGradChunk02_07 : ℕ :=
  computed_nat% (trialGradChunkOf 2 7 8)

/-- The columns `64` to `71` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `64 + t`. Computed during elaboration. -/
def trialGradChunk02_08 : ℕ :=
  computed_nat% (trialGradChunkOf 2 8 8)

/-- The columns `72` to `79` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `72 + t`. Computed during elaboration. -/
def trialGradChunk02_09 : ℕ :=
  computed_nat% (trialGradChunkOf 2 9 8)

/-- The columns `80` to `87` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `80 + t`. Computed during elaboration. -/
def trialGradChunk02_10 : ℕ :=
  computed_nat% (trialGradChunkOf 2 10 8)

/-- The columns `88` to `95` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `88 + t`. Computed during elaboration. -/
def trialGradChunk02_11 : ℕ :=
  computed_nat% (trialGradChunkOf 2 11 8)

/-- The columns `96` to `103` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `96 + t`. Computed during elaboration. -/
def trialGradChunk02_12 : ℕ :=
  computed_nat% (trialGradChunkOf 2 12 8)

/-- The columns `104` to `111` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `104 + t`. Computed during elaboration. -/
def trialGradChunk02_13 : ℕ :=
  computed_nat% (trialGradChunkOf 2 13 8)

/-- The columns `112` to `119` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `112 + t`. Computed during elaboration. -/
def trialGradChunk02_14 : ℕ :=
  computed_nat% (trialGradChunkOf 2 14 8)

/-- The columns `120` to `127` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `120 + t`. Computed during elaboration. -/
def trialGradChunk02_15 : ℕ :=
  computed_nat% (trialGradChunkOf 2 15 8)

/-- The columns `128` to `135` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `128 + t`. Computed during elaboration. -/
def trialGradChunk02_16 : ℕ :=
  computed_nat% (trialGradChunkOf 2 16 8)

/-- The columns `136` to `143` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `136 + t`. Computed during elaboration. -/
def trialGradChunk02_17 : ℕ :=
  computed_nat% (trialGradChunkOf 2 17 8)

/-- The columns `144` to `149` of the angular Gram matrix `2`, slot `t` of width
`368 * 150` for the column `144 + t`. Computed during elaboration. -/
def trialGradChunk02_18 : ℕ :=
  computed_nat% (trialGradChunkOf 2 18 6)

/-- The 19 chunks of the columns of the angular Gram matrix `2`. -/
def trialGradChunks02 : List ℕ :=
  [trialGradChunk02_00, trialGradChunk02_01, trialGradChunk02_02, trialGradChunk02_03,
    trialGradChunk02_04, trialGradChunk02_05, trialGradChunk02_06, trialGradChunk02_07,
    trialGradChunk02_08, trialGradChunk02_09, trialGradChunk02_10, trialGradChunk02_11,
    trialGradChunk02_12, trialGradChunk02_13, trialGradChunk02_14, trialGradChunk02_15,
    trialGradChunk02_16, trialGradChunk02_17, trialGradChunk02_18]

end NavierStokes.Nonuniqueness.Exact.November
