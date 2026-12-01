/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part5
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 91 to 102 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile91_cert` to `oddTile102_cert` (one example each, the November `Q`): the
  literal is the tile program, every block passed its checks, and its angular rows are stored.

## Relations

`tileCert`, `tileInput`, `tileCheck` (`Exact/Ball/Pairing/Programs.lean`); `gNode` (`Nodes.lean`);
level 8's layout `oddTileS`, `oddTileD`, `oddTileW`, `oddTileRow`, `oddTileL`,
`oddTileIdx`. `OddTiles.lean` collects the tiles.
The import of an earlier part only orders the checks.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The certified block outputs of tile `91` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile91 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 91) (oddTileD 91) (oddTileW 91) oddNodeRowE
    (oddGroup (oddTileRow 91))
    (tileInput angular oddGroup (oddTileRow 91) (oddTileL 91) (oddTileIdx 91)))

/-- Tile `91` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile91_cert : oddTile91 =
    tileCert gNode (oddTileS 91) (oddTileD 91) (oddTileW 91) oddNodeRowE
    (oddGroup (oddTileRow 91))
    (tileInput angular oddGroup (oddTileRow 91) (oddTileL 91) (oddTileIdx 91)) ∧
    tileCheck angular (oddTileL 91) (oddTileW 91)
      (oddGroup (oddTileRow 91)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 91)))
      oddTile91 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `92` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile92 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 92) (oddTileD 92) (oddTileW 92) oddNodeRowE
    (oddGroup (oddTileRow 92))
    (tileInput angular oddGroup (oddTileRow 92) (oddTileL 92) (oddTileIdx 92)))

/-- Tile `92` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile92_cert : oddTile92 =
    tileCert gNode (oddTileS 92) (oddTileD 92) (oddTileW 92) oddNodeRowE
    (oddGroup (oddTileRow 92))
    (tileInput angular oddGroup (oddTileRow 92) (oddTileL 92) (oddTileIdx 92)) ∧
    tileCheck angular (oddTileL 92) (oddTileW 92)
      (oddGroup (oddTileRow 92)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 92)))
      oddTile92 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `93` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile93 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 93) (oddTileD 93) (oddTileW 93) oddNodeRowE
    (oddGroup (oddTileRow 93))
    (tileInput angular oddGroup (oddTileRow 93) (oddTileL 93) (oddTileIdx 93)))

/-- Tile `93` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile93_cert : oddTile93 =
    tileCert gNode (oddTileS 93) (oddTileD 93) (oddTileW 93) oddNodeRowE
    (oddGroup (oddTileRow 93))
    (tileInput angular oddGroup (oddTileRow 93) (oddTileL 93) (oddTileIdx 93)) ∧
    tileCheck angular (oddTileL 93) (oddTileW 93)
      (oddGroup (oddTileRow 93)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 93)))
      oddTile93 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `94` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile94 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 94) (oddTileD 94) (oddTileW 94) oddNodeRowE
    (oddGroup (oddTileRow 94))
    (tileInput angular oddGroup (oddTileRow 94) (oddTileL 94) (oddTileIdx 94)))

/-- Tile `94` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile94_cert : oddTile94 =
    tileCert gNode (oddTileS 94) (oddTileD 94) (oddTileW 94) oddNodeRowE
    (oddGroup (oddTileRow 94))
    (tileInput angular oddGroup (oddTileRow 94) (oddTileL 94) (oddTileIdx 94)) ∧
    tileCheck angular (oddTileL 94) (oddTileW 94)
      (oddGroup (oddTileRow 94)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 94)))
      oddTile94 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `95` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile95 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 95) (oddTileD 95) (oddTileW 95) oddNodeRowE
    (oddGroup (oddTileRow 95))
    (tileInput angular oddGroup (oddTileRow 95) (oddTileL 95) (oddTileIdx 95)))

/-- Tile `95` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile95_cert : oddTile95 =
    tileCert gNode (oddTileS 95) (oddTileD 95) (oddTileW 95) oddNodeRowE
    (oddGroup (oddTileRow 95))
    (tileInput angular oddGroup (oddTileRow 95) (oddTileL 95) (oddTileIdx 95)) ∧
    tileCheck angular (oddTileL 95) (oddTileW 95)
      (oddGroup (oddTileRow 95)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 95)))
      oddTile95 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `96` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile96 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 96) (oddTileD 96) (oddTileW 96) oddNodeRowE
    (oddGroup (oddTileRow 96))
    (tileInput angular oddGroup (oddTileRow 96) (oddTileL 96) (oddTileIdx 96)))

/-- Tile `96` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile96_cert : oddTile96 =
    tileCert gNode (oddTileS 96) (oddTileD 96) (oddTileW 96) oddNodeRowE
    (oddGroup (oddTileRow 96))
    (tileInput angular oddGroup (oddTileRow 96) (oddTileL 96) (oddTileIdx 96)) ∧
    tileCheck angular (oddTileL 96) (oddTileW 96)
      (oddGroup (oddTileRow 96)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 96)))
      oddTile96 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `97` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile97 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 97) (oddTileD 97) (oddTileW 97) oddNodeRowE
    (oddGroup (oddTileRow 97))
    (tileInput angular oddGroup (oddTileRow 97) (oddTileL 97) (oddTileIdx 97)))

/-- Tile `97` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile97_cert : oddTile97 =
    tileCert gNode (oddTileS 97) (oddTileD 97) (oddTileW 97) oddNodeRowE
    (oddGroup (oddTileRow 97))
    (tileInput angular oddGroup (oddTileRow 97) (oddTileL 97) (oddTileIdx 97)) ∧
    tileCheck angular (oddTileL 97) (oddTileW 97)
      (oddGroup (oddTileRow 97)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 97)))
      oddTile97 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `98` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile98 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 98) (oddTileD 98) (oddTileW 98) oddNodeRowE
    (oddGroup (oddTileRow 98))
    (tileInput angular oddGroup (oddTileRow 98) (oddTileL 98) (oddTileIdx 98)))

/-- Tile `98` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile98_cert : oddTile98 =
    tileCert gNode (oddTileS 98) (oddTileD 98) (oddTileW 98) oddNodeRowE
    (oddGroup (oddTileRow 98))
    (tileInput angular oddGroup (oddTileRow 98) (oddTileL 98) (oddTileIdx 98)) ∧
    tileCheck angular (oddTileL 98) (oddTileW 98)
      (oddGroup (oddTileRow 98)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 98)))
      oddTile98 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `99` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile99 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 99) (oddTileD 99) (oddTileW 99) oddNodeRowE
    (oddGroup (oddTileRow 99))
    (tileInput angular oddGroup (oddTileRow 99) (oddTileL 99) (oddTileIdx 99)))

/-- Tile `99` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile99_cert : oddTile99 =
    tileCert gNode (oddTileS 99) (oddTileD 99) (oddTileW 99) oddNodeRowE
    (oddGroup (oddTileRow 99))
    (tileInput angular oddGroup (oddTileRow 99) (oddTileL 99) (oddTileIdx 99)) ∧
    tileCheck angular (oddTileL 99) (oddTileW 99)
      (oddGroup (oddTileRow 99)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 99)))
      oddTile99 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `100` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile100 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 100) (oddTileD 100) (oddTileW 100) oddNodeRowE
    (oddGroup (oddTileRow 100))
    (tileInput angular oddGroup (oddTileRow 100) (oddTileL 100) (oddTileIdx 100)))

/-- Tile `100` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile100_cert : oddTile100 =
    tileCert gNode (oddTileS 100) (oddTileD 100) (oddTileW 100) oddNodeRowE
    (oddGroup (oddTileRow 100))
    (tileInput angular oddGroup (oddTileRow 100) (oddTileL 100) (oddTileIdx 100)) ∧
    tileCheck angular (oddTileL 100) (oddTileW 100)
      (oddGroup (oddTileRow 100)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 100)))
      oddTile100 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `101` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile101 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 101) (oddTileD 101) (oddTileW 101) oddNodeRowE
    (oddGroup (oddTileRow 101))
    (tileInput angular oddGroup (oddTileRow 101) (oddTileL 101) (oddTileIdx 101)))

/-- Tile `101` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile101_cert : oddTile101 =
    tileCert gNode (oddTileS 101) (oddTileD 101) (oddTileW 101) oddNodeRowE
    (oddGroup (oddTileRow 101))
    (tileInput angular oddGroup (oddTileRow 101) (oddTileL 101) (oddTileIdx 101)) ∧
    tileCheck angular (oddTileL 101) (oddTileW 101)
      (oddGroup (oddTileRow 101)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 101)))
      oddTile101 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `102` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile102 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 102) (oddTileD 102) (oddTileW 102) oddNodeRowE
    (oddGroup (oddTileRow 102))
    (tileInput angular oddGroup (oddTileRow 102) (oddTileL 102) (oddTileIdx 102)))

/-- Tile `102` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile102_cert : oddTile102 =
    tileCert gNode (oddTileS 102) (oddTileD 102) (oddTileW 102) oddNodeRowE
    (oddGroup (oddTileRow 102))
    (tileInput angular oddGroup (oddTileRow 102) (oddTileL 102) (oddTileIdx 102)) ∧
    tileCheck angular (oddTileL 102) (oddTileW 102)
      (oddGroup (oddTileRow 102)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 102)))
      oddTile102 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
