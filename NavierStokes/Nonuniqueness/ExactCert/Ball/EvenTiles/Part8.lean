/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part5
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 92 to 103 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile92_cert` to `evenTile103_cert` (one example each, the November `Q`): the
  literal is the tile program, every block passed its checks, and its angular rows are stored.

## Relations

`tileCert`, `tileInput`, `tileCheck` (`Exact/Ball/Pairing/Programs.lean`); `gNode` (`Nodes.lean`);
level 8's layout `evenTileS`, `evenTileD`, `evenTileW`, `evenTileRow`, `evenTileL`,
`evenTileIdx`. `EvenTiles.lean` collects the tiles.
The import of an earlier part only orders the checks.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The certified block outputs of tile `92` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile92 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 92) (evenTileD 92) (evenTileW 92) evenNodeRowE
    (evenGroup (evenTileRow 92))
    (tileInput angular evenGroup (evenTileRow 92) (evenTileL 92) (evenTileIdx 92)))

/-- Tile `92` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile92_cert : evenTile92 =
    tileCert gNode (evenTileS 92) (evenTileD 92) (evenTileW 92) evenNodeRowE
    (evenGroup (evenTileRow 92))
    (tileInput angular evenGroup (evenTileRow 92) (evenTileL 92) (evenTileIdx 92)) ∧
    tileCheck angular (evenTileL 92) (evenTileW 92)
      (evenGroup (evenTileRow 92)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 92)))
      evenTile92 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `93` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile93 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 93) (evenTileD 93) (evenTileW 93) evenNodeRowE
    (evenGroup (evenTileRow 93))
    (tileInput angular evenGroup (evenTileRow 93) (evenTileL 93) (evenTileIdx 93)))

/-- Tile `93` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile93_cert : evenTile93 =
    tileCert gNode (evenTileS 93) (evenTileD 93) (evenTileW 93) evenNodeRowE
    (evenGroup (evenTileRow 93))
    (tileInput angular evenGroup (evenTileRow 93) (evenTileL 93) (evenTileIdx 93)) ∧
    tileCheck angular (evenTileL 93) (evenTileW 93)
      (evenGroup (evenTileRow 93)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 93)))
      evenTile93 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `94` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile94 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 94) (evenTileD 94) (evenTileW 94) evenNodeRowE
    (evenGroup (evenTileRow 94))
    (tileInput angular evenGroup (evenTileRow 94) (evenTileL 94) (evenTileIdx 94)))

/-- Tile `94` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile94_cert : evenTile94 =
    tileCert gNode (evenTileS 94) (evenTileD 94) (evenTileW 94) evenNodeRowE
    (evenGroup (evenTileRow 94))
    (tileInput angular evenGroup (evenTileRow 94) (evenTileL 94) (evenTileIdx 94)) ∧
    tileCheck angular (evenTileL 94) (evenTileW 94)
      (evenGroup (evenTileRow 94)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 94)))
      evenTile94 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `95` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile95 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 95) (evenTileD 95) (evenTileW 95) evenNodeRowE
    (evenGroup (evenTileRow 95))
    (tileInput angular evenGroup (evenTileRow 95) (evenTileL 95) (evenTileIdx 95)))

/-- Tile `95` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile95_cert : evenTile95 =
    tileCert gNode (evenTileS 95) (evenTileD 95) (evenTileW 95) evenNodeRowE
    (evenGroup (evenTileRow 95))
    (tileInput angular evenGroup (evenTileRow 95) (evenTileL 95) (evenTileIdx 95)) ∧
    tileCheck angular (evenTileL 95) (evenTileW 95)
      (evenGroup (evenTileRow 95)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 95)))
      evenTile95 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `96` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile96 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 96) (evenTileD 96) (evenTileW 96) evenNodeRowE
    (evenGroup (evenTileRow 96))
    (tileInput angular evenGroup (evenTileRow 96) (evenTileL 96) (evenTileIdx 96)))

/-- Tile `96` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile96_cert : evenTile96 =
    tileCert gNode (evenTileS 96) (evenTileD 96) (evenTileW 96) evenNodeRowE
    (evenGroup (evenTileRow 96))
    (tileInput angular evenGroup (evenTileRow 96) (evenTileL 96) (evenTileIdx 96)) ∧
    tileCheck angular (evenTileL 96) (evenTileW 96)
      (evenGroup (evenTileRow 96)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 96)))
      evenTile96 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `97` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile97 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 97) (evenTileD 97) (evenTileW 97) evenNodeRowE
    (evenGroup (evenTileRow 97))
    (tileInput angular evenGroup (evenTileRow 97) (evenTileL 97) (evenTileIdx 97)))

/-- Tile `97` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile97_cert : evenTile97 =
    tileCert gNode (evenTileS 97) (evenTileD 97) (evenTileW 97) evenNodeRowE
    (evenGroup (evenTileRow 97))
    (tileInput angular evenGroup (evenTileRow 97) (evenTileL 97) (evenTileIdx 97)) ∧
    tileCheck angular (evenTileL 97) (evenTileW 97)
      (evenGroup (evenTileRow 97)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 97)))
      evenTile97 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `98` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile98 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 98) (evenTileD 98) (evenTileW 98) evenNodeRowE
    (evenGroup (evenTileRow 98))
    (tileInput angular evenGroup (evenTileRow 98) (evenTileL 98) (evenTileIdx 98)))

/-- Tile `98` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile98_cert : evenTile98 =
    tileCert gNode (evenTileS 98) (evenTileD 98) (evenTileW 98) evenNodeRowE
    (evenGroup (evenTileRow 98))
    (tileInput angular evenGroup (evenTileRow 98) (evenTileL 98) (evenTileIdx 98)) ∧
    tileCheck angular (evenTileL 98) (evenTileW 98)
      (evenGroup (evenTileRow 98)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 98)))
      evenTile98 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `99` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile99 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 99) (evenTileD 99) (evenTileW 99) evenNodeRowE
    (evenGroup (evenTileRow 99))
    (tileInput angular evenGroup (evenTileRow 99) (evenTileL 99) (evenTileIdx 99)))

/-- Tile `99` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile99_cert : evenTile99 =
    tileCert gNode (evenTileS 99) (evenTileD 99) (evenTileW 99) evenNodeRowE
    (evenGroup (evenTileRow 99))
    (tileInput angular evenGroup (evenTileRow 99) (evenTileL 99) (evenTileIdx 99)) ∧
    tileCheck angular (evenTileL 99) (evenTileW 99)
      (evenGroup (evenTileRow 99)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 99)))
      evenTile99 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `100` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile100 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 100) (evenTileD 100) (evenTileW 100) evenNodeRowE
    (evenGroup (evenTileRow 100))
    (tileInput angular evenGroup (evenTileRow 100) (evenTileL 100) (evenTileIdx 100)))

/-- Tile `100` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile100_cert : evenTile100 =
    tileCert gNode (evenTileS 100) (evenTileD 100) (evenTileW 100) evenNodeRowE
    (evenGroup (evenTileRow 100))
    (tileInput angular evenGroup (evenTileRow 100) (evenTileL 100) (evenTileIdx 100)) ∧
    tileCheck angular (evenTileL 100) (evenTileW 100)
      (evenGroup (evenTileRow 100)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 100)))
      evenTile100 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `101` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile101 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 101) (evenTileD 101) (evenTileW 101) evenNodeRowE
    (evenGroup (evenTileRow 101))
    (tileInput angular evenGroup (evenTileRow 101) (evenTileL 101) (evenTileIdx 101)))

/-- Tile `101` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile101_cert : evenTile101 =
    tileCert gNode (evenTileS 101) (evenTileD 101) (evenTileW 101) evenNodeRowE
    (evenGroup (evenTileRow 101))
    (tileInput angular evenGroup (evenTileRow 101) (evenTileL 101) (evenTileIdx 101)) ∧
    tileCheck angular (evenTileL 101) (evenTileW 101)
      (evenGroup (evenTileRow 101)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 101)))
      evenTile101 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `102` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile102 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 102) (evenTileD 102) (evenTileW 102) evenNodeRowE
    (evenGroup (evenTileRow 102))
    (tileInput angular evenGroup (evenTileRow 102) (evenTileL 102) (evenTileIdx 102)))

/-- Tile `102` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile102_cert : evenTile102 =
    tileCert gNode (evenTileS 102) (evenTileD 102) (evenTileW 102) evenNodeRowE
    (evenGroup (evenTileRow 102))
    (tileInput angular evenGroup (evenTileRow 102) (evenTileL 102) (evenTileIdx 102)) ∧
    tileCheck angular (evenTileL 102) (evenTileW 102)
      (evenGroup (evenTileRow 102)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 102)))
      evenTile102 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `103` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile103 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 103) (evenTileD 103) (evenTileW 103) evenNodeRowE
    (evenGroup (evenTileRow 103))
    (tileInput angular evenGroup (evenTileRow 103) (evenTileL 103) (evenTileIdx 103)))

/-- Tile `103` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile103_cert : evenTile103 =
    tileCert gNode (evenTileS 103) (evenTileD 103) (evenTileW 103) evenNodeRowE
    (evenGroup (evenTileRow 103))
    (tileInput angular evenGroup (evenTileRow 103) (evenTileL 103) (evenTileIdx 103)) ∧
    tileCheck angular (evenTileL 103) (evenTileW 103)
      (evenGroup (evenTileRow 103)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 103)))
      evenTile103 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
