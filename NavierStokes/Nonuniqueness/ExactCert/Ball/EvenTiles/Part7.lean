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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part4
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 80 to 91 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile80_cert` to `evenTile91_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `80` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile80 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 80) (evenTileD 80) (evenTileW 80) evenNodeRowE
    (evenGroup (evenTileRow 80))
    (tileInput angular evenGroup (evenTileRow 80) (evenTileL 80) (evenTileIdx 80)))

/-- Tile `80` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile80_cert : evenTile80 =
    tileCert gNode (evenTileS 80) (evenTileD 80) (evenTileW 80) evenNodeRowE
    (evenGroup (evenTileRow 80))
    (tileInput angular evenGroup (evenTileRow 80) (evenTileL 80) (evenTileIdx 80)) ∧
    tileCheck angular (evenTileL 80) (evenTileW 80)
      (evenGroup (evenTileRow 80)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 80)))
      evenTile80 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `81` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile81 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 81) (evenTileD 81) (evenTileW 81) evenNodeRowE
    (evenGroup (evenTileRow 81))
    (tileInput angular evenGroup (evenTileRow 81) (evenTileL 81) (evenTileIdx 81)))

/-- Tile `81` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile81_cert : evenTile81 =
    tileCert gNode (evenTileS 81) (evenTileD 81) (evenTileW 81) evenNodeRowE
    (evenGroup (evenTileRow 81))
    (tileInput angular evenGroup (evenTileRow 81) (evenTileL 81) (evenTileIdx 81)) ∧
    tileCheck angular (evenTileL 81) (evenTileW 81)
      (evenGroup (evenTileRow 81)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 81)))
      evenTile81 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `82` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile82 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 82) (evenTileD 82) (evenTileW 82) evenNodeRowE
    (evenGroup (evenTileRow 82))
    (tileInput angular evenGroup (evenTileRow 82) (evenTileL 82) (evenTileIdx 82)))

/-- Tile `82` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile82_cert : evenTile82 =
    tileCert gNode (evenTileS 82) (evenTileD 82) (evenTileW 82) evenNodeRowE
    (evenGroup (evenTileRow 82))
    (tileInput angular evenGroup (evenTileRow 82) (evenTileL 82) (evenTileIdx 82)) ∧
    tileCheck angular (evenTileL 82) (evenTileW 82)
      (evenGroup (evenTileRow 82)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 82)))
      evenTile82 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `83` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile83 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 83) (evenTileD 83) (evenTileW 83) evenNodeRowE
    (evenGroup (evenTileRow 83))
    (tileInput angular evenGroup (evenTileRow 83) (evenTileL 83) (evenTileIdx 83)))

/-- Tile `83` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile83_cert : evenTile83 =
    tileCert gNode (evenTileS 83) (evenTileD 83) (evenTileW 83) evenNodeRowE
    (evenGroup (evenTileRow 83))
    (tileInput angular evenGroup (evenTileRow 83) (evenTileL 83) (evenTileIdx 83)) ∧
    tileCheck angular (evenTileL 83) (evenTileW 83)
      (evenGroup (evenTileRow 83)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 83)))
      evenTile83 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `84` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile84 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 84) (evenTileD 84) (evenTileW 84) evenNodeRowE
    (evenGroup (evenTileRow 84))
    (tileInput angular evenGroup (evenTileRow 84) (evenTileL 84) (evenTileIdx 84)))

/-- Tile `84` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile84_cert : evenTile84 =
    tileCert gNode (evenTileS 84) (evenTileD 84) (evenTileW 84) evenNodeRowE
    (evenGroup (evenTileRow 84))
    (tileInput angular evenGroup (evenTileRow 84) (evenTileL 84) (evenTileIdx 84)) ∧
    tileCheck angular (evenTileL 84) (evenTileW 84)
      (evenGroup (evenTileRow 84)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 84)))
      evenTile84 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `85` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile85 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 85) (evenTileD 85) (evenTileW 85) evenNodeRowE
    (evenGroup (evenTileRow 85))
    (tileInput angular evenGroup (evenTileRow 85) (evenTileL 85) (evenTileIdx 85)))

/-- Tile `85` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile85_cert : evenTile85 =
    tileCert gNode (evenTileS 85) (evenTileD 85) (evenTileW 85) evenNodeRowE
    (evenGroup (evenTileRow 85))
    (tileInput angular evenGroup (evenTileRow 85) (evenTileL 85) (evenTileIdx 85)) ∧
    tileCheck angular (evenTileL 85) (evenTileW 85)
      (evenGroup (evenTileRow 85)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 85)))
      evenTile85 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `86` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile86 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 86) (evenTileD 86) (evenTileW 86) evenNodeRowE
    (evenGroup (evenTileRow 86))
    (tileInput angular evenGroup (evenTileRow 86) (evenTileL 86) (evenTileIdx 86)))

/-- Tile `86` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile86_cert : evenTile86 =
    tileCert gNode (evenTileS 86) (evenTileD 86) (evenTileW 86) evenNodeRowE
    (evenGroup (evenTileRow 86))
    (tileInput angular evenGroup (evenTileRow 86) (evenTileL 86) (evenTileIdx 86)) ∧
    tileCheck angular (evenTileL 86) (evenTileW 86)
      (evenGroup (evenTileRow 86)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 86)))
      evenTile86 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `87` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile87 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 87) (evenTileD 87) (evenTileW 87) evenNodeRowE
    (evenGroup (evenTileRow 87))
    (tileInput angular evenGroup (evenTileRow 87) (evenTileL 87) (evenTileIdx 87)))

/-- Tile `87` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile87_cert : evenTile87 =
    tileCert gNode (evenTileS 87) (evenTileD 87) (evenTileW 87) evenNodeRowE
    (evenGroup (evenTileRow 87))
    (tileInput angular evenGroup (evenTileRow 87) (evenTileL 87) (evenTileIdx 87)) ∧
    tileCheck angular (evenTileL 87) (evenTileW 87)
      (evenGroup (evenTileRow 87)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 87)))
      evenTile87 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `88` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile88 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 88) (evenTileD 88) (evenTileW 88) evenNodeRowE
    (evenGroup (evenTileRow 88))
    (tileInput angular evenGroup (evenTileRow 88) (evenTileL 88) (evenTileIdx 88)))

/-- Tile `88` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile88_cert : evenTile88 =
    tileCert gNode (evenTileS 88) (evenTileD 88) (evenTileW 88) evenNodeRowE
    (evenGroup (evenTileRow 88))
    (tileInput angular evenGroup (evenTileRow 88) (evenTileL 88) (evenTileIdx 88)) ∧
    tileCheck angular (evenTileL 88) (evenTileW 88)
      (evenGroup (evenTileRow 88)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 88)))
      evenTile88 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `89` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile89 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 89) (evenTileD 89) (evenTileW 89) evenNodeRowE
    (evenGroup (evenTileRow 89))
    (tileInput angular evenGroup (evenTileRow 89) (evenTileL 89) (evenTileIdx 89)))

/-- Tile `89` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile89_cert : evenTile89 =
    tileCert gNode (evenTileS 89) (evenTileD 89) (evenTileW 89) evenNodeRowE
    (evenGroup (evenTileRow 89))
    (tileInput angular evenGroup (evenTileRow 89) (evenTileL 89) (evenTileIdx 89)) ∧
    tileCheck angular (evenTileL 89) (evenTileW 89)
      (evenGroup (evenTileRow 89)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 89)))
      evenTile89 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `90` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile90 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 90) (evenTileD 90) (evenTileW 90) evenNodeRowE
    (evenGroup (evenTileRow 90))
    (tileInput angular evenGroup (evenTileRow 90) (evenTileL 90) (evenTileIdx 90)))

/-- Tile `90` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile90_cert : evenTile90 =
    tileCert gNode (evenTileS 90) (evenTileD 90) (evenTileW 90) evenNodeRowE
    (evenGroup (evenTileRow 90))
    (tileInput angular evenGroup (evenTileRow 90) (evenTileL 90) (evenTileIdx 90)) ∧
    tileCheck angular (evenTileL 90) (evenTileW 90)
      (evenGroup (evenTileRow 90)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 90)))
      evenTile90 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `91` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile91 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 91) (evenTileD 91) (evenTileW 91) evenNodeRowE
    (evenGroup (evenTileRow 91))
    (tileInput angular evenGroup (evenTileRow 91) (evenTileL 91) (evenTileIdx 91)))

/-- Tile `91` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile91_cert : evenTile91 =
    tileCert gNode (evenTileS 91) (evenTileD 91) (evenTileW 91) evenNodeRowE
    (evenGroup (evenTileRow 91))
    (tileInput angular evenGroup (evenTileRow 91) (evenTileL 91) (evenTileIdx 91)) ∧
    tileCheck angular (evenTileL 91) (evenTileW 91)
      (evenGroup (evenTileRow 91)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 91)))
      evenTile91 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
