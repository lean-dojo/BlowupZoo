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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part4
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 79 to 90 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile79_cert` to `oddTile90_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `79` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile79 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 79) (oddTileD 79) (oddTileW 79) oddNodeRowE
    (oddGroup (oddTileRow 79))
    (tileInput angular oddGroup (oddTileRow 79) (oddTileL 79) (oddTileIdx 79)))

/-- Tile `79` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile79_cert : oddTile79 =
    tileCert gNode (oddTileS 79) (oddTileD 79) (oddTileW 79) oddNodeRowE
    (oddGroup (oddTileRow 79))
    (tileInput angular oddGroup (oddTileRow 79) (oddTileL 79) (oddTileIdx 79)) ∧
    tileCheck angular (oddTileL 79) (oddTileW 79)
      (oddGroup (oddTileRow 79)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 79)))
      oddTile79 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `80` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile80 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 80) (oddTileD 80) (oddTileW 80) oddNodeRowE
    (oddGroup (oddTileRow 80))
    (tileInput angular oddGroup (oddTileRow 80) (oddTileL 80) (oddTileIdx 80)))

/-- Tile `80` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile80_cert : oddTile80 =
    tileCert gNode (oddTileS 80) (oddTileD 80) (oddTileW 80) oddNodeRowE
    (oddGroup (oddTileRow 80))
    (tileInput angular oddGroup (oddTileRow 80) (oddTileL 80) (oddTileIdx 80)) ∧
    tileCheck angular (oddTileL 80) (oddTileW 80)
      (oddGroup (oddTileRow 80)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 80)))
      oddTile80 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `81` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile81 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 81) (oddTileD 81) (oddTileW 81) oddNodeRowE
    (oddGroup (oddTileRow 81))
    (tileInput angular oddGroup (oddTileRow 81) (oddTileL 81) (oddTileIdx 81)))

/-- Tile `81` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile81_cert : oddTile81 =
    tileCert gNode (oddTileS 81) (oddTileD 81) (oddTileW 81) oddNodeRowE
    (oddGroup (oddTileRow 81))
    (tileInput angular oddGroup (oddTileRow 81) (oddTileL 81) (oddTileIdx 81)) ∧
    tileCheck angular (oddTileL 81) (oddTileW 81)
      (oddGroup (oddTileRow 81)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 81)))
      oddTile81 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `82` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile82 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 82) (oddTileD 82) (oddTileW 82) oddNodeRowE
    (oddGroup (oddTileRow 82))
    (tileInput angular oddGroup (oddTileRow 82) (oddTileL 82) (oddTileIdx 82)))

/-- Tile `82` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile82_cert : oddTile82 =
    tileCert gNode (oddTileS 82) (oddTileD 82) (oddTileW 82) oddNodeRowE
    (oddGroup (oddTileRow 82))
    (tileInput angular oddGroup (oddTileRow 82) (oddTileL 82) (oddTileIdx 82)) ∧
    tileCheck angular (oddTileL 82) (oddTileW 82)
      (oddGroup (oddTileRow 82)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 82)))
      oddTile82 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `83` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile83 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 83) (oddTileD 83) (oddTileW 83) oddNodeRowE
    (oddGroup (oddTileRow 83))
    (tileInput angular oddGroup (oddTileRow 83) (oddTileL 83) (oddTileIdx 83)))

/-- Tile `83` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile83_cert : oddTile83 =
    tileCert gNode (oddTileS 83) (oddTileD 83) (oddTileW 83) oddNodeRowE
    (oddGroup (oddTileRow 83))
    (tileInput angular oddGroup (oddTileRow 83) (oddTileL 83) (oddTileIdx 83)) ∧
    tileCheck angular (oddTileL 83) (oddTileW 83)
      (oddGroup (oddTileRow 83)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 83)))
      oddTile83 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `84` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile84 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 84) (oddTileD 84) (oddTileW 84) oddNodeRowE
    (oddGroup (oddTileRow 84))
    (tileInput angular oddGroup (oddTileRow 84) (oddTileL 84) (oddTileIdx 84)))

/-- Tile `84` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile84_cert : oddTile84 =
    tileCert gNode (oddTileS 84) (oddTileD 84) (oddTileW 84) oddNodeRowE
    (oddGroup (oddTileRow 84))
    (tileInput angular oddGroup (oddTileRow 84) (oddTileL 84) (oddTileIdx 84)) ∧
    tileCheck angular (oddTileL 84) (oddTileW 84)
      (oddGroup (oddTileRow 84)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 84)))
      oddTile84 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `85` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile85 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 85) (oddTileD 85) (oddTileW 85) oddNodeRowE
    (oddGroup (oddTileRow 85))
    (tileInput angular oddGroup (oddTileRow 85) (oddTileL 85) (oddTileIdx 85)))

/-- Tile `85` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile85_cert : oddTile85 =
    tileCert gNode (oddTileS 85) (oddTileD 85) (oddTileW 85) oddNodeRowE
    (oddGroup (oddTileRow 85))
    (tileInput angular oddGroup (oddTileRow 85) (oddTileL 85) (oddTileIdx 85)) ∧
    tileCheck angular (oddTileL 85) (oddTileW 85)
      (oddGroup (oddTileRow 85)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 85)))
      oddTile85 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `86` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile86 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 86) (oddTileD 86) (oddTileW 86) oddNodeRowE
    (oddGroup (oddTileRow 86))
    (tileInput angular oddGroup (oddTileRow 86) (oddTileL 86) (oddTileIdx 86)))

/-- Tile `86` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile86_cert : oddTile86 =
    tileCert gNode (oddTileS 86) (oddTileD 86) (oddTileW 86) oddNodeRowE
    (oddGroup (oddTileRow 86))
    (tileInput angular oddGroup (oddTileRow 86) (oddTileL 86) (oddTileIdx 86)) ∧
    tileCheck angular (oddTileL 86) (oddTileW 86)
      (oddGroup (oddTileRow 86)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 86)))
      oddTile86 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `87` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile87 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 87) (oddTileD 87) (oddTileW 87) oddNodeRowE
    (oddGroup (oddTileRow 87))
    (tileInput angular oddGroup (oddTileRow 87) (oddTileL 87) (oddTileIdx 87)))

/-- Tile `87` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile87_cert : oddTile87 =
    tileCert gNode (oddTileS 87) (oddTileD 87) (oddTileW 87) oddNodeRowE
    (oddGroup (oddTileRow 87))
    (tileInput angular oddGroup (oddTileRow 87) (oddTileL 87) (oddTileIdx 87)) ∧
    tileCheck angular (oddTileL 87) (oddTileW 87)
      (oddGroup (oddTileRow 87)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 87)))
      oddTile87 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `88` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile88 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 88) (oddTileD 88) (oddTileW 88) oddNodeRowE
    (oddGroup (oddTileRow 88))
    (tileInput angular oddGroup (oddTileRow 88) (oddTileL 88) (oddTileIdx 88)))

/-- Tile `88` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile88_cert : oddTile88 =
    tileCert gNode (oddTileS 88) (oddTileD 88) (oddTileW 88) oddNodeRowE
    (oddGroup (oddTileRow 88))
    (tileInput angular oddGroup (oddTileRow 88) (oddTileL 88) (oddTileIdx 88)) ∧
    tileCheck angular (oddTileL 88) (oddTileW 88)
      (oddGroup (oddTileRow 88)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 88)))
      oddTile88 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `89` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile89 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 89) (oddTileD 89) (oddTileW 89) oddNodeRowE
    (oddGroup (oddTileRow 89))
    (tileInput angular oddGroup (oddTileRow 89) (oddTileL 89) (oddTileIdx 89)))

/-- Tile `89` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile89_cert : oddTile89 =
    tileCert gNode (oddTileS 89) (oddTileD 89) (oddTileW 89) oddNodeRowE
    (oddGroup (oddTileRow 89))
    (tileInput angular oddGroup (oddTileRow 89) (oddTileL 89) (oddTileIdx 89)) ∧
    tileCheck angular (oddTileL 89) (oddTileW 89)
      (oddGroup (oddTileRow 89)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 89)))
      oddTile89 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `90` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile90 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 90) (oddTileD 90) (oddTileW 90) oddNodeRowE
    (oddGroup (oddTileRow 90))
    (tileInput angular oddGroup (oddTileRow 90) (oddTileL 90) (oddTileIdx 90)))

/-- Tile `90` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile90_cert : oddTile90 =
    tileCert gNode (oddTileS 90) (oddTileD 90) (oddTileW 90) oddNodeRowE
    (oddGroup (oddTileRow 90))
    (tileInput angular oddGroup (oddTileRow 90) (oddTileL 90) (oddTileIdx 90)) ∧
    tileCheck angular (oddTileL 90) (oddTileW 90)
      (oddGroup (oddTileRow 90)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 90)))
      oddTile90 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
