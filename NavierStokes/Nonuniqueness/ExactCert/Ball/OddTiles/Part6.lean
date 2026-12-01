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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part3
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 67 to 78 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile67_cert` to `oddTile78_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `67` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile67 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 67) (oddTileD 67) (oddTileW 67) oddNodeRowE
    (oddGroup (oddTileRow 67))
    (tileInput angular oddGroup (oddTileRow 67) (oddTileL 67) (oddTileIdx 67)))

/-- Tile `67` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile67_cert : oddTile67 =
    tileCert gNode (oddTileS 67) (oddTileD 67) (oddTileW 67) oddNodeRowE
    (oddGroup (oddTileRow 67))
    (tileInput angular oddGroup (oddTileRow 67) (oddTileL 67) (oddTileIdx 67)) ∧
    tileCheck angular (oddTileL 67) (oddTileW 67)
      (oddGroup (oddTileRow 67)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 67)))
      oddTile67 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `68` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile68 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 68) (oddTileD 68) (oddTileW 68) oddNodeRowE
    (oddGroup (oddTileRow 68))
    (tileInput angular oddGroup (oddTileRow 68) (oddTileL 68) (oddTileIdx 68)))

/-- Tile `68` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile68_cert : oddTile68 =
    tileCert gNode (oddTileS 68) (oddTileD 68) (oddTileW 68) oddNodeRowE
    (oddGroup (oddTileRow 68))
    (tileInput angular oddGroup (oddTileRow 68) (oddTileL 68) (oddTileIdx 68)) ∧
    tileCheck angular (oddTileL 68) (oddTileW 68)
      (oddGroup (oddTileRow 68)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 68)))
      oddTile68 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `69` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile69 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 69) (oddTileD 69) (oddTileW 69) oddNodeRowE
    (oddGroup (oddTileRow 69))
    (tileInput angular oddGroup (oddTileRow 69) (oddTileL 69) (oddTileIdx 69)))

/-- Tile `69` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile69_cert : oddTile69 =
    tileCert gNode (oddTileS 69) (oddTileD 69) (oddTileW 69) oddNodeRowE
    (oddGroup (oddTileRow 69))
    (tileInput angular oddGroup (oddTileRow 69) (oddTileL 69) (oddTileIdx 69)) ∧
    tileCheck angular (oddTileL 69) (oddTileW 69)
      (oddGroup (oddTileRow 69)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 69)))
      oddTile69 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `70` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile70 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 70) (oddTileD 70) (oddTileW 70) oddNodeRowE
    (oddGroup (oddTileRow 70))
    (tileInput angular oddGroup (oddTileRow 70) (oddTileL 70) (oddTileIdx 70)))

/-- Tile `70` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile70_cert : oddTile70 =
    tileCert gNode (oddTileS 70) (oddTileD 70) (oddTileW 70) oddNodeRowE
    (oddGroup (oddTileRow 70))
    (tileInput angular oddGroup (oddTileRow 70) (oddTileL 70) (oddTileIdx 70)) ∧
    tileCheck angular (oddTileL 70) (oddTileW 70)
      (oddGroup (oddTileRow 70)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 70)))
      oddTile70 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `71` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile71 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 71) (oddTileD 71) (oddTileW 71) oddNodeRowE
    (oddGroup (oddTileRow 71))
    (tileInput angular oddGroup (oddTileRow 71) (oddTileL 71) (oddTileIdx 71)))

/-- Tile `71` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile71_cert : oddTile71 =
    tileCert gNode (oddTileS 71) (oddTileD 71) (oddTileW 71) oddNodeRowE
    (oddGroup (oddTileRow 71))
    (tileInput angular oddGroup (oddTileRow 71) (oddTileL 71) (oddTileIdx 71)) ∧
    tileCheck angular (oddTileL 71) (oddTileW 71)
      (oddGroup (oddTileRow 71)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 71)))
      oddTile71 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `72` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile72 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 72) (oddTileD 72) (oddTileW 72) oddNodeRowE
    (oddGroup (oddTileRow 72))
    (tileInput angular oddGroup (oddTileRow 72) (oddTileL 72) (oddTileIdx 72)))

/-- Tile `72` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile72_cert : oddTile72 =
    tileCert gNode (oddTileS 72) (oddTileD 72) (oddTileW 72) oddNodeRowE
    (oddGroup (oddTileRow 72))
    (tileInput angular oddGroup (oddTileRow 72) (oddTileL 72) (oddTileIdx 72)) ∧
    tileCheck angular (oddTileL 72) (oddTileW 72)
      (oddGroup (oddTileRow 72)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 72)))
      oddTile72 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `73` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile73 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 73) (oddTileD 73) (oddTileW 73) oddNodeRowE
    (oddGroup (oddTileRow 73))
    (tileInput angular oddGroup (oddTileRow 73) (oddTileL 73) (oddTileIdx 73)))

/-- Tile `73` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile73_cert : oddTile73 =
    tileCert gNode (oddTileS 73) (oddTileD 73) (oddTileW 73) oddNodeRowE
    (oddGroup (oddTileRow 73))
    (tileInput angular oddGroup (oddTileRow 73) (oddTileL 73) (oddTileIdx 73)) ∧
    tileCheck angular (oddTileL 73) (oddTileW 73)
      (oddGroup (oddTileRow 73)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 73)))
      oddTile73 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `74` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile74 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 74) (oddTileD 74) (oddTileW 74) oddNodeRowE
    (oddGroup (oddTileRow 74))
    (tileInput angular oddGroup (oddTileRow 74) (oddTileL 74) (oddTileIdx 74)))

/-- Tile `74` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile74_cert : oddTile74 =
    tileCert gNode (oddTileS 74) (oddTileD 74) (oddTileW 74) oddNodeRowE
    (oddGroup (oddTileRow 74))
    (tileInput angular oddGroup (oddTileRow 74) (oddTileL 74) (oddTileIdx 74)) ∧
    tileCheck angular (oddTileL 74) (oddTileW 74)
      (oddGroup (oddTileRow 74)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 74)))
      oddTile74 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `75` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile75 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 75) (oddTileD 75) (oddTileW 75) oddNodeRowE
    (oddGroup (oddTileRow 75))
    (tileInput angular oddGroup (oddTileRow 75) (oddTileL 75) (oddTileIdx 75)))

/-- Tile `75` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile75_cert : oddTile75 =
    tileCert gNode (oddTileS 75) (oddTileD 75) (oddTileW 75) oddNodeRowE
    (oddGroup (oddTileRow 75))
    (tileInput angular oddGroup (oddTileRow 75) (oddTileL 75) (oddTileIdx 75)) ∧
    tileCheck angular (oddTileL 75) (oddTileW 75)
      (oddGroup (oddTileRow 75)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 75)))
      oddTile75 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `76` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile76 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 76) (oddTileD 76) (oddTileW 76) oddNodeRowE
    (oddGroup (oddTileRow 76))
    (tileInput angular oddGroup (oddTileRow 76) (oddTileL 76) (oddTileIdx 76)))

/-- Tile `76` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile76_cert : oddTile76 =
    tileCert gNode (oddTileS 76) (oddTileD 76) (oddTileW 76) oddNodeRowE
    (oddGroup (oddTileRow 76))
    (tileInput angular oddGroup (oddTileRow 76) (oddTileL 76) (oddTileIdx 76)) ∧
    tileCheck angular (oddTileL 76) (oddTileW 76)
      (oddGroup (oddTileRow 76)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 76)))
      oddTile76 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `77` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile77 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 77) (oddTileD 77) (oddTileW 77) oddNodeRowE
    (oddGroup (oddTileRow 77))
    (tileInput angular oddGroup (oddTileRow 77) (oddTileL 77) (oddTileIdx 77)))

/-- Tile `77` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile77_cert : oddTile77 =
    tileCert gNode (oddTileS 77) (oddTileD 77) (oddTileW 77) oddNodeRowE
    (oddGroup (oddTileRow 77))
    (tileInput angular oddGroup (oddTileRow 77) (oddTileL 77) (oddTileIdx 77)) ∧
    tileCheck angular (oddTileL 77) (oddTileW 77)
      (oddGroup (oddTileRow 77)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 77)))
      oddTile77 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `78` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile78 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 78) (oddTileD 78) (oddTileW 78) oddNodeRowE
    (oddGroup (oddTileRow 78))
    (tileInput angular oddGroup (oddTileRow 78) (oddTileL 78) (oddTileIdx 78)))

/-- Tile `78` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile78_cert : oddTile78 =
    tileCert gNode (oddTileS 78) (oddTileD 78) (oddTileW 78) oddNodeRowE
    (oddGroup (oddTileRow 78))
    (tileInput angular oddGroup (oddTileRow 78) (oddTileL 78) (oddTileIdx 78)) ∧
    tileCheck angular (oddTileL 78) (oddTileW 78)
      (oddGroup (oddTileRow 78)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 78)))
      oddTile78 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
