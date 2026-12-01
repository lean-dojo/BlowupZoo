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
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 0 to 10 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile0_cert` to `oddTile10_cert` (one example each, the November `Q`): the
  literal is the tile program, every block passed its checks, and its angular rows are stored.

## Relations

`tileCert`, `tileInput`, `tileCheck` (`Exact/Ball/Pairing/Programs.lean`); `gNode` (`Nodes.lean`);
level 8's layout `oddTileS`, `oddTileD`, `oddTileW`, `oddTileRow`, `oddTileL`,
`oddTileIdx`. `OddTiles.lean` collects the tiles.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The certified block outputs of tile `0` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile0 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 0) (oddTileD 0) (oddTileW 0) oddNodeRowE
    (oddGroup (oddTileRow 0))
    (tileInput angular oddGroup (oddTileRow 0) (oddTileL 0) (oddTileIdx 0)))

/-- Tile `0` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile0_cert : oddTile0 =
    tileCert gNode (oddTileS 0) (oddTileD 0) (oddTileW 0) oddNodeRowE
    (oddGroup (oddTileRow 0))
    (tileInput angular oddGroup (oddTileRow 0) (oddTileL 0) (oddTileIdx 0)) ∧
    tileCheck angular (oddTileL 0) (oddTileW 0)
      (oddGroup (oddTileRow 0)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 0)))
      oddTile0 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `1` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile1 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 1) (oddTileD 1) (oddTileW 1) oddNodeRowE
    (oddGroup (oddTileRow 1))
    (tileInput angular oddGroup (oddTileRow 1) (oddTileL 1) (oddTileIdx 1)))

/-- Tile `1` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile1_cert : oddTile1 =
    tileCert gNode (oddTileS 1) (oddTileD 1) (oddTileW 1) oddNodeRowE
    (oddGroup (oddTileRow 1))
    (tileInput angular oddGroup (oddTileRow 1) (oddTileL 1) (oddTileIdx 1)) ∧
    tileCheck angular (oddTileL 1) (oddTileW 1)
      (oddGroup (oddTileRow 1)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 1)))
      oddTile1 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `2` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile2 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 2) (oddTileD 2) (oddTileW 2) oddNodeRowE
    (oddGroup (oddTileRow 2))
    (tileInput angular oddGroup (oddTileRow 2) (oddTileL 2) (oddTileIdx 2)))

/-- Tile `2` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile2_cert : oddTile2 =
    tileCert gNode (oddTileS 2) (oddTileD 2) (oddTileW 2) oddNodeRowE
    (oddGroup (oddTileRow 2))
    (tileInput angular oddGroup (oddTileRow 2) (oddTileL 2) (oddTileIdx 2)) ∧
    tileCheck angular (oddTileL 2) (oddTileW 2)
      (oddGroup (oddTileRow 2)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 2)))
      oddTile2 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `3` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile3 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 3) (oddTileD 3) (oddTileW 3) oddNodeRowE
    (oddGroup (oddTileRow 3))
    (tileInput angular oddGroup (oddTileRow 3) (oddTileL 3) (oddTileIdx 3)))

/-- Tile `3` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile3_cert : oddTile3 =
    tileCert gNode (oddTileS 3) (oddTileD 3) (oddTileW 3) oddNodeRowE
    (oddGroup (oddTileRow 3))
    (tileInput angular oddGroup (oddTileRow 3) (oddTileL 3) (oddTileIdx 3)) ∧
    tileCheck angular (oddTileL 3) (oddTileW 3)
      (oddGroup (oddTileRow 3)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 3)))
      oddTile3 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `4` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile4 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 4) (oddTileD 4) (oddTileW 4) oddNodeRowE
    (oddGroup (oddTileRow 4))
    (tileInput angular oddGroup (oddTileRow 4) (oddTileL 4) (oddTileIdx 4)))

/-- Tile `4` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile4_cert : oddTile4 =
    tileCert gNode (oddTileS 4) (oddTileD 4) (oddTileW 4) oddNodeRowE
    (oddGroup (oddTileRow 4))
    (tileInput angular oddGroup (oddTileRow 4) (oddTileL 4) (oddTileIdx 4)) ∧
    tileCheck angular (oddTileL 4) (oddTileW 4)
      (oddGroup (oddTileRow 4)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 4)))
      oddTile4 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `5` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile5 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 5) (oddTileD 5) (oddTileW 5) oddNodeRowE
    (oddGroup (oddTileRow 5))
    (tileInput angular oddGroup (oddTileRow 5) (oddTileL 5) (oddTileIdx 5)))

/-- Tile `5` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile5_cert : oddTile5 =
    tileCert gNode (oddTileS 5) (oddTileD 5) (oddTileW 5) oddNodeRowE
    (oddGroup (oddTileRow 5))
    (tileInput angular oddGroup (oddTileRow 5) (oddTileL 5) (oddTileIdx 5)) ∧
    tileCheck angular (oddTileL 5) (oddTileW 5)
      (oddGroup (oddTileRow 5)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 5)))
      oddTile5 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `6` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile6 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 6) (oddTileD 6) (oddTileW 6) oddNodeRowE
    (oddGroup (oddTileRow 6))
    (tileInput angular oddGroup (oddTileRow 6) (oddTileL 6) (oddTileIdx 6)))

/-- Tile `6` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile6_cert : oddTile6 =
    tileCert gNode (oddTileS 6) (oddTileD 6) (oddTileW 6) oddNodeRowE
    (oddGroup (oddTileRow 6))
    (tileInput angular oddGroup (oddTileRow 6) (oddTileL 6) (oddTileIdx 6)) ∧
    tileCheck angular (oddTileL 6) (oddTileW 6)
      (oddGroup (oddTileRow 6)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 6)))
      oddTile6 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `7` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile7 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 7) (oddTileD 7) (oddTileW 7) oddNodeRowE
    (oddGroup (oddTileRow 7))
    (tileInput angular oddGroup (oddTileRow 7) (oddTileL 7) (oddTileIdx 7)))

/-- Tile `7` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile7_cert : oddTile7 =
    tileCert gNode (oddTileS 7) (oddTileD 7) (oddTileW 7) oddNodeRowE
    (oddGroup (oddTileRow 7))
    (tileInput angular oddGroup (oddTileRow 7) (oddTileL 7) (oddTileIdx 7)) ∧
    tileCheck angular (oddTileL 7) (oddTileW 7)
      (oddGroup (oddTileRow 7)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 7)))
      oddTile7 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `8` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile8 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 8) (oddTileD 8) (oddTileW 8) oddNodeRowE
    (oddGroup (oddTileRow 8))
    (tileInput angular oddGroup (oddTileRow 8) (oddTileL 8) (oddTileIdx 8)))

/-- Tile `8` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile8_cert : oddTile8 =
    tileCert gNode (oddTileS 8) (oddTileD 8) (oddTileW 8) oddNodeRowE
    (oddGroup (oddTileRow 8))
    (tileInput angular oddGroup (oddTileRow 8) (oddTileL 8) (oddTileIdx 8)) ∧
    tileCheck angular (oddTileL 8) (oddTileW 8)
      (oddGroup (oddTileRow 8)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 8)))
      oddTile8 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `9` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile9 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 9) (oddTileD 9) (oddTileW 9) oddNodeRowE
    (oddGroup (oddTileRow 9))
    (tileInput angular oddGroup (oddTileRow 9) (oddTileL 9) (oddTileIdx 9)))

/-- Tile `9` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile9_cert : oddTile9 =
    tileCert gNode (oddTileS 9) (oddTileD 9) (oddTileW 9) oddNodeRowE
    (oddGroup (oddTileRow 9))
    (tileInput angular oddGroup (oddTileRow 9) (oddTileL 9) (oddTileIdx 9)) ∧
    tileCheck angular (oddTileL 9) (oddTileW 9)
      (oddGroup (oddTileRow 9)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 9)))
      oddTile9 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `10` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile10 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 10) (oddTileD 10) (oddTileW 10) oddNodeRowE
    (oddGroup (oddTileRow 10))
    (tileInput angular oddGroup (oddTileRow 10) (oddTileL 10) (oddTileIdx 10)))

/-- Tile `10` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile10_cert : oddTile10 =
    tileCert gNode (oddTileS 10) (oddTileD 10) (oddTileW 10) oddNodeRowE
    (oddGroup (oddTileRow 10))
    (tileInput angular oddGroup (oddTileRow 10) (oddTileL 10) (oddTileIdx 10)) ∧
    tileCheck angular (oddTileL 10) (oddTileW 10)
      (oddGroup (oddTileRow 10)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 10)))
      oddTile10 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
