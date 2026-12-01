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
# Tiles 22 to 33 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile22_cert` to `oddTile33_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `22` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile22 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 22) (oddTileD 22) (oddTileW 22) oddNodeRowE
    (oddGroup (oddTileRow 22))
    (tileInput angular oddGroup (oddTileRow 22) (oddTileL 22) (oddTileIdx 22)))

/-- Tile `22` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile22_cert : oddTile22 =
    tileCert gNode (oddTileS 22) (oddTileD 22) (oddTileW 22) oddNodeRowE
    (oddGroup (oddTileRow 22))
    (tileInput angular oddGroup (oddTileRow 22) (oddTileL 22) (oddTileIdx 22)) ∧
    tileCheck angular (oddTileL 22) (oddTileW 22)
      (oddGroup (oddTileRow 22)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 22)))
      oddTile22 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `23` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile23 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 23) (oddTileD 23) (oddTileW 23) oddNodeRowE
    (oddGroup (oddTileRow 23))
    (tileInput angular oddGroup (oddTileRow 23) (oddTileL 23) (oddTileIdx 23)))

/-- Tile `23` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile23_cert : oddTile23 =
    tileCert gNode (oddTileS 23) (oddTileD 23) (oddTileW 23) oddNodeRowE
    (oddGroup (oddTileRow 23))
    (tileInput angular oddGroup (oddTileRow 23) (oddTileL 23) (oddTileIdx 23)) ∧
    tileCheck angular (oddTileL 23) (oddTileW 23)
      (oddGroup (oddTileRow 23)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 23)))
      oddTile23 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `24` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile24 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 24) (oddTileD 24) (oddTileW 24) oddNodeRowE
    (oddGroup (oddTileRow 24))
    (tileInput angular oddGroup (oddTileRow 24) (oddTileL 24) (oddTileIdx 24)))

/-- Tile `24` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile24_cert : oddTile24 =
    tileCert gNode (oddTileS 24) (oddTileD 24) (oddTileW 24) oddNodeRowE
    (oddGroup (oddTileRow 24))
    (tileInput angular oddGroup (oddTileRow 24) (oddTileL 24) (oddTileIdx 24)) ∧
    tileCheck angular (oddTileL 24) (oddTileW 24)
      (oddGroup (oddTileRow 24)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 24)))
      oddTile24 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `25` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile25 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 25) (oddTileD 25) (oddTileW 25) oddNodeRowE
    (oddGroup (oddTileRow 25))
    (tileInput angular oddGroup (oddTileRow 25) (oddTileL 25) (oddTileIdx 25)))

/-- Tile `25` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile25_cert : oddTile25 =
    tileCert gNode (oddTileS 25) (oddTileD 25) (oddTileW 25) oddNodeRowE
    (oddGroup (oddTileRow 25))
    (tileInput angular oddGroup (oddTileRow 25) (oddTileL 25) (oddTileIdx 25)) ∧
    tileCheck angular (oddTileL 25) (oddTileW 25)
      (oddGroup (oddTileRow 25)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 25)))
      oddTile25 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `26` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile26 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 26) (oddTileD 26) (oddTileW 26) oddNodeRowE
    (oddGroup (oddTileRow 26))
    (tileInput angular oddGroup (oddTileRow 26) (oddTileL 26) (oddTileIdx 26)))

/-- Tile `26` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile26_cert : oddTile26 =
    tileCert gNode (oddTileS 26) (oddTileD 26) (oddTileW 26) oddNodeRowE
    (oddGroup (oddTileRow 26))
    (tileInput angular oddGroup (oddTileRow 26) (oddTileL 26) (oddTileIdx 26)) ∧
    tileCheck angular (oddTileL 26) (oddTileW 26)
      (oddGroup (oddTileRow 26)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 26)))
      oddTile26 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `27` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile27 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 27) (oddTileD 27) (oddTileW 27) oddNodeRowE
    (oddGroup (oddTileRow 27))
    (tileInput angular oddGroup (oddTileRow 27) (oddTileL 27) (oddTileIdx 27)))

/-- Tile `27` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile27_cert : oddTile27 =
    tileCert gNode (oddTileS 27) (oddTileD 27) (oddTileW 27) oddNodeRowE
    (oddGroup (oddTileRow 27))
    (tileInput angular oddGroup (oddTileRow 27) (oddTileL 27) (oddTileIdx 27)) ∧
    tileCheck angular (oddTileL 27) (oddTileW 27)
      (oddGroup (oddTileRow 27)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 27)))
      oddTile27 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `28` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile28 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 28) (oddTileD 28) (oddTileW 28) oddNodeRowE
    (oddGroup (oddTileRow 28))
    (tileInput angular oddGroup (oddTileRow 28) (oddTileL 28) (oddTileIdx 28)))

/-- Tile `28` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile28_cert : oddTile28 =
    tileCert gNode (oddTileS 28) (oddTileD 28) (oddTileW 28) oddNodeRowE
    (oddGroup (oddTileRow 28))
    (tileInput angular oddGroup (oddTileRow 28) (oddTileL 28) (oddTileIdx 28)) ∧
    tileCheck angular (oddTileL 28) (oddTileW 28)
      (oddGroup (oddTileRow 28)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 28)))
      oddTile28 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `29` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile29 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 29) (oddTileD 29) (oddTileW 29) oddNodeRowE
    (oddGroup (oddTileRow 29))
    (tileInput angular oddGroup (oddTileRow 29) (oddTileL 29) (oddTileIdx 29)))

/-- Tile `29` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile29_cert : oddTile29 =
    tileCert gNode (oddTileS 29) (oddTileD 29) (oddTileW 29) oddNodeRowE
    (oddGroup (oddTileRow 29))
    (tileInput angular oddGroup (oddTileRow 29) (oddTileL 29) (oddTileIdx 29)) ∧
    tileCheck angular (oddTileL 29) (oddTileW 29)
      (oddGroup (oddTileRow 29)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 29)))
      oddTile29 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `30` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile30 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 30) (oddTileD 30) (oddTileW 30) oddNodeRowE
    (oddGroup (oddTileRow 30))
    (tileInput angular oddGroup (oddTileRow 30) (oddTileL 30) (oddTileIdx 30)))

/-- Tile `30` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile30_cert : oddTile30 =
    tileCert gNode (oddTileS 30) (oddTileD 30) (oddTileW 30) oddNodeRowE
    (oddGroup (oddTileRow 30))
    (tileInput angular oddGroup (oddTileRow 30) (oddTileL 30) (oddTileIdx 30)) ∧
    tileCheck angular (oddTileL 30) (oddTileW 30)
      (oddGroup (oddTileRow 30)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 30)))
      oddTile30 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `31` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile31 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 31) (oddTileD 31) (oddTileW 31) oddNodeRowE
    (oddGroup (oddTileRow 31))
    (tileInput angular oddGroup (oddTileRow 31) (oddTileL 31) (oddTileIdx 31)))

/-- Tile `31` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile31_cert : oddTile31 =
    tileCert gNode (oddTileS 31) (oddTileD 31) (oddTileW 31) oddNodeRowE
    (oddGroup (oddTileRow 31))
    (tileInput angular oddGroup (oddTileRow 31) (oddTileL 31) (oddTileIdx 31)) ∧
    tileCheck angular (oddTileL 31) (oddTileW 31)
      (oddGroup (oddTileRow 31)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 31)))
      oddTile31 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `32` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile32 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 32) (oddTileD 32) (oddTileW 32) oddNodeRowE
    (oddGroup (oddTileRow 32))
    (tileInput angular oddGroup (oddTileRow 32) (oddTileL 32) (oddTileIdx 32)))

/-- Tile `32` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile32_cert : oddTile32 =
    tileCert gNode (oddTileS 32) (oddTileD 32) (oddTileW 32) oddNodeRowE
    (oddGroup (oddTileRow 32))
    (tileInput angular oddGroup (oddTileRow 32) (oddTileL 32) (oddTileIdx 32)) ∧
    tileCheck angular (oddTileL 32) (oddTileW 32)
      (oddGroup (oddTileRow 32)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 32)))
      oddTile32 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `33` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile33 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 33) (oddTileD 33) (oddTileW 33) oddNodeRowE
    (oddGroup (oddTileRow 33))
    (tileInput angular oddGroup (oddTileRow 33) (oddTileL 33) (oddTileIdx 33)))

/-- Tile `33` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile33_cert : oddTile33 =
    tileCert gNode (oddTileS 33) (oddTileD 33) (oddTileW 33) oddNodeRowE
    (oddGroup (oddTileRow 33))
    (tileInput angular oddGroup (oddTileRow 33) (oddTileL 33) (oddTileIdx 33)) ∧
    tileCheck angular (oddTileL 33) (oddTileW 33)
      (oddGroup (oddTileRow 33)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 33)))
      oddTile33 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
