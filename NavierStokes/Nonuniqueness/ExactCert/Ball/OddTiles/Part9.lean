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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part6
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 103 to 114 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile103_cert` to `oddTile114_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `103` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile103 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 103) (oddTileD 103) (oddTileW 103) oddNodeRowE
    (oddGroup (oddTileRow 103))
    (tileInput angular oddGroup (oddTileRow 103) (oddTileL 103) (oddTileIdx 103)))

/-- Tile `103` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile103_cert : oddTile103 =
    tileCert gNode (oddTileS 103) (oddTileD 103) (oddTileW 103) oddNodeRowE
    (oddGroup (oddTileRow 103))
    (tileInput angular oddGroup (oddTileRow 103) (oddTileL 103) (oddTileIdx 103)) ∧
    tileCheck angular (oddTileL 103) (oddTileW 103)
      (oddGroup (oddTileRow 103)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 103)))
      oddTile103 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `104` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile104 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 104) (oddTileD 104) (oddTileW 104) oddNodeRowE
    (oddGroup (oddTileRow 104))
    (tileInput angular oddGroup (oddTileRow 104) (oddTileL 104) (oddTileIdx 104)))

/-- Tile `104` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile104_cert : oddTile104 =
    tileCert gNode (oddTileS 104) (oddTileD 104) (oddTileW 104) oddNodeRowE
    (oddGroup (oddTileRow 104))
    (tileInput angular oddGroup (oddTileRow 104) (oddTileL 104) (oddTileIdx 104)) ∧
    tileCheck angular (oddTileL 104) (oddTileW 104)
      (oddGroup (oddTileRow 104)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 104)))
      oddTile104 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `105` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile105 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 105) (oddTileD 105) (oddTileW 105) oddNodeRowE
    (oddGroup (oddTileRow 105))
    (tileInput angular oddGroup (oddTileRow 105) (oddTileL 105) (oddTileIdx 105)))

/-- Tile `105` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile105_cert : oddTile105 =
    tileCert gNode (oddTileS 105) (oddTileD 105) (oddTileW 105) oddNodeRowE
    (oddGroup (oddTileRow 105))
    (tileInput angular oddGroup (oddTileRow 105) (oddTileL 105) (oddTileIdx 105)) ∧
    tileCheck angular (oddTileL 105) (oddTileW 105)
      (oddGroup (oddTileRow 105)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 105)))
      oddTile105 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `106` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile106 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 106) (oddTileD 106) (oddTileW 106) oddNodeRowE
    (oddGroup (oddTileRow 106))
    (tileInput angular oddGroup (oddTileRow 106) (oddTileL 106) (oddTileIdx 106)))

/-- Tile `106` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile106_cert : oddTile106 =
    tileCert gNode (oddTileS 106) (oddTileD 106) (oddTileW 106) oddNodeRowE
    (oddGroup (oddTileRow 106))
    (tileInput angular oddGroup (oddTileRow 106) (oddTileL 106) (oddTileIdx 106)) ∧
    tileCheck angular (oddTileL 106) (oddTileW 106)
      (oddGroup (oddTileRow 106)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 106)))
      oddTile106 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `107` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile107 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 107) (oddTileD 107) (oddTileW 107) oddNodeRowE
    (oddGroup (oddTileRow 107))
    (tileInput angular oddGroup (oddTileRow 107) (oddTileL 107) (oddTileIdx 107)))

/-- Tile `107` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile107_cert : oddTile107 =
    tileCert gNode (oddTileS 107) (oddTileD 107) (oddTileW 107) oddNodeRowE
    (oddGroup (oddTileRow 107))
    (tileInput angular oddGroup (oddTileRow 107) (oddTileL 107) (oddTileIdx 107)) ∧
    tileCheck angular (oddTileL 107) (oddTileW 107)
      (oddGroup (oddTileRow 107)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 107)))
      oddTile107 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `108` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile108 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 108) (oddTileD 108) (oddTileW 108) oddNodeRowE
    (oddGroup (oddTileRow 108))
    (tileInput angular oddGroup (oddTileRow 108) (oddTileL 108) (oddTileIdx 108)))

/-- Tile `108` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile108_cert : oddTile108 =
    tileCert gNode (oddTileS 108) (oddTileD 108) (oddTileW 108) oddNodeRowE
    (oddGroup (oddTileRow 108))
    (tileInput angular oddGroup (oddTileRow 108) (oddTileL 108) (oddTileIdx 108)) ∧
    tileCheck angular (oddTileL 108) (oddTileW 108)
      (oddGroup (oddTileRow 108)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 108)))
      oddTile108 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `109` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile109 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 109) (oddTileD 109) (oddTileW 109) oddNodeRowE
    (oddGroup (oddTileRow 109))
    (tileInput angular oddGroup (oddTileRow 109) (oddTileL 109) (oddTileIdx 109)))

/-- Tile `109` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile109_cert : oddTile109 =
    tileCert gNode (oddTileS 109) (oddTileD 109) (oddTileW 109) oddNodeRowE
    (oddGroup (oddTileRow 109))
    (tileInput angular oddGroup (oddTileRow 109) (oddTileL 109) (oddTileIdx 109)) ∧
    tileCheck angular (oddTileL 109) (oddTileW 109)
      (oddGroup (oddTileRow 109)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 109)))
      oddTile109 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `110` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile110 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 110) (oddTileD 110) (oddTileW 110) oddNodeRowE
    (oddGroup (oddTileRow 110))
    (tileInput angular oddGroup (oddTileRow 110) (oddTileL 110) (oddTileIdx 110)))

/-- Tile `110` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile110_cert : oddTile110 =
    tileCert gNode (oddTileS 110) (oddTileD 110) (oddTileW 110) oddNodeRowE
    (oddGroup (oddTileRow 110))
    (tileInput angular oddGroup (oddTileRow 110) (oddTileL 110) (oddTileIdx 110)) ∧
    tileCheck angular (oddTileL 110) (oddTileW 110)
      (oddGroup (oddTileRow 110)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 110)))
      oddTile110 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `111` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile111 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 111) (oddTileD 111) (oddTileW 111) oddNodeRowE
    (oddGroup (oddTileRow 111))
    (tileInput angular oddGroup (oddTileRow 111) (oddTileL 111) (oddTileIdx 111)))

/-- Tile `111` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile111_cert : oddTile111 =
    tileCert gNode (oddTileS 111) (oddTileD 111) (oddTileW 111) oddNodeRowE
    (oddGroup (oddTileRow 111))
    (tileInput angular oddGroup (oddTileRow 111) (oddTileL 111) (oddTileIdx 111)) ∧
    tileCheck angular (oddTileL 111) (oddTileW 111)
      (oddGroup (oddTileRow 111)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 111)))
      oddTile111 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `112` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile112 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 112) (oddTileD 112) (oddTileW 112) oddNodeRowE
    (oddGroup (oddTileRow 112))
    (tileInput angular oddGroup (oddTileRow 112) (oddTileL 112) (oddTileIdx 112)))

/-- Tile `112` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile112_cert : oddTile112 =
    tileCert gNode (oddTileS 112) (oddTileD 112) (oddTileW 112) oddNodeRowE
    (oddGroup (oddTileRow 112))
    (tileInput angular oddGroup (oddTileRow 112) (oddTileL 112) (oddTileIdx 112)) ∧
    tileCheck angular (oddTileL 112) (oddTileW 112)
      (oddGroup (oddTileRow 112)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 112)))
      oddTile112 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `113` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile113 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 113) (oddTileD 113) (oddTileW 113) oddNodeRowE
    (oddGroup (oddTileRow 113))
    (tileInput angular oddGroup (oddTileRow 113) (oddTileL 113) (oddTileIdx 113)))

/-- Tile `113` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile113_cert : oddTile113 =
    tileCert gNode (oddTileS 113) (oddTileD 113) (oddTileW 113) oddNodeRowE
    (oddGroup (oddTileRow 113))
    (tileInput angular oddGroup (oddTileRow 113) (oddTileL 113) (oddTileIdx 113)) ∧
    tileCheck angular (oddTileL 113) (oddTileW 113)
      (oddGroup (oddTileRow 113)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 113)))
      oddTile113 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `114` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile114 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 114) (oddTileD 114) (oddTileW 114) oddNodeRowE
    (oddGroup (oddTileRow 114))
    (tileInput angular oddGroup (oddTileRow 114) (oddTileL 114) (oddTileIdx 114)))

/-- Tile `114` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile114_cert : oddTile114 =
    tileCert gNode (oddTileS 114) (oddTileD 114) (oddTileW 114) oddNodeRowE
    (oddGroup (oddTileRow 114))
    (tileInput angular oddGroup (oddTileRow 114) (oddTileL 114) (oddTileIdx 114)) ∧
    tileCheck angular (oddTileL 114) (oddTileW 114)
      (oddGroup (oddTileRow 114)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 114)))
      oddTile114 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
