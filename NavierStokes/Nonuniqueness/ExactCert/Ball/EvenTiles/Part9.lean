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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part6
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 104 to 115 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile104_cert` to `evenTile115_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `104` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile104 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 104) (evenTileD 104) (evenTileW 104) evenNodeRowE
    (evenGroup (evenTileRow 104))
    (tileInput angular evenGroup (evenTileRow 104) (evenTileL 104) (evenTileIdx 104)))

/-- Tile `104` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile104_cert : evenTile104 =
    tileCert gNode (evenTileS 104) (evenTileD 104) (evenTileW 104) evenNodeRowE
    (evenGroup (evenTileRow 104))
    (tileInput angular evenGroup (evenTileRow 104) (evenTileL 104) (evenTileIdx 104)) ∧
    tileCheck angular (evenTileL 104) (evenTileW 104)
      (evenGroup (evenTileRow 104)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 104)))
      evenTile104 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `105` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile105 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 105) (evenTileD 105) (evenTileW 105) evenNodeRowE
    (evenGroup (evenTileRow 105))
    (tileInput angular evenGroup (evenTileRow 105) (evenTileL 105) (evenTileIdx 105)))

/-- Tile `105` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile105_cert : evenTile105 =
    tileCert gNode (evenTileS 105) (evenTileD 105) (evenTileW 105) evenNodeRowE
    (evenGroup (evenTileRow 105))
    (tileInput angular evenGroup (evenTileRow 105) (evenTileL 105) (evenTileIdx 105)) ∧
    tileCheck angular (evenTileL 105) (evenTileW 105)
      (evenGroup (evenTileRow 105)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 105)))
      evenTile105 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `106` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile106 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 106) (evenTileD 106) (evenTileW 106) evenNodeRowE
    (evenGroup (evenTileRow 106))
    (tileInput angular evenGroup (evenTileRow 106) (evenTileL 106) (evenTileIdx 106)))

/-- Tile `106` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile106_cert : evenTile106 =
    tileCert gNode (evenTileS 106) (evenTileD 106) (evenTileW 106) evenNodeRowE
    (evenGroup (evenTileRow 106))
    (tileInput angular evenGroup (evenTileRow 106) (evenTileL 106) (evenTileIdx 106)) ∧
    tileCheck angular (evenTileL 106) (evenTileW 106)
      (evenGroup (evenTileRow 106)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 106)))
      evenTile106 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `107` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile107 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 107) (evenTileD 107) (evenTileW 107) evenNodeRowE
    (evenGroup (evenTileRow 107))
    (tileInput angular evenGroup (evenTileRow 107) (evenTileL 107) (evenTileIdx 107)))

/-- Tile `107` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile107_cert : evenTile107 =
    tileCert gNode (evenTileS 107) (evenTileD 107) (evenTileW 107) evenNodeRowE
    (evenGroup (evenTileRow 107))
    (tileInput angular evenGroup (evenTileRow 107) (evenTileL 107) (evenTileIdx 107)) ∧
    tileCheck angular (evenTileL 107) (evenTileW 107)
      (evenGroup (evenTileRow 107)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 107)))
      evenTile107 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `108` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile108 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 108) (evenTileD 108) (evenTileW 108) evenNodeRowE
    (evenGroup (evenTileRow 108))
    (tileInput angular evenGroup (evenTileRow 108) (evenTileL 108) (evenTileIdx 108)))

/-- Tile `108` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile108_cert : evenTile108 =
    tileCert gNode (evenTileS 108) (evenTileD 108) (evenTileW 108) evenNodeRowE
    (evenGroup (evenTileRow 108))
    (tileInput angular evenGroup (evenTileRow 108) (evenTileL 108) (evenTileIdx 108)) ∧
    tileCheck angular (evenTileL 108) (evenTileW 108)
      (evenGroup (evenTileRow 108)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 108)))
      evenTile108 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `109` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile109 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 109) (evenTileD 109) (evenTileW 109) evenNodeRowE
    (evenGroup (evenTileRow 109))
    (tileInput angular evenGroup (evenTileRow 109) (evenTileL 109) (evenTileIdx 109)))

/-- Tile `109` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile109_cert : evenTile109 =
    tileCert gNode (evenTileS 109) (evenTileD 109) (evenTileW 109) evenNodeRowE
    (evenGroup (evenTileRow 109))
    (tileInput angular evenGroup (evenTileRow 109) (evenTileL 109) (evenTileIdx 109)) ∧
    tileCheck angular (evenTileL 109) (evenTileW 109)
      (evenGroup (evenTileRow 109)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 109)))
      evenTile109 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `110` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile110 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 110) (evenTileD 110) (evenTileW 110) evenNodeRowE
    (evenGroup (evenTileRow 110))
    (tileInput angular evenGroup (evenTileRow 110) (evenTileL 110) (evenTileIdx 110)))

/-- Tile `110` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile110_cert : evenTile110 =
    tileCert gNode (evenTileS 110) (evenTileD 110) (evenTileW 110) evenNodeRowE
    (evenGroup (evenTileRow 110))
    (tileInput angular evenGroup (evenTileRow 110) (evenTileL 110) (evenTileIdx 110)) ∧
    tileCheck angular (evenTileL 110) (evenTileW 110)
      (evenGroup (evenTileRow 110)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 110)))
      evenTile110 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `111` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile111 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 111) (evenTileD 111) (evenTileW 111) evenNodeRowE
    (evenGroup (evenTileRow 111))
    (tileInput angular evenGroup (evenTileRow 111) (evenTileL 111) (evenTileIdx 111)))

/-- Tile `111` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile111_cert : evenTile111 =
    tileCert gNode (evenTileS 111) (evenTileD 111) (evenTileW 111) evenNodeRowE
    (evenGroup (evenTileRow 111))
    (tileInput angular evenGroup (evenTileRow 111) (evenTileL 111) (evenTileIdx 111)) ∧
    tileCheck angular (evenTileL 111) (evenTileW 111)
      (evenGroup (evenTileRow 111)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 111)))
      evenTile111 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `112` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile112 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 112) (evenTileD 112) (evenTileW 112) evenNodeRowE
    (evenGroup (evenTileRow 112))
    (tileInput angular evenGroup (evenTileRow 112) (evenTileL 112) (evenTileIdx 112)))

/-- Tile `112` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile112_cert : evenTile112 =
    tileCert gNode (evenTileS 112) (evenTileD 112) (evenTileW 112) evenNodeRowE
    (evenGroup (evenTileRow 112))
    (tileInput angular evenGroup (evenTileRow 112) (evenTileL 112) (evenTileIdx 112)) ∧
    tileCheck angular (evenTileL 112) (evenTileW 112)
      (evenGroup (evenTileRow 112)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 112)))
      evenTile112 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `113` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile113 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 113) (evenTileD 113) (evenTileW 113) evenNodeRowE
    (evenGroup (evenTileRow 113))
    (tileInput angular evenGroup (evenTileRow 113) (evenTileL 113) (evenTileIdx 113)))

/-- Tile `113` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile113_cert : evenTile113 =
    tileCert gNode (evenTileS 113) (evenTileD 113) (evenTileW 113) evenNodeRowE
    (evenGroup (evenTileRow 113))
    (tileInput angular evenGroup (evenTileRow 113) (evenTileL 113) (evenTileIdx 113)) ∧
    tileCheck angular (evenTileL 113) (evenTileW 113)
      (evenGroup (evenTileRow 113)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 113)))
      evenTile113 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `114` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile114 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 114) (evenTileD 114) (evenTileW 114) evenNodeRowE
    (evenGroup (evenTileRow 114))
    (tileInput angular evenGroup (evenTileRow 114) (evenTileL 114) (evenTileIdx 114)))

/-- Tile `114` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile114_cert : evenTile114 =
    tileCert gNode (evenTileS 114) (evenTileD 114) (evenTileW 114) evenNodeRowE
    (evenGroup (evenTileRow 114))
    (tileInput angular evenGroup (evenTileRow 114) (evenTileL 114) (evenTileIdx 114)) ∧
    tileCheck angular (evenTileL 114) (evenTileW 114)
      (evenGroup (evenTileRow 114)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 114)))
      evenTile114 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `115` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile115 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 115) (evenTileD 115) (evenTileW 115) evenNodeRowE
    (evenGroup (evenTileRow 115))
    (tileInput angular evenGroup (evenTileRow 115) (evenTileL 115) (evenTileIdx 115)))

/-- Tile `115` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile115_cert : evenTile115 =
    tileCert gNode (evenTileS 115) (evenTileD 115) (evenTileW 115) evenNodeRowE
    (evenGroup (evenTileRow 115))
    (tileInput angular evenGroup (evenTileRow 115) (evenTileL 115) (evenTileIdx 115)) ∧
    tileCheck angular (evenTileL 115) (evenTileW 115)
      (evenGroup (evenTileRow 115)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 115)))
      evenTile115 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
