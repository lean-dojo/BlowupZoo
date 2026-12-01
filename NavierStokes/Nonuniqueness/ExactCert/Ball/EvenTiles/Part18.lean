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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part15
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 218 to 224 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile218_cert` to `evenTile224_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `218` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile218 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 218) (evenTileD 218) (evenTileW 218) evenNodeRowE
    (evenGroup (evenTileRow 218))
    (tileInput angular evenGroup (evenTileRow 218) (evenTileL 218) (evenTileIdx 218)))

/-- Tile `218` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile218_cert : evenTile218 =
    tileCert gNode (evenTileS 218) (evenTileD 218) (evenTileW 218) evenNodeRowE
    (evenGroup (evenTileRow 218))
    (tileInput angular evenGroup (evenTileRow 218) (evenTileL 218) (evenTileIdx 218)) ∧
    tileCheck angular (evenTileL 218) (evenTileW 218)
      (evenGroup (evenTileRow 218)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 218)))
      evenTile218 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `219` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile219 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 219) (evenTileD 219) (evenTileW 219) evenNodeRowE
    (evenGroup (evenTileRow 219))
    (tileInput angular evenGroup (evenTileRow 219) (evenTileL 219) (evenTileIdx 219)))

/-- Tile `219` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile219_cert : evenTile219 =
    tileCert gNode (evenTileS 219) (evenTileD 219) (evenTileW 219) evenNodeRowE
    (evenGroup (evenTileRow 219))
    (tileInput angular evenGroup (evenTileRow 219) (evenTileL 219) (evenTileIdx 219)) ∧
    tileCheck angular (evenTileL 219) (evenTileW 219)
      (evenGroup (evenTileRow 219)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 219)))
      evenTile219 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `220` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile220 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 220) (evenTileD 220) (evenTileW 220) evenNodeRowE
    (evenGroup (evenTileRow 220))
    (tileInput angular evenGroup (evenTileRow 220) (evenTileL 220) (evenTileIdx 220)))

/-- Tile `220` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile220_cert : evenTile220 =
    tileCert gNode (evenTileS 220) (evenTileD 220) (evenTileW 220) evenNodeRowE
    (evenGroup (evenTileRow 220))
    (tileInput angular evenGroup (evenTileRow 220) (evenTileL 220) (evenTileIdx 220)) ∧
    tileCheck angular (evenTileL 220) (evenTileW 220)
      (evenGroup (evenTileRow 220)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 220)))
      evenTile220 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `221` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile221 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 221) (evenTileD 221) (evenTileW 221) evenNodeRowE
    (evenGroup (evenTileRow 221))
    (tileInput angular evenGroup (evenTileRow 221) (evenTileL 221) (evenTileIdx 221)))

/-- Tile `221` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile221_cert : evenTile221 =
    tileCert gNode (evenTileS 221) (evenTileD 221) (evenTileW 221) evenNodeRowE
    (evenGroup (evenTileRow 221))
    (tileInput angular evenGroup (evenTileRow 221) (evenTileL 221) (evenTileIdx 221)) ∧
    tileCheck angular (evenTileL 221) (evenTileW 221)
      (evenGroup (evenTileRow 221)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 221)))
      evenTile221 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `222` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile222 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 222) (evenTileD 222) (evenTileW 222) evenNodeRowE
    (evenGroup (evenTileRow 222))
    (tileInput angular evenGroup (evenTileRow 222) (evenTileL 222) (evenTileIdx 222)))

/-- Tile `222` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile222_cert : evenTile222 =
    tileCert gNode (evenTileS 222) (evenTileD 222) (evenTileW 222) evenNodeRowE
    (evenGroup (evenTileRow 222))
    (tileInput angular evenGroup (evenTileRow 222) (evenTileL 222) (evenTileIdx 222)) ∧
    tileCheck angular (evenTileL 222) (evenTileW 222)
      (evenGroup (evenTileRow 222)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 222)))
      evenTile222 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `223` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile223 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 223) (evenTileD 223) (evenTileW 223) evenNodeRowE
    (evenGroup (evenTileRow 223))
    (tileInput angular evenGroup (evenTileRow 223) (evenTileL 223) (evenTileIdx 223)))

/-- Tile `223` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile223_cert : evenTile223 =
    tileCert gNode (evenTileS 223) (evenTileD 223) (evenTileW 223) evenNodeRowE
    (evenGroup (evenTileRow 223))
    (tileInput angular evenGroup (evenTileRow 223) (evenTileL 223) (evenTileIdx 223)) ∧
    tileCheck angular (evenTileL 223) (evenTileW 223)
      (evenGroup (evenTileRow 223)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 223)))
      evenTile223 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `224` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile224 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 224) (evenTileD 224) (evenTileW 224) evenNodeRowE
    (evenGroup (evenTileRow 224))
    (tileInput angular evenGroup (evenTileRow 224) (evenTileL 224) (evenTileIdx 224)))

/-- Tile `224` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile224_cert : evenTile224 =
    tileCert gNode (evenTileS 224) (evenTileD 224) (evenTileW 224) evenNodeRowE
    (evenGroup (evenTileRow 224))
    (tileInput angular evenGroup (evenTileRow 224) (evenTileL 224) (evenTileIdx 224)) ∧
    tileCheck angular (evenTileL 224) (evenTileW 224)
      (evenGroup (evenTileRow 224)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 224)))
      evenTile224 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
