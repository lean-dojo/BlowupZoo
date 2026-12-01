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
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 0 to 10 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile0_cert` to `evenTile10_cert` (one example each, the November `Q`): the
  literal is the tile program, every block passed its checks, and its angular rows are stored.

## Relations

`tileCert`, `tileInput`, `tileCheck` (`Exact/Ball/Pairing/Programs.lean`); `gNode` (`Nodes.lean`);
level 8's layout `evenTileS`, `evenTileD`, `evenTileW`, `evenTileRow`, `evenTileL`,
`evenTileIdx`. `EvenTiles.lean` collects the tiles.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The certified block outputs of tile `0` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile0 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 0) (evenTileD 0) (evenTileW 0) evenNodeRowE
    (evenGroup (evenTileRow 0))
    (tileInput angular evenGroup (evenTileRow 0) (evenTileL 0) (evenTileIdx 0)))

/-- Tile `0` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile0_cert : evenTile0 =
    tileCert gNode (evenTileS 0) (evenTileD 0) (evenTileW 0) evenNodeRowE
    (evenGroup (evenTileRow 0))
    (tileInput angular evenGroup (evenTileRow 0) (evenTileL 0) (evenTileIdx 0)) ∧
    tileCheck angular (evenTileL 0) (evenTileW 0)
      (evenGroup (evenTileRow 0)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 0)))
      evenTile0 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `1` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile1 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 1) (evenTileD 1) (evenTileW 1) evenNodeRowE
    (evenGroup (evenTileRow 1))
    (tileInput angular evenGroup (evenTileRow 1) (evenTileL 1) (evenTileIdx 1)))

/-- Tile `1` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile1_cert : evenTile1 =
    tileCert gNode (evenTileS 1) (evenTileD 1) (evenTileW 1) evenNodeRowE
    (evenGroup (evenTileRow 1))
    (tileInput angular evenGroup (evenTileRow 1) (evenTileL 1) (evenTileIdx 1)) ∧
    tileCheck angular (evenTileL 1) (evenTileW 1)
      (evenGroup (evenTileRow 1)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 1)))
      evenTile1 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `2` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile2 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 2) (evenTileD 2) (evenTileW 2) evenNodeRowE
    (evenGroup (evenTileRow 2))
    (tileInput angular evenGroup (evenTileRow 2) (evenTileL 2) (evenTileIdx 2)))

/-- Tile `2` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile2_cert : evenTile2 =
    tileCert gNode (evenTileS 2) (evenTileD 2) (evenTileW 2) evenNodeRowE
    (evenGroup (evenTileRow 2))
    (tileInput angular evenGroup (evenTileRow 2) (evenTileL 2) (evenTileIdx 2)) ∧
    tileCheck angular (evenTileL 2) (evenTileW 2)
      (evenGroup (evenTileRow 2)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 2)))
      evenTile2 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `3` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile3 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 3) (evenTileD 3) (evenTileW 3) evenNodeRowE
    (evenGroup (evenTileRow 3))
    (tileInput angular evenGroup (evenTileRow 3) (evenTileL 3) (evenTileIdx 3)))

/-- Tile `3` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile3_cert : evenTile3 =
    tileCert gNode (evenTileS 3) (evenTileD 3) (evenTileW 3) evenNodeRowE
    (evenGroup (evenTileRow 3))
    (tileInput angular evenGroup (evenTileRow 3) (evenTileL 3) (evenTileIdx 3)) ∧
    tileCheck angular (evenTileL 3) (evenTileW 3)
      (evenGroup (evenTileRow 3)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 3)))
      evenTile3 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `4` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile4 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 4) (evenTileD 4) (evenTileW 4) evenNodeRowE
    (evenGroup (evenTileRow 4))
    (tileInput angular evenGroup (evenTileRow 4) (evenTileL 4) (evenTileIdx 4)))

/-- Tile `4` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile4_cert : evenTile4 =
    tileCert gNode (evenTileS 4) (evenTileD 4) (evenTileW 4) evenNodeRowE
    (evenGroup (evenTileRow 4))
    (tileInput angular evenGroup (evenTileRow 4) (evenTileL 4) (evenTileIdx 4)) ∧
    tileCheck angular (evenTileL 4) (evenTileW 4)
      (evenGroup (evenTileRow 4)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 4)))
      evenTile4 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `5` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile5 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 5) (evenTileD 5) (evenTileW 5) evenNodeRowE
    (evenGroup (evenTileRow 5))
    (tileInput angular evenGroup (evenTileRow 5) (evenTileL 5) (evenTileIdx 5)))

/-- Tile `5` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile5_cert : evenTile5 =
    tileCert gNode (evenTileS 5) (evenTileD 5) (evenTileW 5) evenNodeRowE
    (evenGroup (evenTileRow 5))
    (tileInput angular evenGroup (evenTileRow 5) (evenTileL 5) (evenTileIdx 5)) ∧
    tileCheck angular (evenTileL 5) (evenTileW 5)
      (evenGroup (evenTileRow 5)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 5)))
      evenTile5 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `6` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile6 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 6) (evenTileD 6) (evenTileW 6) evenNodeRowE
    (evenGroup (evenTileRow 6))
    (tileInput angular evenGroup (evenTileRow 6) (evenTileL 6) (evenTileIdx 6)))

/-- Tile `6` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile6_cert : evenTile6 =
    tileCert gNode (evenTileS 6) (evenTileD 6) (evenTileW 6) evenNodeRowE
    (evenGroup (evenTileRow 6))
    (tileInput angular evenGroup (evenTileRow 6) (evenTileL 6) (evenTileIdx 6)) ∧
    tileCheck angular (evenTileL 6) (evenTileW 6)
      (evenGroup (evenTileRow 6)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 6)))
      evenTile6 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `7` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile7 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 7) (evenTileD 7) (evenTileW 7) evenNodeRowE
    (evenGroup (evenTileRow 7))
    (tileInput angular evenGroup (evenTileRow 7) (evenTileL 7) (evenTileIdx 7)))

/-- Tile `7` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile7_cert : evenTile7 =
    tileCert gNode (evenTileS 7) (evenTileD 7) (evenTileW 7) evenNodeRowE
    (evenGroup (evenTileRow 7))
    (tileInput angular evenGroup (evenTileRow 7) (evenTileL 7) (evenTileIdx 7)) ∧
    tileCheck angular (evenTileL 7) (evenTileW 7)
      (evenGroup (evenTileRow 7)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 7)))
      evenTile7 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `8` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile8 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 8) (evenTileD 8) (evenTileW 8) evenNodeRowE
    (evenGroup (evenTileRow 8))
    (tileInput angular evenGroup (evenTileRow 8) (evenTileL 8) (evenTileIdx 8)))

/-- Tile `8` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile8_cert : evenTile8 =
    tileCert gNode (evenTileS 8) (evenTileD 8) (evenTileW 8) evenNodeRowE
    (evenGroup (evenTileRow 8))
    (tileInput angular evenGroup (evenTileRow 8) (evenTileL 8) (evenTileIdx 8)) ∧
    tileCheck angular (evenTileL 8) (evenTileW 8)
      (evenGroup (evenTileRow 8)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 8)))
      evenTile8 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `9` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile9 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 9) (evenTileD 9) (evenTileW 9) evenNodeRowE
    (evenGroup (evenTileRow 9))
    (tileInput angular evenGroup (evenTileRow 9) (evenTileL 9) (evenTileIdx 9)))

/-- Tile `9` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile9_cert : evenTile9 =
    tileCert gNode (evenTileS 9) (evenTileD 9) (evenTileW 9) evenNodeRowE
    (evenGroup (evenTileRow 9))
    (tileInput angular evenGroup (evenTileRow 9) (evenTileL 9) (evenTileIdx 9)) ∧
    tileCheck angular (evenTileL 9) (evenTileW 9)
      (evenGroup (evenTileRow 9)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 9)))
      evenTile9 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `10` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile10 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 10) (evenTileD 10) (evenTileW 10) evenNodeRowE
    (evenGroup (evenTileRow 10))
    (tileInput angular evenGroup (evenTileRow 10) (evenTileL 10) (evenTileIdx 10)))

/-- Tile `10` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile10_cert : evenTile10 =
    tileCert gNode (evenTileS 10) (evenTileD 10) (evenTileW 10) evenNodeRowE
    (evenGroup (evenTileRow 10))
    (tileInput angular evenGroup (evenTileRow 10) (evenTileL 10) (evenTileIdx 10)) ∧
    tileCheck angular (evenTileL 10) (evenTileW 10)
      (evenGroup (evenTileRow 10)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 10)))
      evenTile10 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
