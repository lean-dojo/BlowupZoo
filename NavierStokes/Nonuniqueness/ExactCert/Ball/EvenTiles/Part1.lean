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
# Tiles 11 to 22 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile11_cert` to `evenTile22_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `11` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile11 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 11) (evenTileD 11) (evenTileW 11) evenNodeRowE
    (evenGroup (evenTileRow 11))
    (tileInput angular evenGroup (evenTileRow 11) (evenTileL 11) (evenTileIdx 11)))

/-- Tile `11` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile11_cert : evenTile11 =
    tileCert gNode (evenTileS 11) (evenTileD 11) (evenTileW 11) evenNodeRowE
    (evenGroup (evenTileRow 11))
    (tileInput angular evenGroup (evenTileRow 11) (evenTileL 11) (evenTileIdx 11)) ∧
    tileCheck angular (evenTileL 11) (evenTileW 11)
      (evenGroup (evenTileRow 11)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 11)))
      evenTile11 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `12` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile12 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 12) (evenTileD 12) (evenTileW 12) evenNodeRowE
    (evenGroup (evenTileRow 12))
    (tileInput angular evenGroup (evenTileRow 12) (evenTileL 12) (evenTileIdx 12)))

/-- Tile `12` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile12_cert : evenTile12 =
    tileCert gNode (evenTileS 12) (evenTileD 12) (evenTileW 12) evenNodeRowE
    (evenGroup (evenTileRow 12))
    (tileInput angular evenGroup (evenTileRow 12) (evenTileL 12) (evenTileIdx 12)) ∧
    tileCheck angular (evenTileL 12) (evenTileW 12)
      (evenGroup (evenTileRow 12)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 12)))
      evenTile12 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `13` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile13 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 13) (evenTileD 13) (evenTileW 13) evenNodeRowE
    (evenGroup (evenTileRow 13))
    (tileInput angular evenGroup (evenTileRow 13) (evenTileL 13) (evenTileIdx 13)))

/-- Tile `13` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile13_cert : evenTile13 =
    tileCert gNode (evenTileS 13) (evenTileD 13) (evenTileW 13) evenNodeRowE
    (evenGroup (evenTileRow 13))
    (tileInput angular evenGroup (evenTileRow 13) (evenTileL 13) (evenTileIdx 13)) ∧
    tileCheck angular (evenTileL 13) (evenTileW 13)
      (evenGroup (evenTileRow 13)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 13)))
      evenTile13 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `14` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile14 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 14) (evenTileD 14) (evenTileW 14) evenNodeRowE
    (evenGroup (evenTileRow 14))
    (tileInput angular evenGroup (evenTileRow 14) (evenTileL 14) (evenTileIdx 14)))

/-- Tile `14` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile14_cert : evenTile14 =
    tileCert gNode (evenTileS 14) (evenTileD 14) (evenTileW 14) evenNodeRowE
    (evenGroup (evenTileRow 14))
    (tileInput angular evenGroup (evenTileRow 14) (evenTileL 14) (evenTileIdx 14)) ∧
    tileCheck angular (evenTileL 14) (evenTileW 14)
      (evenGroup (evenTileRow 14)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 14)))
      evenTile14 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `15` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile15 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 15) (evenTileD 15) (evenTileW 15) evenNodeRowE
    (evenGroup (evenTileRow 15))
    (tileInput angular evenGroup (evenTileRow 15) (evenTileL 15) (evenTileIdx 15)))

/-- Tile `15` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile15_cert : evenTile15 =
    tileCert gNode (evenTileS 15) (evenTileD 15) (evenTileW 15) evenNodeRowE
    (evenGroup (evenTileRow 15))
    (tileInput angular evenGroup (evenTileRow 15) (evenTileL 15) (evenTileIdx 15)) ∧
    tileCheck angular (evenTileL 15) (evenTileW 15)
      (evenGroup (evenTileRow 15)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 15)))
      evenTile15 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `16` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile16 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 16) (evenTileD 16) (evenTileW 16) evenNodeRowE
    (evenGroup (evenTileRow 16))
    (tileInput angular evenGroup (evenTileRow 16) (evenTileL 16) (evenTileIdx 16)))

/-- Tile `16` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile16_cert : evenTile16 =
    tileCert gNode (evenTileS 16) (evenTileD 16) (evenTileW 16) evenNodeRowE
    (evenGroup (evenTileRow 16))
    (tileInput angular evenGroup (evenTileRow 16) (evenTileL 16) (evenTileIdx 16)) ∧
    tileCheck angular (evenTileL 16) (evenTileW 16)
      (evenGroup (evenTileRow 16)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 16)))
      evenTile16 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `17` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile17 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 17) (evenTileD 17) (evenTileW 17) evenNodeRowE
    (evenGroup (evenTileRow 17))
    (tileInput angular evenGroup (evenTileRow 17) (evenTileL 17) (evenTileIdx 17)))

/-- Tile `17` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile17_cert : evenTile17 =
    tileCert gNode (evenTileS 17) (evenTileD 17) (evenTileW 17) evenNodeRowE
    (evenGroup (evenTileRow 17))
    (tileInput angular evenGroup (evenTileRow 17) (evenTileL 17) (evenTileIdx 17)) ∧
    tileCheck angular (evenTileL 17) (evenTileW 17)
      (evenGroup (evenTileRow 17)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 17)))
      evenTile17 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `18` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile18 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 18) (evenTileD 18) (evenTileW 18) evenNodeRowE
    (evenGroup (evenTileRow 18))
    (tileInput angular evenGroup (evenTileRow 18) (evenTileL 18) (evenTileIdx 18)))

/-- Tile `18` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile18_cert : evenTile18 =
    tileCert gNode (evenTileS 18) (evenTileD 18) (evenTileW 18) evenNodeRowE
    (evenGroup (evenTileRow 18))
    (tileInput angular evenGroup (evenTileRow 18) (evenTileL 18) (evenTileIdx 18)) ∧
    tileCheck angular (evenTileL 18) (evenTileW 18)
      (evenGroup (evenTileRow 18)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 18)))
      evenTile18 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `19` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile19 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 19) (evenTileD 19) (evenTileW 19) evenNodeRowE
    (evenGroup (evenTileRow 19))
    (tileInput angular evenGroup (evenTileRow 19) (evenTileL 19) (evenTileIdx 19)))

/-- Tile `19` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile19_cert : evenTile19 =
    tileCert gNode (evenTileS 19) (evenTileD 19) (evenTileW 19) evenNodeRowE
    (evenGroup (evenTileRow 19))
    (tileInput angular evenGroup (evenTileRow 19) (evenTileL 19) (evenTileIdx 19)) ∧
    tileCheck angular (evenTileL 19) (evenTileW 19)
      (evenGroup (evenTileRow 19)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 19)))
      evenTile19 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `20` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile20 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 20) (evenTileD 20) (evenTileW 20) evenNodeRowE
    (evenGroup (evenTileRow 20))
    (tileInput angular evenGroup (evenTileRow 20) (evenTileL 20) (evenTileIdx 20)))

/-- Tile `20` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile20_cert : evenTile20 =
    tileCert gNode (evenTileS 20) (evenTileD 20) (evenTileW 20) evenNodeRowE
    (evenGroup (evenTileRow 20))
    (tileInput angular evenGroup (evenTileRow 20) (evenTileL 20) (evenTileIdx 20)) ∧
    tileCheck angular (evenTileL 20) (evenTileW 20)
      (evenGroup (evenTileRow 20)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 20)))
      evenTile20 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `21` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile21 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 21) (evenTileD 21) (evenTileW 21) evenNodeRowE
    (evenGroup (evenTileRow 21))
    (tileInput angular evenGroup (evenTileRow 21) (evenTileL 21) (evenTileIdx 21)))

/-- Tile `21` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile21_cert : evenTile21 =
    tileCert gNode (evenTileS 21) (evenTileD 21) (evenTileW 21) evenNodeRowE
    (evenGroup (evenTileRow 21))
    (tileInput angular evenGroup (evenTileRow 21) (evenTileL 21) (evenTileIdx 21)) ∧
    tileCheck angular (evenTileL 21) (evenTileW 21)
      (evenGroup (evenTileRow 21)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 21)))
      evenTile21 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `22` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile22 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 22) (evenTileD 22) (evenTileW 22) evenNodeRowE
    (evenGroup (evenTileRow 22))
    (tileInput angular evenGroup (evenTileRow 22) (evenTileL 22) (evenTileIdx 22)))

/-- Tile `22` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile22_cert : evenTile22 =
    tileCert gNode (evenTileS 22) (evenTileD 22) (evenTileW 22) evenNodeRowE
    (evenGroup (evenTileRow 22))
    (tileInput angular evenGroup (evenTileRow 22) (evenTileL 22) (evenTileIdx 22)) ∧
    tileCheck angular (evenTileL 22) (evenTileW 22)
      (evenGroup (evenTileRow 22)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 22)))
      evenTile22 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
