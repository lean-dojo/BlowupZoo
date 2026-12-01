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
# Tiles 11 to 21 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile11_cert` to `oddTile21_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `11` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile11 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 11) (oddTileD 11) (oddTileW 11) oddNodeRowE
    (oddGroup (oddTileRow 11))
    (tileInput angular oddGroup (oddTileRow 11) (oddTileL 11) (oddTileIdx 11)))

/-- Tile `11` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile11_cert : oddTile11 =
    tileCert gNode (oddTileS 11) (oddTileD 11) (oddTileW 11) oddNodeRowE
    (oddGroup (oddTileRow 11))
    (tileInput angular oddGroup (oddTileRow 11) (oddTileL 11) (oddTileIdx 11)) ∧
    tileCheck angular (oddTileL 11) (oddTileW 11)
      (oddGroup (oddTileRow 11)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 11)))
      oddTile11 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `12` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile12 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 12) (oddTileD 12) (oddTileW 12) oddNodeRowE
    (oddGroup (oddTileRow 12))
    (tileInput angular oddGroup (oddTileRow 12) (oddTileL 12) (oddTileIdx 12)))

/-- Tile `12` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile12_cert : oddTile12 =
    tileCert gNode (oddTileS 12) (oddTileD 12) (oddTileW 12) oddNodeRowE
    (oddGroup (oddTileRow 12))
    (tileInput angular oddGroup (oddTileRow 12) (oddTileL 12) (oddTileIdx 12)) ∧
    tileCheck angular (oddTileL 12) (oddTileW 12)
      (oddGroup (oddTileRow 12)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 12)))
      oddTile12 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `13` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile13 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 13) (oddTileD 13) (oddTileW 13) oddNodeRowE
    (oddGroup (oddTileRow 13))
    (tileInput angular oddGroup (oddTileRow 13) (oddTileL 13) (oddTileIdx 13)))

/-- Tile `13` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile13_cert : oddTile13 =
    tileCert gNode (oddTileS 13) (oddTileD 13) (oddTileW 13) oddNodeRowE
    (oddGroup (oddTileRow 13))
    (tileInput angular oddGroup (oddTileRow 13) (oddTileL 13) (oddTileIdx 13)) ∧
    tileCheck angular (oddTileL 13) (oddTileW 13)
      (oddGroup (oddTileRow 13)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 13)))
      oddTile13 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `14` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile14 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 14) (oddTileD 14) (oddTileW 14) oddNodeRowE
    (oddGroup (oddTileRow 14))
    (tileInput angular oddGroup (oddTileRow 14) (oddTileL 14) (oddTileIdx 14)))

/-- Tile `14` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile14_cert : oddTile14 =
    tileCert gNode (oddTileS 14) (oddTileD 14) (oddTileW 14) oddNodeRowE
    (oddGroup (oddTileRow 14))
    (tileInput angular oddGroup (oddTileRow 14) (oddTileL 14) (oddTileIdx 14)) ∧
    tileCheck angular (oddTileL 14) (oddTileW 14)
      (oddGroup (oddTileRow 14)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 14)))
      oddTile14 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `15` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile15 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 15) (oddTileD 15) (oddTileW 15) oddNodeRowE
    (oddGroup (oddTileRow 15))
    (tileInput angular oddGroup (oddTileRow 15) (oddTileL 15) (oddTileIdx 15)))

/-- Tile `15` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile15_cert : oddTile15 =
    tileCert gNode (oddTileS 15) (oddTileD 15) (oddTileW 15) oddNodeRowE
    (oddGroup (oddTileRow 15))
    (tileInput angular oddGroup (oddTileRow 15) (oddTileL 15) (oddTileIdx 15)) ∧
    tileCheck angular (oddTileL 15) (oddTileW 15)
      (oddGroup (oddTileRow 15)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 15)))
      oddTile15 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `16` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile16 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 16) (oddTileD 16) (oddTileW 16) oddNodeRowE
    (oddGroup (oddTileRow 16))
    (tileInput angular oddGroup (oddTileRow 16) (oddTileL 16) (oddTileIdx 16)))

/-- Tile `16` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile16_cert : oddTile16 =
    tileCert gNode (oddTileS 16) (oddTileD 16) (oddTileW 16) oddNodeRowE
    (oddGroup (oddTileRow 16))
    (tileInput angular oddGroup (oddTileRow 16) (oddTileL 16) (oddTileIdx 16)) ∧
    tileCheck angular (oddTileL 16) (oddTileW 16)
      (oddGroup (oddTileRow 16)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 16)))
      oddTile16 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `17` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile17 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 17) (oddTileD 17) (oddTileW 17) oddNodeRowE
    (oddGroup (oddTileRow 17))
    (tileInput angular oddGroup (oddTileRow 17) (oddTileL 17) (oddTileIdx 17)))

/-- Tile `17` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile17_cert : oddTile17 =
    tileCert gNode (oddTileS 17) (oddTileD 17) (oddTileW 17) oddNodeRowE
    (oddGroup (oddTileRow 17))
    (tileInput angular oddGroup (oddTileRow 17) (oddTileL 17) (oddTileIdx 17)) ∧
    tileCheck angular (oddTileL 17) (oddTileW 17)
      (oddGroup (oddTileRow 17)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 17)))
      oddTile17 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `18` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile18 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 18) (oddTileD 18) (oddTileW 18) oddNodeRowE
    (oddGroup (oddTileRow 18))
    (tileInput angular oddGroup (oddTileRow 18) (oddTileL 18) (oddTileIdx 18)))

/-- Tile `18` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile18_cert : oddTile18 =
    tileCert gNode (oddTileS 18) (oddTileD 18) (oddTileW 18) oddNodeRowE
    (oddGroup (oddTileRow 18))
    (tileInput angular oddGroup (oddTileRow 18) (oddTileL 18) (oddTileIdx 18)) ∧
    tileCheck angular (oddTileL 18) (oddTileW 18)
      (oddGroup (oddTileRow 18)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 18)))
      oddTile18 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `19` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile19 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 19) (oddTileD 19) (oddTileW 19) oddNodeRowE
    (oddGroup (oddTileRow 19))
    (tileInput angular oddGroup (oddTileRow 19) (oddTileL 19) (oddTileIdx 19)))

/-- Tile `19` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile19_cert : oddTile19 =
    tileCert gNode (oddTileS 19) (oddTileD 19) (oddTileW 19) oddNodeRowE
    (oddGroup (oddTileRow 19))
    (tileInput angular oddGroup (oddTileRow 19) (oddTileL 19) (oddTileIdx 19)) ∧
    tileCheck angular (oddTileL 19) (oddTileW 19)
      (oddGroup (oddTileRow 19)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 19)))
      oddTile19 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `20` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile20 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 20) (oddTileD 20) (oddTileW 20) oddNodeRowE
    (oddGroup (oddTileRow 20))
    (tileInput angular oddGroup (oddTileRow 20) (oddTileL 20) (oddTileIdx 20)))

/-- Tile `20` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile20_cert : oddTile20 =
    tileCert gNode (oddTileS 20) (oddTileD 20) (oddTileW 20) oddNodeRowE
    (oddGroup (oddTileRow 20))
    (tileInput angular oddGroup (oddTileRow 20) (oddTileL 20) (oddTileIdx 20)) ∧
    tileCheck angular (oddTileL 20) (oddTileW 20)
      (oddGroup (oddTileRow 20)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 20)))
      oddTile20 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `21` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile21 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 21) (oddTileD 21) (oddTileW 21) oddNodeRowE
    (oddGroup (oddTileRow 21))
    (tileInput angular oddGroup (oddTileRow 21) (oddTileL 21) (oddTileIdx 21)))

/-- Tile `21` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile21_cert : oddTile21 =
    tileCert gNode (oddTileS 21) (oddTileD 21) (oddTileW 21) oddNodeRowE
    (oddGroup (oddTileRow 21))
    (tileInput angular oddGroup (oddTileRow 21) (oddTileL 21) (oddTileIdx 21)) ∧
    tileCheck angular (oddTileL 21) (oddTileW 21)
      (oddGroup (oddTileRow 21)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 21)))
      oddTile21 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
