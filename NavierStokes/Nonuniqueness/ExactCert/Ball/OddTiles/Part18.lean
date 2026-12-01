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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part15
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 219 to 225 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile219_cert` to `oddTile225_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `219` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile219 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 219) (oddTileD 219) (oddTileW 219) oddNodeRowE
    (oddGroup (oddTileRow 219))
    (tileInput angular oddGroup (oddTileRow 219) (oddTileL 219) (oddTileIdx 219)))

/-- Tile `219` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile219_cert : oddTile219 =
    tileCert gNode (oddTileS 219) (oddTileD 219) (oddTileW 219) oddNodeRowE
    (oddGroup (oddTileRow 219))
    (tileInput angular oddGroup (oddTileRow 219) (oddTileL 219) (oddTileIdx 219)) ∧
    tileCheck angular (oddTileL 219) (oddTileW 219)
      (oddGroup (oddTileRow 219)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 219)))
      oddTile219 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `220` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile220 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 220) (oddTileD 220) (oddTileW 220) oddNodeRowE
    (oddGroup (oddTileRow 220))
    (tileInput angular oddGroup (oddTileRow 220) (oddTileL 220) (oddTileIdx 220)))

/-- Tile `220` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile220_cert : oddTile220 =
    tileCert gNode (oddTileS 220) (oddTileD 220) (oddTileW 220) oddNodeRowE
    (oddGroup (oddTileRow 220))
    (tileInput angular oddGroup (oddTileRow 220) (oddTileL 220) (oddTileIdx 220)) ∧
    tileCheck angular (oddTileL 220) (oddTileW 220)
      (oddGroup (oddTileRow 220)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 220)))
      oddTile220 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `221` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile221 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 221) (oddTileD 221) (oddTileW 221) oddNodeRowE
    (oddGroup (oddTileRow 221))
    (tileInput angular oddGroup (oddTileRow 221) (oddTileL 221) (oddTileIdx 221)))

/-- Tile `221` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile221_cert : oddTile221 =
    tileCert gNode (oddTileS 221) (oddTileD 221) (oddTileW 221) oddNodeRowE
    (oddGroup (oddTileRow 221))
    (tileInput angular oddGroup (oddTileRow 221) (oddTileL 221) (oddTileIdx 221)) ∧
    tileCheck angular (oddTileL 221) (oddTileW 221)
      (oddGroup (oddTileRow 221)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 221)))
      oddTile221 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `222` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile222 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 222) (oddTileD 222) (oddTileW 222) oddNodeRowE
    (oddGroup (oddTileRow 222))
    (tileInput angular oddGroup (oddTileRow 222) (oddTileL 222) (oddTileIdx 222)))

/-- Tile `222` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile222_cert : oddTile222 =
    tileCert gNode (oddTileS 222) (oddTileD 222) (oddTileW 222) oddNodeRowE
    (oddGroup (oddTileRow 222))
    (tileInput angular oddGroup (oddTileRow 222) (oddTileL 222) (oddTileIdx 222)) ∧
    tileCheck angular (oddTileL 222) (oddTileW 222)
      (oddGroup (oddTileRow 222)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 222)))
      oddTile222 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `223` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile223 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 223) (oddTileD 223) (oddTileW 223) oddNodeRowE
    (oddGroup (oddTileRow 223))
    (tileInput angular oddGroup (oddTileRow 223) (oddTileL 223) (oddTileIdx 223)))

/-- Tile `223` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile223_cert : oddTile223 =
    tileCert gNode (oddTileS 223) (oddTileD 223) (oddTileW 223) oddNodeRowE
    (oddGroup (oddTileRow 223))
    (tileInput angular oddGroup (oddTileRow 223) (oddTileL 223) (oddTileIdx 223)) ∧
    tileCheck angular (oddTileL 223) (oddTileW 223)
      (oddGroup (oddTileRow 223)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 223)))
      oddTile223 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `224` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile224 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 224) (oddTileD 224) (oddTileW 224) oddNodeRowE
    (oddGroup (oddTileRow 224))
    (tileInput angular oddGroup (oddTileRow 224) (oddTileL 224) (oddTileIdx 224)))

/-- Tile `224` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile224_cert : oddTile224 =
    tileCert gNode (oddTileS 224) (oddTileD 224) (oddTileW 224) oddNodeRowE
    (oddGroup (oddTileRow 224))
    (tileInput angular oddGroup (oddTileRow 224) (oddTileL 224) (oddTileIdx 224)) ∧
    tileCheck angular (oddTileL 224) (oddTileW 224)
      (oddGroup (oddTileRow 224)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 224)))
      oddTile224 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `225` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile225 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 225) (oddTileD 225) (oddTileW 225) oddNodeRowE
    (oddGroup (oddTileRow 225))
    (tileInput angular oddGroup (oddTileRow 225) (oddTileL 225) (oddTileIdx 225)))

/-- Tile `225` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile225_cert : oddTile225 =
    tileCert gNode (oddTileS 225) (oddTileD 225) (oddTileW 225) oddNodeRowE
    (oddGroup (oddTileRow 225))
    (tileInput angular oddGroup (oddTileRow 225) (oddTileL 225) (oddTileIdx 225)) ∧
    tileCheck angular (oddTileL 225) (oddTileW 225)
      (oddGroup (oddTileRow 225)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 225)))
      oddTile225 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
