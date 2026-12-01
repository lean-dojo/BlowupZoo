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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part0
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 34 to 44 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile34_cert` to `oddTile44_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `34` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile34 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 34) (oddTileD 34) (oddTileW 34) oddNodeRowE
    (oddGroup (oddTileRow 34))
    (tileInput angular oddGroup (oddTileRow 34) (oddTileL 34) (oddTileIdx 34)))

/-- Tile `34` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile34_cert : oddTile34 =
    tileCert gNode (oddTileS 34) (oddTileD 34) (oddTileW 34) oddNodeRowE
    (oddGroup (oddTileRow 34))
    (tileInput angular oddGroup (oddTileRow 34) (oddTileL 34) (oddTileIdx 34)) ∧
    tileCheck angular (oddTileL 34) (oddTileW 34)
      (oddGroup (oddTileRow 34)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 34)))
      oddTile34 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `35` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile35 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 35) (oddTileD 35) (oddTileW 35) oddNodeRowE
    (oddGroup (oddTileRow 35))
    (tileInput angular oddGroup (oddTileRow 35) (oddTileL 35) (oddTileIdx 35)))

/-- Tile `35` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile35_cert : oddTile35 =
    tileCert gNode (oddTileS 35) (oddTileD 35) (oddTileW 35) oddNodeRowE
    (oddGroup (oddTileRow 35))
    (tileInput angular oddGroup (oddTileRow 35) (oddTileL 35) (oddTileIdx 35)) ∧
    tileCheck angular (oddTileL 35) (oddTileW 35)
      (oddGroup (oddTileRow 35)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 35)))
      oddTile35 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `36` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile36 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 36) (oddTileD 36) (oddTileW 36) oddNodeRowE
    (oddGroup (oddTileRow 36))
    (tileInput angular oddGroup (oddTileRow 36) (oddTileL 36) (oddTileIdx 36)))

/-- Tile `36` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile36_cert : oddTile36 =
    tileCert gNode (oddTileS 36) (oddTileD 36) (oddTileW 36) oddNodeRowE
    (oddGroup (oddTileRow 36))
    (tileInput angular oddGroup (oddTileRow 36) (oddTileL 36) (oddTileIdx 36)) ∧
    tileCheck angular (oddTileL 36) (oddTileW 36)
      (oddGroup (oddTileRow 36)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 36)))
      oddTile36 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `37` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile37 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 37) (oddTileD 37) (oddTileW 37) oddNodeRowE
    (oddGroup (oddTileRow 37))
    (tileInput angular oddGroup (oddTileRow 37) (oddTileL 37) (oddTileIdx 37)))

/-- Tile `37` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile37_cert : oddTile37 =
    tileCert gNode (oddTileS 37) (oddTileD 37) (oddTileW 37) oddNodeRowE
    (oddGroup (oddTileRow 37))
    (tileInput angular oddGroup (oddTileRow 37) (oddTileL 37) (oddTileIdx 37)) ∧
    tileCheck angular (oddTileL 37) (oddTileW 37)
      (oddGroup (oddTileRow 37)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 37)))
      oddTile37 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `38` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile38 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 38) (oddTileD 38) (oddTileW 38) oddNodeRowE
    (oddGroup (oddTileRow 38))
    (tileInput angular oddGroup (oddTileRow 38) (oddTileL 38) (oddTileIdx 38)))

/-- Tile `38` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile38_cert : oddTile38 =
    tileCert gNode (oddTileS 38) (oddTileD 38) (oddTileW 38) oddNodeRowE
    (oddGroup (oddTileRow 38))
    (tileInput angular oddGroup (oddTileRow 38) (oddTileL 38) (oddTileIdx 38)) ∧
    tileCheck angular (oddTileL 38) (oddTileW 38)
      (oddGroup (oddTileRow 38)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 38)))
      oddTile38 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `39` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile39 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 39) (oddTileD 39) (oddTileW 39) oddNodeRowE
    (oddGroup (oddTileRow 39))
    (tileInput angular oddGroup (oddTileRow 39) (oddTileL 39) (oddTileIdx 39)))

/-- Tile `39` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile39_cert : oddTile39 =
    tileCert gNode (oddTileS 39) (oddTileD 39) (oddTileW 39) oddNodeRowE
    (oddGroup (oddTileRow 39))
    (tileInput angular oddGroup (oddTileRow 39) (oddTileL 39) (oddTileIdx 39)) ∧
    tileCheck angular (oddTileL 39) (oddTileW 39)
      (oddGroup (oddTileRow 39)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 39)))
      oddTile39 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `40` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile40 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 40) (oddTileD 40) (oddTileW 40) oddNodeRowE
    (oddGroup (oddTileRow 40))
    (tileInput angular oddGroup (oddTileRow 40) (oddTileL 40) (oddTileIdx 40)))

/-- Tile `40` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile40_cert : oddTile40 =
    tileCert gNode (oddTileS 40) (oddTileD 40) (oddTileW 40) oddNodeRowE
    (oddGroup (oddTileRow 40))
    (tileInput angular oddGroup (oddTileRow 40) (oddTileL 40) (oddTileIdx 40)) ∧
    tileCheck angular (oddTileL 40) (oddTileW 40)
      (oddGroup (oddTileRow 40)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 40)))
      oddTile40 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `41` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile41 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 41) (oddTileD 41) (oddTileW 41) oddNodeRowE
    (oddGroup (oddTileRow 41))
    (tileInput angular oddGroup (oddTileRow 41) (oddTileL 41) (oddTileIdx 41)))

/-- Tile `41` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile41_cert : oddTile41 =
    tileCert gNode (oddTileS 41) (oddTileD 41) (oddTileW 41) oddNodeRowE
    (oddGroup (oddTileRow 41))
    (tileInput angular oddGroup (oddTileRow 41) (oddTileL 41) (oddTileIdx 41)) ∧
    tileCheck angular (oddTileL 41) (oddTileW 41)
      (oddGroup (oddTileRow 41)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 41)))
      oddTile41 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `42` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile42 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 42) (oddTileD 42) (oddTileW 42) oddNodeRowE
    (oddGroup (oddTileRow 42))
    (tileInput angular oddGroup (oddTileRow 42) (oddTileL 42) (oddTileIdx 42)))

/-- Tile `42` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile42_cert : oddTile42 =
    tileCert gNode (oddTileS 42) (oddTileD 42) (oddTileW 42) oddNodeRowE
    (oddGroup (oddTileRow 42))
    (tileInput angular oddGroup (oddTileRow 42) (oddTileL 42) (oddTileIdx 42)) ∧
    tileCheck angular (oddTileL 42) (oddTileW 42)
      (oddGroup (oddTileRow 42)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 42)))
      oddTile42 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `43` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile43 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 43) (oddTileD 43) (oddTileW 43) oddNodeRowE
    (oddGroup (oddTileRow 43))
    (tileInput angular oddGroup (oddTileRow 43) (oddTileL 43) (oddTileIdx 43)))

/-- Tile `43` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile43_cert : oddTile43 =
    tileCert gNode (oddTileS 43) (oddTileD 43) (oddTileW 43) oddNodeRowE
    (oddGroup (oddTileRow 43))
    (tileInput angular oddGroup (oddTileRow 43) (oddTileL 43) (oddTileIdx 43)) ∧
    tileCheck angular (oddTileL 43) (oddTileW 43)
      (oddGroup (oddTileRow 43)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 43)))
      oddTile43 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `44` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile44 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 44) (oddTileD 44) (oddTileW 44) oddNodeRowE
    (oddGroup (oddTileRow 44))
    (tileInput angular oddGroup (oddTileRow 44) (oddTileL 44) (oddTileIdx 44)))

/-- Tile `44` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile44_cert : oddTile44 =
    tileCert gNode (oddTileS 44) (oddTileD 44) (oddTileW 44) oddNodeRowE
    (oddGroup (oddTileRow 44))
    (tileInput angular oddGroup (oddTileRow 44) (oddTileL 44) (oddTileIdx 44)) ∧
    tileCheck angular (oddTileL 44) (oddTileW 44)
      (oddGroup (oddTileRow 44)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 44)))
      oddTile44 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
