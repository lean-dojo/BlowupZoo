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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part1
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 45 to 55 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile45_cert` to `oddTile55_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `45` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile45 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 45) (oddTileD 45) (oddTileW 45) oddNodeRowE
    (oddGroup (oddTileRow 45))
    (tileInput angular oddGroup (oddTileRow 45) (oddTileL 45) (oddTileIdx 45)))

/-- Tile `45` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile45_cert : oddTile45 =
    tileCert gNode (oddTileS 45) (oddTileD 45) (oddTileW 45) oddNodeRowE
    (oddGroup (oddTileRow 45))
    (tileInput angular oddGroup (oddTileRow 45) (oddTileL 45) (oddTileIdx 45)) ∧
    tileCheck angular (oddTileL 45) (oddTileW 45)
      (oddGroup (oddTileRow 45)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 45)))
      oddTile45 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `46` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile46 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 46) (oddTileD 46) (oddTileW 46) oddNodeRowE
    (oddGroup (oddTileRow 46))
    (tileInput angular oddGroup (oddTileRow 46) (oddTileL 46) (oddTileIdx 46)))

/-- Tile `46` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile46_cert : oddTile46 =
    tileCert gNode (oddTileS 46) (oddTileD 46) (oddTileW 46) oddNodeRowE
    (oddGroup (oddTileRow 46))
    (tileInput angular oddGroup (oddTileRow 46) (oddTileL 46) (oddTileIdx 46)) ∧
    tileCheck angular (oddTileL 46) (oddTileW 46)
      (oddGroup (oddTileRow 46)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 46)))
      oddTile46 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `47` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile47 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 47) (oddTileD 47) (oddTileW 47) oddNodeRowE
    (oddGroup (oddTileRow 47))
    (tileInput angular oddGroup (oddTileRow 47) (oddTileL 47) (oddTileIdx 47)))

/-- Tile `47` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile47_cert : oddTile47 =
    tileCert gNode (oddTileS 47) (oddTileD 47) (oddTileW 47) oddNodeRowE
    (oddGroup (oddTileRow 47))
    (tileInput angular oddGroup (oddTileRow 47) (oddTileL 47) (oddTileIdx 47)) ∧
    tileCheck angular (oddTileL 47) (oddTileW 47)
      (oddGroup (oddTileRow 47)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 47)))
      oddTile47 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `48` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile48 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 48) (oddTileD 48) (oddTileW 48) oddNodeRowE
    (oddGroup (oddTileRow 48))
    (tileInput angular oddGroup (oddTileRow 48) (oddTileL 48) (oddTileIdx 48)))

/-- Tile `48` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile48_cert : oddTile48 =
    tileCert gNode (oddTileS 48) (oddTileD 48) (oddTileW 48) oddNodeRowE
    (oddGroup (oddTileRow 48))
    (tileInput angular oddGroup (oddTileRow 48) (oddTileL 48) (oddTileIdx 48)) ∧
    tileCheck angular (oddTileL 48) (oddTileW 48)
      (oddGroup (oddTileRow 48)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 48)))
      oddTile48 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `49` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile49 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 49) (oddTileD 49) (oddTileW 49) oddNodeRowE
    (oddGroup (oddTileRow 49))
    (tileInput angular oddGroup (oddTileRow 49) (oddTileL 49) (oddTileIdx 49)))

/-- Tile `49` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile49_cert : oddTile49 =
    tileCert gNode (oddTileS 49) (oddTileD 49) (oddTileW 49) oddNodeRowE
    (oddGroup (oddTileRow 49))
    (tileInput angular oddGroup (oddTileRow 49) (oddTileL 49) (oddTileIdx 49)) ∧
    tileCheck angular (oddTileL 49) (oddTileW 49)
      (oddGroup (oddTileRow 49)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 49)))
      oddTile49 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `50` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile50 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 50) (oddTileD 50) (oddTileW 50) oddNodeRowE
    (oddGroup (oddTileRow 50))
    (tileInput angular oddGroup (oddTileRow 50) (oddTileL 50) (oddTileIdx 50)))

/-- Tile `50` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile50_cert : oddTile50 =
    tileCert gNode (oddTileS 50) (oddTileD 50) (oddTileW 50) oddNodeRowE
    (oddGroup (oddTileRow 50))
    (tileInput angular oddGroup (oddTileRow 50) (oddTileL 50) (oddTileIdx 50)) ∧
    tileCheck angular (oddTileL 50) (oddTileW 50)
      (oddGroup (oddTileRow 50)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 50)))
      oddTile50 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `51` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile51 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 51) (oddTileD 51) (oddTileW 51) oddNodeRowE
    (oddGroup (oddTileRow 51))
    (tileInput angular oddGroup (oddTileRow 51) (oddTileL 51) (oddTileIdx 51)))

/-- Tile `51` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile51_cert : oddTile51 =
    tileCert gNode (oddTileS 51) (oddTileD 51) (oddTileW 51) oddNodeRowE
    (oddGroup (oddTileRow 51))
    (tileInput angular oddGroup (oddTileRow 51) (oddTileL 51) (oddTileIdx 51)) ∧
    tileCheck angular (oddTileL 51) (oddTileW 51)
      (oddGroup (oddTileRow 51)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 51)))
      oddTile51 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `52` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile52 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 52) (oddTileD 52) (oddTileW 52) oddNodeRowE
    (oddGroup (oddTileRow 52))
    (tileInput angular oddGroup (oddTileRow 52) (oddTileL 52) (oddTileIdx 52)))

/-- Tile `52` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile52_cert : oddTile52 =
    tileCert gNode (oddTileS 52) (oddTileD 52) (oddTileW 52) oddNodeRowE
    (oddGroup (oddTileRow 52))
    (tileInput angular oddGroup (oddTileRow 52) (oddTileL 52) (oddTileIdx 52)) ∧
    tileCheck angular (oddTileL 52) (oddTileW 52)
      (oddGroup (oddTileRow 52)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 52)))
      oddTile52 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `53` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile53 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 53) (oddTileD 53) (oddTileW 53) oddNodeRowE
    (oddGroup (oddTileRow 53))
    (tileInput angular oddGroup (oddTileRow 53) (oddTileL 53) (oddTileIdx 53)))

/-- Tile `53` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile53_cert : oddTile53 =
    tileCert gNode (oddTileS 53) (oddTileD 53) (oddTileW 53) oddNodeRowE
    (oddGroup (oddTileRow 53))
    (tileInput angular oddGroup (oddTileRow 53) (oddTileL 53) (oddTileIdx 53)) ∧
    tileCheck angular (oddTileL 53) (oddTileW 53)
      (oddGroup (oddTileRow 53)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 53)))
      oddTile53 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `54` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile54 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 54) (oddTileD 54) (oddTileW 54) oddNodeRowE
    (oddGroup (oddTileRow 54))
    (tileInput angular oddGroup (oddTileRow 54) (oddTileL 54) (oddTileIdx 54)))

/-- Tile `54` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile54_cert : oddTile54 =
    tileCert gNode (oddTileS 54) (oddTileD 54) (oddTileW 54) oddNodeRowE
    (oddGroup (oddTileRow 54))
    (tileInput angular oddGroup (oddTileRow 54) (oddTileL 54) (oddTileIdx 54)) ∧
    tileCheck angular (oddTileL 54) (oddTileW 54)
      (oddGroup (oddTileRow 54)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 54)))
      oddTile54 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `55` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile55 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 55) (oddTileD 55) (oddTileW 55) oddNodeRowE
    (oddGroup (oddTileRow 55))
    (tileInput angular oddGroup (oddTileRow 55) (oddTileL 55) (oddTileIdx 55)))

/-- Tile `55` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile55_cert : oddTile55 =
    tileCert gNode (oddTileS 55) (oddTileD 55) (oddTileW 55) oddNodeRowE
    (oddGroup (oddTileRow 55))
    (tileInput angular oddGroup (oddTileRow 55) (oddTileL 55) (oddTileIdx 55)) ∧
    tileCheck angular (oddTileL 55) (oddTileW 55)
      (oddGroup (oddTileRow 55)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 55)))
      oddTile55 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
