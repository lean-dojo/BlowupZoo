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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part2
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 56 to 66 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile56_cert` to `oddTile66_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `56` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile56 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 56) (oddTileD 56) (oddTileW 56) oddNodeRowE
    (oddGroup (oddTileRow 56))
    (tileInput angular oddGroup (oddTileRow 56) (oddTileL 56) (oddTileIdx 56)))

/-- Tile `56` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile56_cert : oddTile56 =
    tileCert gNode (oddTileS 56) (oddTileD 56) (oddTileW 56) oddNodeRowE
    (oddGroup (oddTileRow 56))
    (tileInput angular oddGroup (oddTileRow 56) (oddTileL 56) (oddTileIdx 56)) ∧
    tileCheck angular (oddTileL 56) (oddTileW 56)
      (oddGroup (oddTileRow 56)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 56)))
      oddTile56 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `57` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile57 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 57) (oddTileD 57) (oddTileW 57) oddNodeRowE
    (oddGroup (oddTileRow 57))
    (tileInput angular oddGroup (oddTileRow 57) (oddTileL 57) (oddTileIdx 57)))

/-- Tile `57` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile57_cert : oddTile57 =
    tileCert gNode (oddTileS 57) (oddTileD 57) (oddTileW 57) oddNodeRowE
    (oddGroup (oddTileRow 57))
    (tileInput angular oddGroup (oddTileRow 57) (oddTileL 57) (oddTileIdx 57)) ∧
    tileCheck angular (oddTileL 57) (oddTileW 57)
      (oddGroup (oddTileRow 57)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 57)))
      oddTile57 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `58` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile58 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 58) (oddTileD 58) (oddTileW 58) oddNodeRowE
    (oddGroup (oddTileRow 58))
    (tileInput angular oddGroup (oddTileRow 58) (oddTileL 58) (oddTileIdx 58)))

/-- Tile `58` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile58_cert : oddTile58 =
    tileCert gNode (oddTileS 58) (oddTileD 58) (oddTileW 58) oddNodeRowE
    (oddGroup (oddTileRow 58))
    (tileInput angular oddGroup (oddTileRow 58) (oddTileL 58) (oddTileIdx 58)) ∧
    tileCheck angular (oddTileL 58) (oddTileW 58)
      (oddGroup (oddTileRow 58)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 58)))
      oddTile58 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `59` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile59 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 59) (oddTileD 59) (oddTileW 59) oddNodeRowE
    (oddGroup (oddTileRow 59))
    (tileInput angular oddGroup (oddTileRow 59) (oddTileL 59) (oddTileIdx 59)))

/-- Tile `59` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile59_cert : oddTile59 =
    tileCert gNode (oddTileS 59) (oddTileD 59) (oddTileW 59) oddNodeRowE
    (oddGroup (oddTileRow 59))
    (tileInput angular oddGroup (oddTileRow 59) (oddTileL 59) (oddTileIdx 59)) ∧
    tileCheck angular (oddTileL 59) (oddTileW 59)
      (oddGroup (oddTileRow 59)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 59)))
      oddTile59 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `60` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile60 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 60) (oddTileD 60) (oddTileW 60) oddNodeRowE
    (oddGroup (oddTileRow 60))
    (tileInput angular oddGroup (oddTileRow 60) (oddTileL 60) (oddTileIdx 60)))

/-- Tile `60` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile60_cert : oddTile60 =
    tileCert gNode (oddTileS 60) (oddTileD 60) (oddTileW 60) oddNodeRowE
    (oddGroup (oddTileRow 60))
    (tileInput angular oddGroup (oddTileRow 60) (oddTileL 60) (oddTileIdx 60)) ∧
    tileCheck angular (oddTileL 60) (oddTileW 60)
      (oddGroup (oddTileRow 60)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 60)))
      oddTile60 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `61` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile61 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 61) (oddTileD 61) (oddTileW 61) oddNodeRowE
    (oddGroup (oddTileRow 61))
    (tileInput angular oddGroup (oddTileRow 61) (oddTileL 61) (oddTileIdx 61)))

/-- Tile `61` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile61_cert : oddTile61 =
    tileCert gNode (oddTileS 61) (oddTileD 61) (oddTileW 61) oddNodeRowE
    (oddGroup (oddTileRow 61))
    (tileInput angular oddGroup (oddTileRow 61) (oddTileL 61) (oddTileIdx 61)) ∧
    tileCheck angular (oddTileL 61) (oddTileW 61)
      (oddGroup (oddTileRow 61)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 61)))
      oddTile61 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `62` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile62 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 62) (oddTileD 62) (oddTileW 62) oddNodeRowE
    (oddGroup (oddTileRow 62))
    (tileInput angular oddGroup (oddTileRow 62) (oddTileL 62) (oddTileIdx 62)))

/-- Tile `62` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile62_cert : oddTile62 =
    tileCert gNode (oddTileS 62) (oddTileD 62) (oddTileW 62) oddNodeRowE
    (oddGroup (oddTileRow 62))
    (tileInput angular oddGroup (oddTileRow 62) (oddTileL 62) (oddTileIdx 62)) ∧
    tileCheck angular (oddTileL 62) (oddTileW 62)
      (oddGroup (oddTileRow 62)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 62)))
      oddTile62 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `63` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile63 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 63) (oddTileD 63) (oddTileW 63) oddNodeRowE
    (oddGroup (oddTileRow 63))
    (tileInput angular oddGroup (oddTileRow 63) (oddTileL 63) (oddTileIdx 63)))

/-- Tile `63` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile63_cert : oddTile63 =
    tileCert gNode (oddTileS 63) (oddTileD 63) (oddTileW 63) oddNodeRowE
    (oddGroup (oddTileRow 63))
    (tileInput angular oddGroup (oddTileRow 63) (oddTileL 63) (oddTileIdx 63)) ∧
    tileCheck angular (oddTileL 63) (oddTileW 63)
      (oddGroup (oddTileRow 63)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 63)))
      oddTile63 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `64` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile64 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 64) (oddTileD 64) (oddTileW 64) oddNodeRowE
    (oddGroup (oddTileRow 64))
    (tileInput angular oddGroup (oddTileRow 64) (oddTileL 64) (oddTileIdx 64)))

/-- Tile `64` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile64_cert : oddTile64 =
    tileCert gNode (oddTileS 64) (oddTileD 64) (oddTileW 64) oddNodeRowE
    (oddGroup (oddTileRow 64))
    (tileInput angular oddGroup (oddTileRow 64) (oddTileL 64) (oddTileIdx 64)) ∧
    tileCheck angular (oddTileL 64) (oddTileW 64)
      (oddGroup (oddTileRow 64)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 64)))
      oddTile64 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `65` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile65 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 65) (oddTileD 65) (oddTileW 65) oddNodeRowE
    (oddGroup (oddTileRow 65))
    (tileInput angular oddGroup (oddTileRow 65) (oddTileL 65) (oddTileIdx 65)))

/-- Tile `65` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile65_cert : oddTile65 =
    tileCert gNode (oddTileS 65) (oddTileD 65) (oddTileW 65) oddNodeRowE
    (oddGroup (oddTileRow 65))
    (tileInput angular oddGroup (oddTileRow 65) (oddTileL 65) (oddTileIdx 65)) ∧
    tileCheck angular (oddTileL 65) (oddTileW 65)
      (oddGroup (oddTileRow 65)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 65)))
      oddTile65 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `66` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile66 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 66) (oddTileD 66) (oddTileW 66) oddNodeRowE
    (oddGroup (oddTileRow 66))
    (tileInput angular oddGroup (oddTileRow 66) (oddTileL 66) (oddTileIdx 66)))

/-- Tile `66` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile66_cert : oddTile66 =
    tileCert gNode (oddTileS 66) (oddTileD 66) (oddTileW 66) oddNodeRowE
    (oddGroup (oddTileRow 66))
    (tileInput angular oddGroup (oddTileRow 66) (oddTileL 66) (oddTileIdx 66)) ∧
    tileCheck angular (oddTileL 66) (oddTileW 66)
      (oddGroup (oddTileRow 66)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 66)))
      oddTile66 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
