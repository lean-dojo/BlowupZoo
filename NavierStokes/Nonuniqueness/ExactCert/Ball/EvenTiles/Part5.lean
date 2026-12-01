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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part2
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 57 to 67 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile57_cert` to `evenTile67_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `57` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile57 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 57) (evenTileD 57) (evenTileW 57) evenNodeRowE
    (evenGroup (evenTileRow 57))
    (tileInput angular evenGroup (evenTileRow 57) (evenTileL 57) (evenTileIdx 57)))

/-- Tile `57` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile57_cert : evenTile57 =
    tileCert gNode (evenTileS 57) (evenTileD 57) (evenTileW 57) evenNodeRowE
    (evenGroup (evenTileRow 57))
    (tileInput angular evenGroup (evenTileRow 57) (evenTileL 57) (evenTileIdx 57)) ∧
    tileCheck angular (evenTileL 57) (evenTileW 57)
      (evenGroup (evenTileRow 57)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 57)))
      evenTile57 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `58` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile58 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 58) (evenTileD 58) (evenTileW 58) evenNodeRowE
    (evenGroup (evenTileRow 58))
    (tileInput angular evenGroup (evenTileRow 58) (evenTileL 58) (evenTileIdx 58)))

/-- Tile `58` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile58_cert : evenTile58 =
    tileCert gNode (evenTileS 58) (evenTileD 58) (evenTileW 58) evenNodeRowE
    (evenGroup (evenTileRow 58))
    (tileInput angular evenGroup (evenTileRow 58) (evenTileL 58) (evenTileIdx 58)) ∧
    tileCheck angular (evenTileL 58) (evenTileW 58)
      (evenGroup (evenTileRow 58)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 58)))
      evenTile58 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `59` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile59 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 59) (evenTileD 59) (evenTileW 59) evenNodeRowE
    (evenGroup (evenTileRow 59))
    (tileInput angular evenGroup (evenTileRow 59) (evenTileL 59) (evenTileIdx 59)))

/-- Tile `59` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile59_cert : evenTile59 =
    tileCert gNode (evenTileS 59) (evenTileD 59) (evenTileW 59) evenNodeRowE
    (evenGroup (evenTileRow 59))
    (tileInput angular evenGroup (evenTileRow 59) (evenTileL 59) (evenTileIdx 59)) ∧
    tileCheck angular (evenTileL 59) (evenTileW 59)
      (evenGroup (evenTileRow 59)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 59)))
      evenTile59 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `60` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile60 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 60) (evenTileD 60) (evenTileW 60) evenNodeRowE
    (evenGroup (evenTileRow 60))
    (tileInput angular evenGroup (evenTileRow 60) (evenTileL 60) (evenTileIdx 60)))

/-- Tile `60` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile60_cert : evenTile60 =
    tileCert gNode (evenTileS 60) (evenTileD 60) (evenTileW 60) evenNodeRowE
    (evenGroup (evenTileRow 60))
    (tileInput angular evenGroup (evenTileRow 60) (evenTileL 60) (evenTileIdx 60)) ∧
    tileCheck angular (evenTileL 60) (evenTileW 60)
      (evenGroup (evenTileRow 60)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 60)))
      evenTile60 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `61` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile61 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 61) (evenTileD 61) (evenTileW 61) evenNodeRowE
    (evenGroup (evenTileRow 61))
    (tileInput angular evenGroup (evenTileRow 61) (evenTileL 61) (evenTileIdx 61)))

/-- Tile `61` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile61_cert : evenTile61 =
    tileCert gNode (evenTileS 61) (evenTileD 61) (evenTileW 61) evenNodeRowE
    (evenGroup (evenTileRow 61))
    (tileInput angular evenGroup (evenTileRow 61) (evenTileL 61) (evenTileIdx 61)) ∧
    tileCheck angular (evenTileL 61) (evenTileW 61)
      (evenGroup (evenTileRow 61)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 61)))
      evenTile61 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `62` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile62 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 62) (evenTileD 62) (evenTileW 62) evenNodeRowE
    (evenGroup (evenTileRow 62))
    (tileInput angular evenGroup (evenTileRow 62) (evenTileL 62) (evenTileIdx 62)))

/-- Tile `62` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile62_cert : evenTile62 =
    tileCert gNode (evenTileS 62) (evenTileD 62) (evenTileW 62) evenNodeRowE
    (evenGroup (evenTileRow 62))
    (tileInput angular evenGroup (evenTileRow 62) (evenTileL 62) (evenTileIdx 62)) ∧
    tileCheck angular (evenTileL 62) (evenTileW 62)
      (evenGroup (evenTileRow 62)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 62)))
      evenTile62 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `63` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile63 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 63) (evenTileD 63) (evenTileW 63) evenNodeRowE
    (evenGroup (evenTileRow 63))
    (tileInput angular evenGroup (evenTileRow 63) (evenTileL 63) (evenTileIdx 63)))

/-- Tile `63` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile63_cert : evenTile63 =
    tileCert gNode (evenTileS 63) (evenTileD 63) (evenTileW 63) evenNodeRowE
    (evenGroup (evenTileRow 63))
    (tileInput angular evenGroup (evenTileRow 63) (evenTileL 63) (evenTileIdx 63)) ∧
    tileCheck angular (evenTileL 63) (evenTileW 63)
      (evenGroup (evenTileRow 63)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 63)))
      evenTile63 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `64` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile64 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 64) (evenTileD 64) (evenTileW 64) evenNodeRowE
    (evenGroup (evenTileRow 64))
    (tileInput angular evenGroup (evenTileRow 64) (evenTileL 64) (evenTileIdx 64)))

/-- Tile `64` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile64_cert : evenTile64 =
    tileCert gNode (evenTileS 64) (evenTileD 64) (evenTileW 64) evenNodeRowE
    (evenGroup (evenTileRow 64))
    (tileInput angular evenGroup (evenTileRow 64) (evenTileL 64) (evenTileIdx 64)) ∧
    tileCheck angular (evenTileL 64) (evenTileW 64)
      (evenGroup (evenTileRow 64)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 64)))
      evenTile64 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `65` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile65 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 65) (evenTileD 65) (evenTileW 65) evenNodeRowE
    (evenGroup (evenTileRow 65))
    (tileInput angular evenGroup (evenTileRow 65) (evenTileL 65) (evenTileIdx 65)))

/-- Tile `65` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile65_cert : evenTile65 =
    tileCert gNode (evenTileS 65) (evenTileD 65) (evenTileW 65) evenNodeRowE
    (evenGroup (evenTileRow 65))
    (tileInput angular evenGroup (evenTileRow 65) (evenTileL 65) (evenTileIdx 65)) ∧
    tileCheck angular (evenTileL 65) (evenTileW 65)
      (evenGroup (evenTileRow 65)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 65)))
      evenTile65 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `66` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile66 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 66) (evenTileD 66) (evenTileW 66) evenNodeRowE
    (evenGroup (evenTileRow 66))
    (tileInput angular evenGroup (evenTileRow 66) (evenTileL 66) (evenTileIdx 66)))

/-- Tile `66` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile66_cert : evenTile66 =
    tileCert gNode (evenTileS 66) (evenTileD 66) (evenTileW 66) evenNodeRowE
    (evenGroup (evenTileRow 66))
    (tileInput angular evenGroup (evenTileRow 66) (evenTileL 66) (evenTileIdx 66)) ∧
    tileCheck angular (evenTileL 66) (evenTileW 66)
      (evenGroup (evenTileRow 66)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 66)))
      evenTile66 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `67` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile67 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 67) (evenTileD 67) (evenTileW 67) evenNodeRowE
    (evenGroup (evenTileRow 67))
    (tileInput angular evenGroup (evenTileRow 67) (evenTileL 67) (evenTileIdx 67)))

/-- Tile `67` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile67_cert : evenTile67 =
    tileCert gNode (evenTileS 67) (evenTileD 67) (evenTileW 67) evenNodeRowE
    (evenGroup (evenTileRow 67))
    (tileInput angular evenGroup (evenTileRow 67) (evenTileL 67) (evenTileIdx 67)) ∧
    tileCheck angular (evenTileL 67) (evenTileW 67)
      (evenGroup (evenTileRow 67)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 67)))
      evenTile67 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
