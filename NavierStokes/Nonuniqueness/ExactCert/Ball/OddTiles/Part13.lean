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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part10
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 151 to 162 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile151_cert` to `oddTile162_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `151` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile151 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 151) (oddTileD 151) (oddTileW 151) oddNodeRowE
    (oddGroup (oddTileRow 151))
    (tileInput angular oddGroup (oddTileRow 151) (oddTileL 151) (oddTileIdx 151)))

/-- Tile `151` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile151_cert : oddTile151 =
    tileCert gNode (oddTileS 151) (oddTileD 151) (oddTileW 151) oddNodeRowE
    (oddGroup (oddTileRow 151))
    (tileInput angular oddGroup (oddTileRow 151) (oddTileL 151) (oddTileIdx 151)) ∧
    tileCheck angular (oddTileL 151) (oddTileW 151)
      (oddGroup (oddTileRow 151)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 151)))
      oddTile151 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `152` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile152 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 152) (oddTileD 152) (oddTileW 152) oddNodeRowE
    (oddGroup (oddTileRow 152))
    (tileInput angular oddGroup (oddTileRow 152) (oddTileL 152) (oddTileIdx 152)))

/-- Tile `152` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile152_cert : oddTile152 =
    tileCert gNode (oddTileS 152) (oddTileD 152) (oddTileW 152) oddNodeRowE
    (oddGroup (oddTileRow 152))
    (tileInput angular oddGroup (oddTileRow 152) (oddTileL 152) (oddTileIdx 152)) ∧
    tileCheck angular (oddTileL 152) (oddTileW 152)
      (oddGroup (oddTileRow 152)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 152)))
      oddTile152 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `153` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile153 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 153) (oddTileD 153) (oddTileW 153) oddNodeRowE
    (oddGroup (oddTileRow 153))
    (tileInput angular oddGroup (oddTileRow 153) (oddTileL 153) (oddTileIdx 153)))

/-- Tile `153` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile153_cert : oddTile153 =
    tileCert gNode (oddTileS 153) (oddTileD 153) (oddTileW 153) oddNodeRowE
    (oddGroup (oddTileRow 153))
    (tileInput angular oddGroup (oddTileRow 153) (oddTileL 153) (oddTileIdx 153)) ∧
    tileCheck angular (oddTileL 153) (oddTileW 153)
      (oddGroup (oddTileRow 153)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 153)))
      oddTile153 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `154` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile154 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 154) (oddTileD 154) (oddTileW 154) oddNodeRowE
    (oddGroup (oddTileRow 154))
    (tileInput angular oddGroup (oddTileRow 154) (oddTileL 154) (oddTileIdx 154)))

/-- Tile `154` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile154_cert : oddTile154 =
    tileCert gNode (oddTileS 154) (oddTileD 154) (oddTileW 154) oddNodeRowE
    (oddGroup (oddTileRow 154))
    (tileInput angular oddGroup (oddTileRow 154) (oddTileL 154) (oddTileIdx 154)) ∧
    tileCheck angular (oddTileL 154) (oddTileW 154)
      (oddGroup (oddTileRow 154)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 154)))
      oddTile154 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `155` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile155 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 155) (oddTileD 155) (oddTileW 155) oddNodeRowE
    (oddGroup (oddTileRow 155))
    (tileInput angular oddGroup (oddTileRow 155) (oddTileL 155) (oddTileIdx 155)))

/-- Tile `155` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile155_cert : oddTile155 =
    tileCert gNode (oddTileS 155) (oddTileD 155) (oddTileW 155) oddNodeRowE
    (oddGroup (oddTileRow 155))
    (tileInput angular oddGroup (oddTileRow 155) (oddTileL 155) (oddTileIdx 155)) ∧
    tileCheck angular (oddTileL 155) (oddTileW 155)
      (oddGroup (oddTileRow 155)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 155)))
      oddTile155 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `156` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile156 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 156) (oddTileD 156) (oddTileW 156) oddNodeRowE
    (oddGroup (oddTileRow 156))
    (tileInput angular oddGroup (oddTileRow 156) (oddTileL 156) (oddTileIdx 156)))

/-- Tile `156` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile156_cert : oddTile156 =
    tileCert gNode (oddTileS 156) (oddTileD 156) (oddTileW 156) oddNodeRowE
    (oddGroup (oddTileRow 156))
    (tileInput angular oddGroup (oddTileRow 156) (oddTileL 156) (oddTileIdx 156)) ∧
    tileCheck angular (oddTileL 156) (oddTileW 156)
      (oddGroup (oddTileRow 156)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 156)))
      oddTile156 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `157` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile157 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 157) (oddTileD 157) (oddTileW 157) oddNodeRowE
    (oddGroup (oddTileRow 157))
    (tileInput angular oddGroup (oddTileRow 157) (oddTileL 157) (oddTileIdx 157)))

/-- Tile `157` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile157_cert : oddTile157 =
    tileCert gNode (oddTileS 157) (oddTileD 157) (oddTileW 157) oddNodeRowE
    (oddGroup (oddTileRow 157))
    (tileInput angular oddGroup (oddTileRow 157) (oddTileL 157) (oddTileIdx 157)) ∧
    tileCheck angular (oddTileL 157) (oddTileW 157)
      (oddGroup (oddTileRow 157)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 157)))
      oddTile157 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `158` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile158 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 158) (oddTileD 158) (oddTileW 158) oddNodeRowE
    (oddGroup (oddTileRow 158))
    (tileInput angular oddGroup (oddTileRow 158) (oddTileL 158) (oddTileIdx 158)))

/-- Tile `158` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile158_cert : oddTile158 =
    tileCert gNode (oddTileS 158) (oddTileD 158) (oddTileW 158) oddNodeRowE
    (oddGroup (oddTileRow 158))
    (tileInput angular oddGroup (oddTileRow 158) (oddTileL 158) (oddTileIdx 158)) ∧
    tileCheck angular (oddTileL 158) (oddTileW 158)
      (oddGroup (oddTileRow 158)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 158)))
      oddTile158 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `159` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile159 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 159) (oddTileD 159) (oddTileW 159) oddNodeRowE
    (oddGroup (oddTileRow 159))
    (tileInput angular oddGroup (oddTileRow 159) (oddTileL 159) (oddTileIdx 159)))

/-- Tile `159` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile159_cert : oddTile159 =
    tileCert gNode (oddTileS 159) (oddTileD 159) (oddTileW 159) oddNodeRowE
    (oddGroup (oddTileRow 159))
    (tileInput angular oddGroup (oddTileRow 159) (oddTileL 159) (oddTileIdx 159)) ∧
    tileCheck angular (oddTileL 159) (oddTileW 159)
      (oddGroup (oddTileRow 159)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 159)))
      oddTile159 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `160` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile160 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 160) (oddTileD 160) (oddTileW 160) oddNodeRowE
    (oddGroup (oddTileRow 160))
    (tileInput angular oddGroup (oddTileRow 160) (oddTileL 160) (oddTileIdx 160)))

/-- Tile `160` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile160_cert : oddTile160 =
    tileCert gNode (oddTileS 160) (oddTileD 160) (oddTileW 160) oddNodeRowE
    (oddGroup (oddTileRow 160))
    (tileInput angular oddGroup (oddTileRow 160) (oddTileL 160) (oddTileIdx 160)) ∧
    tileCheck angular (oddTileL 160) (oddTileW 160)
      (oddGroup (oddTileRow 160)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 160)))
      oddTile160 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `161` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile161 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 161) (oddTileD 161) (oddTileW 161) oddNodeRowE
    (oddGroup (oddTileRow 161))
    (tileInput angular oddGroup (oddTileRow 161) (oddTileL 161) (oddTileIdx 161)))

/-- Tile `161` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile161_cert : oddTile161 =
    tileCert gNode (oddTileS 161) (oddTileD 161) (oddTileW 161) oddNodeRowE
    (oddGroup (oddTileRow 161))
    (tileInput angular oddGroup (oddTileRow 161) (oddTileL 161) (oddTileIdx 161)) ∧
    tileCheck angular (oddTileL 161) (oddTileW 161)
      (oddGroup (oddTileRow 161)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 161)))
      oddTile161 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `162` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile162 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 162) (oddTileD 162) (oddTileW 162) oddNodeRowE
    (oddGroup (oddTileRow 162))
    (tileInput angular oddGroup (oddTileRow 162) (oddTileL 162) (oddTileIdx 162)))

/-- Tile `162` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile162_cert : oddTile162 =
    tileCert gNode (oddTileS 162) (oddTileD 162) (oddTileW 162) oddNodeRowE
    (oddGroup (oddTileRow 162))
    (tileInput angular oddGroup (oddTileRow 162) (oddTileL 162) (oddTileIdx 162)) ∧
    tileCheck angular (oddTileL 162) (oddTileW 162)
      (oddGroup (oddTileRow 162)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 162)))
      oddTile162 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
