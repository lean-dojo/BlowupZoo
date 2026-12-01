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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part10
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 153 to 166 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile153_cert` to `evenTile166_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `153` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile153 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 153) (evenTileD 153) (evenTileW 153) evenNodeRowE
    (evenGroup (evenTileRow 153))
    (tileInput angular evenGroup (evenTileRow 153) (evenTileL 153) (evenTileIdx 153)))

/-- Tile `153` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile153_cert : evenTile153 =
    tileCert gNode (evenTileS 153) (evenTileD 153) (evenTileW 153) evenNodeRowE
    (evenGroup (evenTileRow 153))
    (tileInput angular evenGroup (evenTileRow 153) (evenTileL 153) (evenTileIdx 153)) ∧
    tileCheck angular (evenTileL 153) (evenTileW 153)
      (evenGroup (evenTileRow 153)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 153)))
      evenTile153 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `154` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile154 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 154) (evenTileD 154) (evenTileW 154) evenNodeRowE
    (evenGroup (evenTileRow 154))
    (tileInput angular evenGroup (evenTileRow 154) (evenTileL 154) (evenTileIdx 154)))

/-- Tile `154` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile154_cert : evenTile154 =
    tileCert gNode (evenTileS 154) (evenTileD 154) (evenTileW 154) evenNodeRowE
    (evenGroup (evenTileRow 154))
    (tileInput angular evenGroup (evenTileRow 154) (evenTileL 154) (evenTileIdx 154)) ∧
    tileCheck angular (evenTileL 154) (evenTileW 154)
      (evenGroup (evenTileRow 154)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 154)))
      evenTile154 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `155` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile155 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 155) (evenTileD 155) (evenTileW 155) evenNodeRowE
    (evenGroup (evenTileRow 155))
    (tileInput angular evenGroup (evenTileRow 155) (evenTileL 155) (evenTileIdx 155)))

/-- Tile `155` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile155_cert : evenTile155 =
    tileCert gNode (evenTileS 155) (evenTileD 155) (evenTileW 155) evenNodeRowE
    (evenGroup (evenTileRow 155))
    (tileInput angular evenGroup (evenTileRow 155) (evenTileL 155) (evenTileIdx 155)) ∧
    tileCheck angular (evenTileL 155) (evenTileW 155)
      (evenGroup (evenTileRow 155)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 155)))
      evenTile155 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `156` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile156 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 156) (evenTileD 156) (evenTileW 156) evenNodeRowE
    (evenGroup (evenTileRow 156))
    (tileInput angular evenGroup (evenTileRow 156) (evenTileL 156) (evenTileIdx 156)))

/-- Tile `156` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile156_cert : evenTile156 =
    tileCert gNode (evenTileS 156) (evenTileD 156) (evenTileW 156) evenNodeRowE
    (evenGroup (evenTileRow 156))
    (tileInput angular evenGroup (evenTileRow 156) (evenTileL 156) (evenTileIdx 156)) ∧
    tileCheck angular (evenTileL 156) (evenTileW 156)
      (evenGroup (evenTileRow 156)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 156)))
      evenTile156 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `157` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile157 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 157) (evenTileD 157) (evenTileW 157) evenNodeRowE
    (evenGroup (evenTileRow 157))
    (tileInput angular evenGroup (evenTileRow 157) (evenTileL 157) (evenTileIdx 157)))

/-- Tile `157` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile157_cert : evenTile157 =
    tileCert gNode (evenTileS 157) (evenTileD 157) (evenTileW 157) evenNodeRowE
    (evenGroup (evenTileRow 157))
    (tileInput angular evenGroup (evenTileRow 157) (evenTileL 157) (evenTileIdx 157)) ∧
    tileCheck angular (evenTileL 157) (evenTileW 157)
      (evenGroup (evenTileRow 157)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 157)))
      evenTile157 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `158` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile158 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 158) (evenTileD 158) (evenTileW 158) evenNodeRowE
    (evenGroup (evenTileRow 158))
    (tileInput angular evenGroup (evenTileRow 158) (evenTileL 158) (evenTileIdx 158)))

/-- Tile `158` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile158_cert : evenTile158 =
    tileCert gNode (evenTileS 158) (evenTileD 158) (evenTileW 158) evenNodeRowE
    (evenGroup (evenTileRow 158))
    (tileInput angular evenGroup (evenTileRow 158) (evenTileL 158) (evenTileIdx 158)) ∧
    tileCheck angular (evenTileL 158) (evenTileW 158)
      (evenGroup (evenTileRow 158)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 158)))
      evenTile158 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `159` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile159 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 159) (evenTileD 159) (evenTileW 159) evenNodeRowE
    (evenGroup (evenTileRow 159))
    (tileInput angular evenGroup (evenTileRow 159) (evenTileL 159) (evenTileIdx 159)))

/-- Tile `159` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile159_cert : evenTile159 =
    tileCert gNode (evenTileS 159) (evenTileD 159) (evenTileW 159) evenNodeRowE
    (evenGroup (evenTileRow 159))
    (tileInput angular evenGroup (evenTileRow 159) (evenTileL 159) (evenTileIdx 159)) ∧
    tileCheck angular (evenTileL 159) (evenTileW 159)
      (evenGroup (evenTileRow 159)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 159)))
      evenTile159 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `160` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile160 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 160) (evenTileD 160) (evenTileW 160) evenNodeRowE
    (evenGroup (evenTileRow 160))
    (tileInput angular evenGroup (evenTileRow 160) (evenTileL 160) (evenTileIdx 160)))

/-- Tile `160` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile160_cert : evenTile160 =
    tileCert gNode (evenTileS 160) (evenTileD 160) (evenTileW 160) evenNodeRowE
    (evenGroup (evenTileRow 160))
    (tileInput angular evenGroup (evenTileRow 160) (evenTileL 160) (evenTileIdx 160)) ∧
    tileCheck angular (evenTileL 160) (evenTileW 160)
      (evenGroup (evenTileRow 160)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 160)))
      evenTile160 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `161` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile161 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 161) (evenTileD 161) (evenTileW 161) evenNodeRowE
    (evenGroup (evenTileRow 161))
    (tileInput angular evenGroup (evenTileRow 161) (evenTileL 161) (evenTileIdx 161)))

/-- Tile `161` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile161_cert : evenTile161 =
    tileCert gNode (evenTileS 161) (evenTileD 161) (evenTileW 161) evenNodeRowE
    (evenGroup (evenTileRow 161))
    (tileInput angular evenGroup (evenTileRow 161) (evenTileL 161) (evenTileIdx 161)) ∧
    tileCheck angular (evenTileL 161) (evenTileW 161)
      (evenGroup (evenTileRow 161)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 161)))
      evenTile161 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `162` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile162 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 162) (evenTileD 162) (evenTileW 162) evenNodeRowE
    (evenGroup (evenTileRow 162))
    (tileInput angular evenGroup (evenTileRow 162) (evenTileL 162) (evenTileIdx 162)))

/-- Tile `162` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile162_cert : evenTile162 =
    tileCert gNode (evenTileS 162) (evenTileD 162) (evenTileW 162) evenNodeRowE
    (evenGroup (evenTileRow 162))
    (tileInput angular evenGroup (evenTileRow 162) (evenTileL 162) (evenTileIdx 162)) ∧
    tileCheck angular (evenTileL 162) (evenTileW 162)
      (evenGroup (evenTileRow 162)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 162)))
      evenTile162 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `163` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile163 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 163) (evenTileD 163) (evenTileW 163) evenNodeRowE
    (evenGroup (evenTileRow 163))
    (tileInput angular evenGroup (evenTileRow 163) (evenTileL 163) (evenTileIdx 163)))

/-- Tile `163` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile163_cert : evenTile163 =
    tileCert gNode (evenTileS 163) (evenTileD 163) (evenTileW 163) evenNodeRowE
    (evenGroup (evenTileRow 163))
    (tileInput angular evenGroup (evenTileRow 163) (evenTileL 163) (evenTileIdx 163)) ∧
    tileCheck angular (evenTileL 163) (evenTileW 163)
      (evenGroup (evenTileRow 163)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 163)))
      evenTile163 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `164` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile164 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 164) (evenTileD 164) (evenTileW 164) evenNodeRowE
    (evenGroup (evenTileRow 164))
    (tileInput angular evenGroup (evenTileRow 164) (evenTileL 164) (evenTileIdx 164)))

/-- Tile `164` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile164_cert : evenTile164 =
    tileCert gNode (evenTileS 164) (evenTileD 164) (evenTileW 164) evenNodeRowE
    (evenGroup (evenTileRow 164))
    (tileInput angular evenGroup (evenTileRow 164) (evenTileL 164) (evenTileIdx 164)) ∧
    tileCheck angular (evenTileL 164) (evenTileW 164)
      (evenGroup (evenTileRow 164)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 164)))
      evenTile164 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `165` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile165 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 165) (evenTileD 165) (evenTileW 165) evenNodeRowE
    (evenGroup (evenTileRow 165))
    (tileInput angular evenGroup (evenTileRow 165) (evenTileL 165) (evenTileIdx 165)))

/-- Tile `165` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile165_cert : evenTile165 =
    tileCert gNode (evenTileS 165) (evenTileD 165) (evenTileW 165) evenNodeRowE
    (evenGroup (evenTileRow 165))
    (tileInput angular evenGroup (evenTileRow 165) (evenTileL 165) (evenTileIdx 165)) ∧
    tileCheck angular (evenTileL 165) (evenTileW 165)
      (evenGroup (evenTileRow 165)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 165)))
      evenTile165 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `166` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile166 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 166) (evenTileD 166) (evenTileW 166) evenNodeRowE
    (evenGroup (evenTileRow 166))
    (tileInput angular evenGroup (evenTileRow 166) (evenTileL 166) (evenTileIdx 166)))

/-- Tile `166` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile166_cert : evenTile166 =
    tileCert gNode (evenTileS 166) (evenTileD 166) (evenTileW 166) evenNodeRowE
    (evenGroup (evenTileRow 166))
    (tileInput angular evenGroup (evenTileRow 166) (evenTileL 166) (evenTileIdx 166)) ∧
    tileCheck angular (evenTileL 166) (evenTileW 166)
      (evenGroup (evenTileRow 166)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 166)))
      evenTile166 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
