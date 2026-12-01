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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part11
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 167 to 180 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile167_cert` to `evenTile180_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `167` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile167 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 167) (evenTileD 167) (evenTileW 167) evenNodeRowE
    (evenGroup (evenTileRow 167))
    (tileInput angular evenGroup (evenTileRow 167) (evenTileL 167) (evenTileIdx 167)))

/-- Tile `167` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile167_cert : evenTile167 =
    tileCert gNode (evenTileS 167) (evenTileD 167) (evenTileW 167) evenNodeRowE
    (evenGroup (evenTileRow 167))
    (tileInput angular evenGroup (evenTileRow 167) (evenTileL 167) (evenTileIdx 167)) ∧
    tileCheck angular (evenTileL 167) (evenTileW 167)
      (evenGroup (evenTileRow 167)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 167)))
      evenTile167 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `168` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile168 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 168) (evenTileD 168) (evenTileW 168) evenNodeRowE
    (evenGroup (evenTileRow 168))
    (tileInput angular evenGroup (evenTileRow 168) (evenTileL 168) (evenTileIdx 168)))

/-- Tile `168` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile168_cert : evenTile168 =
    tileCert gNode (evenTileS 168) (evenTileD 168) (evenTileW 168) evenNodeRowE
    (evenGroup (evenTileRow 168))
    (tileInput angular evenGroup (evenTileRow 168) (evenTileL 168) (evenTileIdx 168)) ∧
    tileCheck angular (evenTileL 168) (evenTileW 168)
      (evenGroup (evenTileRow 168)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 168)))
      evenTile168 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `169` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile169 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 169) (evenTileD 169) (evenTileW 169) evenNodeRowE
    (evenGroup (evenTileRow 169))
    (tileInput angular evenGroup (evenTileRow 169) (evenTileL 169) (evenTileIdx 169)))

/-- Tile `169` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile169_cert : evenTile169 =
    tileCert gNode (evenTileS 169) (evenTileD 169) (evenTileW 169) evenNodeRowE
    (evenGroup (evenTileRow 169))
    (tileInput angular evenGroup (evenTileRow 169) (evenTileL 169) (evenTileIdx 169)) ∧
    tileCheck angular (evenTileL 169) (evenTileW 169)
      (evenGroup (evenTileRow 169)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 169)))
      evenTile169 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `170` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile170 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 170) (evenTileD 170) (evenTileW 170) evenNodeRowE
    (evenGroup (evenTileRow 170))
    (tileInput angular evenGroup (evenTileRow 170) (evenTileL 170) (evenTileIdx 170)))

/-- Tile `170` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile170_cert : evenTile170 =
    tileCert gNode (evenTileS 170) (evenTileD 170) (evenTileW 170) evenNodeRowE
    (evenGroup (evenTileRow 170))
    (tileInput angular evenGroup (evenTileRow 170) (evenTileL 170) (evenTileIdx 170)) ∧
    tileCheck angular (evenTileL 170) (evenTileW 170)
      (evenGroup (evenTileRow 170)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 170)))
      evenTile170 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `171` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile171 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 171) (evenTileD 171) (evenTileW 171) evenNodeRowE
    (evenGroup (evenTileRow 171))
    (tileInput angular evenGroup (evenTileRow 171) (evenTileL 171) (evenTileIdx 171)))

/-- Tile `171` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile171_cert : evenTile171 =
    tileCert gNode (evenTileS 171) (evenTileD 171) (evenTileW 171) evenNodeRowE
    (evenGroup (evenTileRow 171))
    (tileInput angular evenGroup (evenTileRow 171) (evenTileL 171) (evenTileIdx 171)) ∧
    tileCheck angular (evenTileL 171) (evenTileW 171)
      (evenGroup (evenTileRow 171)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 171)))
      evenTile171 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `172` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile172 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 172) (evenTileD 172) (evenTileW 172) evenNodeRowE
    (evenGroup (evenTileRow 172))
    (tileInput angular evenGroup (evenTileRow 172) (evenTileL 172) (evenTileIdx 172)))

/-- Tile `172` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile172_cert : evenTile172 =
    tileCert gNode (evenTileS 172) (evenTileD 172) (evenTileW 172) evenNodeRowE
    (evenGroup (evenTileRow 172))
    (tileInput angular evenGroup (evenTileRow 172) (evenTileL 172) (evenTileIdx 172)) ∧
    tileCheck angular (evenTileL 172) (evenTileW 172)
      (evenGroup (evenTileRow 172)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 172)))
      evenTile172 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `173` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile173 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 173) (evenTileD 173) (evenTileW 173) evenNodeRowE
    (evenGroup (evenTileRow 173))
    (tileInput angular evenGroup (evenTileRow 173) (evenTileL 173) (evenTileIdx 173)))

/-- Tile `173` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile173_cert : evenTile173 =
    tileCert gNode (evenTileS 173) (evenTileD 173) (evenTileW 173) evenNodeRowE
    (evenGroup (evenTileRow 173))
    (tileInput angular evenGroup (evenTileRow 173) (evenTileL 173) (evenTileIdx 173)) ∧
    tileCheck angular (evenTileL 173) (evenTileW 173)
      (evenGroup (evenTileRow 173)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 173)))
      evenTile173 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `174` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile174 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 174) (evenTileD 174) (evenTileW 174) evenNodeRowE
    (evenGroup (evenTileRow 174))
    (tileInput angular evenGroup (evenTileRow 174) (evenTileL 174) (evenTileIdx 174)))

/-- Tile `174` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile174_cert : evenTile174 =
    tileCert gNode (evenTileS 174) (evenTileD 174) (evenTileW 174) evenNodeRowE
    (evenGroup (evenTileRow 174))
    (tileInput angular evenGroup (evenTileRow 174) (evenTileL 174) (evenTileIdx 174)) ∧
    tileCheck angular (evenTileL 174) (evenTileW 174)
      (evenGroup (evenTileRow 174)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 174)))
      evenTile174 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `175` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile175 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 175) (evenTileD 175) (evenTileW 175) evenNodeRowE
    (evenGroup (evenTileRow 175))
    (tileInput angular evenGroup (evenTileRow 175) (evenTileL 175) (evenTileIdx 175)))

/-- Tile `175` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile175_cert : evenTile175 =
    tileCert gNode (evenTileS 175) (evenTileD 175) (evenTileW 175) evenNodeRowE
    (evenGroup (evenTileRow 175))
    (tileInput angular evenGroup (evenTileRow 175) (evenTileL 175) (evenTileIdx 175)) ∧
    tileCheck angular (evenTileL 175) (evenTileW 175)
      (evenGroup (evenTileRow 175)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 175)))
      evenTile175 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `176` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile176 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 176) (evenTileD 176) (evenTileW 176) evenNodeRowE
    (evenGroup (evenTileRow 176))
    (tileInput angular evenGroup (evenTileRow 176) (evenTileL 176) (evenTileIdx 176)))

/-- Tile `176` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile176_cert : evenTile176 =
    tileCert gNode (evenTileS 176) (evenTileD 176) (evenTileW 176) evenNodeRowE
    (evenGroup (evenTileRow 176))
    (tileInput angular evenGroup (evenTileRow 176) (evenTileL 176) (evenTileIdx 176)) ∧
    tileCheck angular (evenTileL 176) (evenTileW 176)
      (evenGroup (evenTileRow 176)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 176)))
      evenTile176 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `177` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile177 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 177) (evenTileD 177) (evenTileW 177) evenNodeRowE
    (evenGroup (evenTileRow 177))
    (tileInput angular evenGroup (evenTileRow 177) (evenTileL 177) (evenTileIdx 177)))

/-- Tile `177` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile177_cert : evenTile177 =
    tileCert gNode (evenTileS 177) (evenTileD 177) (evenTileW 177) evenNodeRowE
    (evenGroup (evenTileRow 177))
    (tileInput angular evenGroup (evenTileRow 177) (evenTileL 177) (evenTileIdx 177)) ∧
    tileCheck angular (evenTileL 177) (evenTileW 177)
      (evenGroup (evenTileRow 177)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 177)))
      evenTile177 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `178` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile178 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 178) (evenTileD 178) (evenTileW 178) evenNodeRowE
    (evenGroup (evenTileRow 178))
    (tileInput angular evenGroup (evenTileRow 178) (evenTileL 178) (evenTileIdx 178)))

/-- Tile `178` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile178_cert : evenTile178 =
    tileCert gNode (evenTileS 178) (evenTileD 178) (evenTileW 178) evenNodeRowE
    (evenGroup (evenTileRow 178))
    (tileInput angular evenGroup (evenTileRow 178) (evenTileL 178) (evenTileIdx 178)) ∧
    tileCheck angular (evenTileL 178) (evenTileW 178)
      (evenGroup (evenTileRow 178)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 178)))
      evenTile178 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `179` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile179 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 179) (evenTileD 179) (evenTileW 179) evenNodeRowE
    (evenGroup (evenTileRow 179))
    (tileInput angular evenGroup (evenTileRow 179) (evenTileL 179) (evenTileIdx 179)))

/-- Tile `179` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile179_cert : evenTile179 =
    tileCert gNode (evenTileS 179) (evenTileD 179) (evenTileW 179) evenNodeRowE
    (evenGroup (evenTileRow 179))
    (tileInput angular evenGroup (evenTileRow 179) (evenTileL 179) (evenTileIdx 179)) ∧
    tileCheck angular (evenTileL 179) (evenTileW 179)
      (evenGroup (evenTileRow 179)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 179)))
      evenTile179 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `180` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile180 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 180) (evenTileD 180) (evenTileW 180) evenNodeRowE
    (evenGroup (evenTileRow 180))
    (tileInput angular evenGroup (evenTileRow 180) (evenTileL 180) (evenTileIdx 180)))

/-- Tile `180` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile180_cert : evenTile180 =
    tileCert gNode (evenTileS 180) (evenTileD 180) (evenTileW 180) evenNodeRowE
    (evenGroup (evenTileRow 180))
    (tileInput angular evenGroup (evenTileRow 180) (evenTileL 180) (evenTileIdx 180)) ∧
    tileCheck angular (evenTileL 180) (evenTileW 180)
      (evenGroup (evenTileRow 180)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 180)))
      evenTile180 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
