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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part13
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 197 to 210 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile197_cert` to `evenTile210_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `197` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile197 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 197) (evenTileD 197) (evenTileW 197) evenNodeRowE
    (evenGroup (evenTileRow 197))
    (tileInput angular evenGroup (evenTileRow 197) (evenTileL 197) (evenTileIdx 197)))

/-- Tile `197` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile197_cert : evenTile197 =
    tileCert gNode (evenTileS 197) (evenTileD 197) (evenTileW 197) evenNodeRowE
    (evenGroup (evenTileRow 197))
    (tileInput angular evenGroup (evenTileRow 197) (evenTileL 197) (evenTileIdx 197)) ∧
    tileCheck angular (evenTileL 197) (evenTileW 197)
      (evenGroup (evenTileRow 197)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 197)))
      evenTile197 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `198` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile198 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 198) (evenTileD 198) (evenTileW 198) evenNodeRowE
    (evenGroup (evenTileRow 198))
    (tileInput angular evenGroup (evenTileRow 198) (evenTileL 198) (evenTileIdx 198)))

/-- Tile `198` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile198_cert : evenTile198 =
    tileCert gNode (evenTileS 198) (evenTileD 198) (evenTileW 198) evenNodeRowE
    (evenGroup (evenTileRow 198))
    (tileInput angular evenGroup (evenTileRow 198) (evenTileL 198) (evenTileIdx 198)) ∧
    tileCheck angular (evenTileL 198) (evenTileW 198)
      (evenGroup (evenTileRow 198)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 198)))
      evenTile198 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `199` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile199 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 199) (evenTileD 199) (evenTileW 199) evenNodeRowE
    (evenGroup (evenTileRow 199))
    (tileInput angular evenGroup (evenTileRow 199) (evenTileL 199) (evenTileIdx 199)))

/-- Tile `199` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile199_cert : evenTile199 =
    tileCert gNode (evenTileS 199) (evenTileD 199) (evenTileW 199) evenNodeRowE
    (evenGroup (evenTileRow 199))
    (tileInput angular evenGroup (evenTileRow 199) (evenTileL 199) (evenTileIdx 199)) ∧
    tileCheck angular (evenTileL 199) (evenTileW 199)
      (evenGroup (evenTileRow 199)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 199)))
      evenTile199 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `200` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile200 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 200) (evenTileD 200) (evenTileW 200) evenNodeRowE
    (evenGroup (evenTileRow 200))
    (tileInput angular evenGroup (evenTileRow 200) (evenTileL 200) (evenTileIdx 200)))

/-- Tile `200` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile200_cert : evenTile200 =
    tileCert gNode (evenTileS 200) (evenTileD 200) (evenTileW 200) evenNodeRowE
    (evenGroup (evenTileRow 200))
    (tileInput angular evenGroup (evenTileRow 200) (evenTileL 200) (evenTileIdx 200)) ∧
    tileCheck angular (evenTileL 200) (evenTileW 200)
      (evenGroup (evenTileRow 200)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 200)))
      evenTile200 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `201` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile201 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 201) (evenTileD 201) (evenTileW 201) evenNodeRowE
    (evenGroup (evenTileRow 201))
    (tileInput angular evenGroup (evenTileRow 201) (evenTileL 201) (evenTileIdx 201)))

/-- Tile `201` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile201_cert : evenTile201 =
    tileCert gNode (evenTileS 201) (evenTileD 201) (evenTileW 201) evenNodeRowE
    (evenGroup (evenTileRow 201))
    (tileInput angular evenGroup (evenTileRow 201) (evenTileL 201) (evenTileIdx 201)) ∧
    tileCheck angular (evenTileL 201) (evenTileW 201)
      (evenGroup (evenTileRow 201)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 201)))
      evenTile201 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `202` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile202 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 202) (evenTileD 202) (evenTileW 202) evenNodeRowE
    (evenGroup (evenTileRow 202))
    (tileInput angular evenGroup (evenTileRow 202) (evenTileL 202) (evenTileIdx 202)))

/-- Tile `202` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile202_cert : evenTile202 =
    tileCert gNode (evenTileS 202) (evenTileD 202) (evenTileW 202) evenNodeRowE
    (evenGroup (evenTileRow 202))
    (tileInput angular evenGroup (evenTileRow 202) (evenTileL 202) (evenTileIdx 202)) ∧
    tileCheck angular (evenTileL 202) (evenTileW 202)
      (evenGroup (evenTileRow 202)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 202)))
      evenTile202 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `203` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile203 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 203) (evenTileD 203) (evenTileW 203) evenNodeRowE
    (evenGroup (evenTileRow 203))
    (tileInput angular evenGroup (evenTileRow 203) (evenTileL 203) (evenTileIdx 203)))

/-- Tile `203` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile203_cert : evenTile203 =
    tileCert gNode (evenTileS 203) (evenTileD 203) (evenTileW 203) evenNodeRowE
    (evenGroup (evenTileRow 203))
    (tileInput angular evenGroup (evenTileRow 203) (evenTileL 203) (evenTileIdx 203)) ∧
    tileCheck angular (evenTileL 203) (evenTileW 203)
      (evenGroup (evenTileRow 203)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 203)))
      evenTile203 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `204` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile204 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 204) (evenTileD 204) (evenTileW 204) evenNodeRowE
    (evenGroup (evenTileRow 204))
    (tileInput angular evenGroup (evenTileRow 204) (evenTileL 204) (evenTileIdx 204)))

/-- Tile `204` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile204_cert : evenTile204 =
    tileCert gNode (evenTileS 204) (evenTileD 204) (evenTileW 204) evenNodeRowE
    (evenGroup (evenTileRow 204))
    (tileInput angular evenGroup (evenTileRow 204) (evenTileL 204) (evenTileIdx 204)) ∧
    tileCheck angular (evenTileL 204) (evenTileW 204)
      (evenGroup (evenTileRow 204)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 204)))
      evenTile204 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `205` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile205 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 205) (evenTileD 205) (evenTileW 205) evenNodeRowE
    (evenGroup (evenTileRow 205))
    (tileInput angular evenGroup (evenTileRow 205) (evenTileL 205) (evenTileIdx 205)))

/-- Tile `205` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile205_cert : evenTile205 =
    tileCert gNode (evenTileS 205) (evenTileD 205) (evenTileW 205) evenNodeRowE
    (evenGroup (evenTileRow 205))
    (tileInput angular evenGroup (evenTileRow 205) (evenTileL 205) (evenTileIdx 205)) ∧
    tileCheck angular (evenTileL 205) (evenTileW 205)
      (evenGroup (evenTileRow 205)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 205)))
      evenTile205 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `206` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile206 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 206) (evenTileD 206) (evenTileW 206) evenNodeRowE
    (evenGroup (evenTileRow 206))
    (tileInput angular evenGroup (evenTileRow 206) (evenTileL 206) (evenTileIdx 206)))

/-- Tile `206` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile206_cert : evenTile206 =
    tileCert gNode (evenTileS 206) (evenTileD 206) (evenTileW 206) evenNodeRowE
    (evenGroup (evenTileRow 206))
    (tileInput angular evenGroup (evenTileRow 206) (evenTileL 206) (evenTileIdx 206)) ∧
    tileCheck angular (evenTileL 206) (evenTileW 206)
      (evenGroup (evenTileRow 206)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 206)))
      evenTile206 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `207` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile207 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 207) (evenTileD 207) (evenTileW 207) evenNodeRowE
    (evenGroup (evenTileRow 207))
    (tileInput angular evenGroup (evenTileRow 207) (evenTileL 207) (evenTileIdx 207)))

/-- Tile `207` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile207_cert : evenTile207 =
    tileCert gNode (evenTileS 207) (evenTileD 207) (evenTileW 207) evenNodeRowE
    (evenGroup (evenTileRow 207))
    (tileInput angular evenGroup (evenTileRow 207) (evenTileL 207) (evenTileIdx 207)) ∧
    tileCheck angular (evenTileL 207) (evenTileW 207)
      (evenGroup (evenTileRow 207)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 207)))
      evenTile207 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `208` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile208 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 208) (evenTileD 208) (evenTileW 208) evenNodeRowE
    (evenGroup (evenTileRow 208))
    (tileInput angular evenGroup (evenTileRow 208) (evenTileL 208) (evenTileIdx 208)))

/-- Tile `208` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile208_cert : evenTile208 =
    tileCert gNode (evenTileS 208) (evenTileD 208) (evenTileW 208) evenNodeRowE
    (evenGroup (evenTileRow 208))
    (tileInput angular evenGroup (evenTileRow 208) (evenTileL 208) (evenTileIdx 208)) ∧
    tileCheck angular (evenTileL 208) (evenTileW 208)
      (evenGroup (evenTileRow 208)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 208)))
      evenTile208 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `209` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile209 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 209) (evenTileD 209) (evenTileW 209) evenNodeRowE
    (evenGroup (evenTileRow 209))
    (tileInput angular evenGroup (evenTileRow 209) (evenTileL 209) (evenTileIdx 209)))

/-- Tile `209` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile209_cert : evenTile209 =
    tileCert gNode (evenTileS 209) (evenTileD 209) (evenTileW 209) evenNodeRowE
    (evenGroup (evenTileRow 209))
    (tileInput angular evenGroup (evenTileRow 209) (evenTileL 209) (evenTileIdx 209)) ∧
    tileCheck angular (evenTileL 209) (evenTileW 209)
      (evenGroup (evenTileRow 209)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 209)))
      evenTile209 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `210` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile210 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 210) (evenTileD 210) (evenTileW 210) evenNodeRowE
    (evenGroup (evenTileRow 210))
    (tileInput angular evenGroup (evenTileRow 210) (evenTileL 210) (evenTileIdx 210)))

/-- Tile `210` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile210_cert : evenTile210 =
    tileCert gNode (evenTileS 210) (evenTileD 210) (evenTileW 210) evenNodeRowE
    (evenGroup (evenTileRow 210))
    (tileInput angular evenGroup (evenTileRow 210) (evenTileL 210) (evenTileIdx 210)) ∧
    tileCheck angular (evenTileL 210) (evenTileW 210)
      (evenGroup (evenTileRow 210)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 210)))
      evenTile210 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
