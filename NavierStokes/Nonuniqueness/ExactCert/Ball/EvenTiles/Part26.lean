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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part23
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 292 to 306 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile292_cert` to `evenTile306_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `292` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile292 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 292) (evenTileD 292) (evenTileW 292) evenNodeRowE
    (evenGroup (evenTileRow 292))
    (tileInput angular evenGroup (evenTileRow 292) (evenTileL 292) (evenTileIdx 292)))

/-- Tile `292` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile292_cert : evenTile292 =
    tileCert gNode (evenTileS 292) (evenTileD 292) (evenTileW 292) evenNodeRowE
    (evenGroup (evenTileRow 292))
    (tileInput angular evenGroup (evenTileRow 292) (evenTileL 292) (evenTileIdx 292)) ∧
    tileCheck angular (evenTileL 292) (evenTileW 292)
      (evenGroup (evenTileRow 292)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 292)))
      evenTile292 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `293` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile293 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 293) (evenTileD 293) (evenTileW 293) evenNodeRowE
    (evenGroup (evenTileRow 293))
    (tileInput angular evenGroup (evenTileRow 293) (evenTileL 293) (evenTileIdx 293)))

/-- Tile `293` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile293_cert : evenTile293 =
    tileCert gNode (evenTileS 293) (evenTileD 293) (evenTileW 293) evenNodeRowE
    (evenGroup (evenTileRow 293))
    (tileInput angular evenGroup (evenTileRow 293) (evenTileL 293) (evenTileIdx 293)) ∧
    tileCheck angular (evenTileL 293) (evenTileW 293)
      (evenGroup (evenTileRow 293)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 293)))
      evenTile293 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `294` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile294 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 294) (evenTileD 294) (evenTileW 294) evenNodeRowE
    (evenGroup (evenTileRow 294))
    (tileInput angular evenGroup (evenTileRow 294) (evenTileL 294) (evenTileIdx 294)))

/-- Tile `294` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile294_cert : evenTile294 =
    tileCert gNode (evenTileS 294) (evenTileD 294) (evenTileW 294) evenNodeRowE
    (evenGroup (evenTileRow 294))
    (tileInput angular evenGroup (evenTileRow 294) (evenTileL 294) (evenTileIdx 294)) ∧
    tileCheck angular (evenTileL 294) (evenTileW 294)
      (evenGroup (evenTileRow 294)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 294)))
      evenTile294 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `295` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile295 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 295) (evenTileD 295) (evenTileW 295) evenNodeRowE
    (evenGroup (evenTileRow 295))
    (tileInput angular evenGroup (evenTileRow 295) (evenTileL 295) (evenTileIdx 295)))

/-- Tile `295` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile295_cert : evenTile295 =
    tileCert gNode (evenTileS 295) (evenTileD 295) (evenTileW 295) evenNodeRowE
    (evenGroup (evenTileRow 295))
    (tileInput angular evenGroup (evenTileRow 295) (evenTileL 295) (evenTileIdx 295)) ∧
    tileCheck angular (evenTileL 295) (evenTileW 295)
      (evenGroup (evenTileRow 295)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 295)))
      evenTile295 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `296` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile296 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 296) (evenTileD 296) (evenTileW 296) evenNodeRowE
    (evenGroup (evenTileRow 296))
    (tileInput angular evenGroup (evenTileRow 296) (evenTileL 296) (evenTileIdx 296)))

/-- Tile `296` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile296_cert : evenTile296 =
    tileCert gNode (evenTileS 296) (evenTileD 296) (evenTileW 296) evenNodeRowE
    (evenGroup (evenTileRow 296))
    (tileInput angular evenGroup (evenTileRow 296) (evenTileL 296) (evenTileIdx 296)) ∧
    tileCheck angular (evenTileL 296) (evenTileW 296)
      (evenGroup (evenTileRow 296)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 296)))
      evenTile296 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `297` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile297 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 297) (evenTileD 297) (evenTileW 297) evenNodeRowE
    (evenGroup (evenTileRow 297))
    (tileInput angular evenGroup (evenTileRow 297) (evenTileL 297) (evenTileIdx 297)))

/-- Tile `297` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile297_cert : evenTile297 =
    tileCert gNode (evenTileS 297) (evenTileD 297) (evenTileW 297) evenNodeRowE
    (evenGroup (evenTileRow 297))
    (tileInput angular evenGroup (evenTileRow 297) (evenTileL 297) (evenTileIdx 297)) ∧
    tileCheck angular (evenTileL 297) (evenTileW 297)
      (evenGroup (evenTileRow 297)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 297)))
      evenTile297 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `298` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile298 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 298) (evenTileD 298) (evenTileW 298) evenNodeRowE
    (evenGroup (evenTileRow 298))
    (tileInput angular evenGroup (evenTileRow 298) (evenTileL 298) (evenTileIdx 298)))

/-- Tile `298` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile298_cert : evenTile298 =
    tileCert gNode (evenTileS 298) (evenTileD 298) (evenTileW 298) evenNodeRowE
    (evenGroup (evenTileRow 298))
    (tileInput angular evenGroup (evenTileRow 298) (evenTileL 298) (evenTileIdx 298)) ∧
    tileCheck angular (evenTileL 298) (evenTileW 298)
      (evenGroup (evenTileRow 298)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 298)))
      evenTile298 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `299` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile299 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 299) (evenTileD 299) (evenTileW 299) evenNodeRowE
    (evenGroup (evenTileRow 299))
    (tileInput angular evenGroup (evenTileRow 299) (evenTileL 299) (evenTileIdx 299)))

/-- Tile `299` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile299_cert : evenTile299 =
    tileCert gNode (evenTileS 299) (evenTileD 299) (evenTileW 299) evenNodeRowE
    (evenGroup (evenTileRow 299))
    (tileInput angular evenGroup (evenTileRow 299) (evenTileL 299) (evenTileIdx 299)) ∧
    tileCheck angular (evenTileL 299) (evenTileW 299)
      (evenGroup (evenTileRow 299)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 299)))
      evenTile299 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `300` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile300 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 300) (evenTileD 300) (evenTileW 300) evenNodeRowE
    (evenGroup (evenTileRow 300))
    (tileInput angular evenGroup (evenTileRow 300) (evenTileL 300) (evenTileIdx 300)))

/-- Tile `300` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile300_cert : evenTile300 =
    tileCert gNode (evenTileS 300) (evenTileD 300) (evenTileW 300) evenNodeRowE
    (evenGroup (evenTileRow 300))
    (tileInput angular evenGroup (evenTileRow 300) (evenTileL 300) (evenTileIdx 300)) ∧
    tileCheck angular (evenTileL 300) (evenTileW 300)
      (evenGroup (evenTileRow 300)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 300)))
      evenTile300 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `301` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile301 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 301) (evenTileD 301) (evenTileW 301) evenNodeRowE
    (evenGroup (evenTileRow 301))
    (tileInput angular evenGroup (evenTileRow 301) (evenTileL 301) (evenTileIdx 301)))

/-- Tile `301` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile301_cert : evenTile301 =
    tileCert gNode (evenTileS 301) (evenTileD 301) (evenTileW 301) evenNodeRowE
    (evenGroup (evenTileRow 301))
    (tileInput angular evenGroup (evenTileRow 301) (evenTileL 301) (evenTileIdx 301)) ∧
    tileCheck angular (evenTileL 301) (evenTileW 301)
      (evenGroup (evenTileRow 301)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 301)))
      evenTile301 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `302` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile302 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 302) (evenTileD 302) (evenTileW 302) evenNodeRowE
    (evenGroup (evenTileRow 302))
    (tileInput angular evenGroup (evenTileRow 302) (evenTileL 302) (evenTileIdx 302)))

/-- Tile `302` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile302_cert : evenTile302 =
    tileCert gNode (evenTileS 302) (evenTileD 302) (evenTileW 302) evenNodeRowE
    (evenGroup (evenTileRow 302))
    (tileInput angular evenGroup (evenTileRow 302) (evenTileL 302) (evenTileIdx 302)) ∧
    tileCheck angular (evenTileL 302) (evenTileW 302)
      (evenGroup (evenTileRow 302)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 302)))
      evenTile302 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `303` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile303 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 303) (evenTileD 303) (evenTileW 303) evenNodeRowE
    (evenGroup (evenTileRow 303))
    (tileInput angular evenGroup (evenTileRow 303) (evenTileL 303) (evenTileIdx 303)))

/-- Tile `303` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile303_cert : evenTile303 =
    tileCert gNode (evenTileS 303) (evenTileD 303) (evenTileW 303) evenNodeRowE
    (evenGroup (evenTileRow 303))
    (tileInput angular evenGroup (evenTileRow 303) (evenTileL 303) (evenTileIdx 303)) ∧
    tileCheck angular (evenTileL 303) (evenTileW 303)
      (evenGroup (evenTileRow 303)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 303)))
      evenTile303 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `304` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile304 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 304) (evenTileD 304) (evenTileW 304) evenNodeRowE
    (evenGroup (evenTileRow 304))
    (tileInput angular evenGroup (evenTileRow 304) (evenTileL 304) (evenTileIdx 304)))

/-- Tile `304` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile304_cert : evenTile304 =
    tileCert gNode (evenTileS 304) (evenTileD 304) (evenTileW 304) evenNodeRowE
    (evenGroup (evenTileRow 304))
    (tileInput angular evenGroup (evenTileRow 304) (evenTileL 304) (evenTileIdx 304)) ∧
    tileCheck angular (evenTileL 304) (evenTileW 304)
      (evenGroup (evenTileRow 304)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 304)))
      evenTile304 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `305` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile305 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 305) (evenTileD 305) (evenTileW 305) evenNodeRowE
    (evenGroup (evenTileRow 305))
    (tileInput angular evenGroup (evenTileRow 305) (evenTileL 305) (evenTileIdx 305)))

/-- Tile `305` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile305_cert : evenTile305 =
    tileCert gNode (evenTileS 305) (evenTileD 305) (evenTileW 305) evenNodeRowE
    (evenGroup (evenTileRow 305))
    (tileInput angular evenGroup (evenTileRow 305) (evenTileL 305) (evenTileIdx 305)) ∧
    tileCheck angular (evenTileL 305) (evenTileW 305)
      (evenGroup (evenTileRow 305)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 305)))
      evenTile305 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `306` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile306 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 306) (evenTileD 306) (evenTileW 306) evenNodeRowE
    (evenGroup (evenTileRow 306))
    (tileInput angular evenGroup (evenTileRow 306) (evenTileL 306) (evenTileIdx 306)))

/-- Tile `306` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile306_cert : evenTile306 =
    tileCert gNode (evenTileS 306) (evenTileD 306) (evenTileW 306) evenNodeRowE
    (evenGroup (evenTileRow 306))
    (tileInput angular evenGroup (evenTileRow 306) (evenTileL 306) (evenTileIdx 306)) ∧
    tileCheck angular (evenTileL 306) (evenTileW 306)
      (evenGroup (evenTileRow 306)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 306)))
      evenTile306 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
