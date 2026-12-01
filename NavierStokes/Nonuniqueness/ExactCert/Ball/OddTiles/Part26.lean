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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part23
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 292 to 306 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile292_cert` to `oddTile306_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `292` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile292 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 292) (oddTileD 292) (oddTileW 292) oddNodeRowE
    (oddGroup (oddTileRow 292))
    (tileInput angular oddGroup (oddTileRow 292) (oddTileL 292) (oddTileIdx 292)))

/-- Tile `292` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile292_cert : oddTile292 =
    tileCert gNode (oddTileS 292) (oddTileD 292) (oddTileW 292) oddNodeRowE
    (oddGroup (oddTileRow 292))
    (tileInput angular oddGroup (oddTileRow 292) (oddTileL 292) (oddTileIdx 292)) ∧
    tileCheck angular (oddTileL 292) (oddTileW 292)
      (oddGroup (oddTileRow 292)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 292)))
      oddTile292 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `293` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile293 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 293) (oddTileD 293) (oddTileW 293) oddNodeRowE
    (oddGroup (oddTileRow 293))
    (tileInput angular oddGroup (oddTileRow 293) (oddTileL 293) (oddTileIdx 293)))

/-- Tile `293` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile293_cert : oddTile293 =
    tileCert gNode (oddTileS 293) (oddTileD 293) (oddTileW 293) oddNodeRowE
    (oddGroup (oddTileRow 293))
    (tileInput angular oddGroup (oddTileRow 293) (oddTileL 293) (oddTileIdx 293)) ∧
    tileCheck angular (oddTileL 293) (oddTileW 293)
      (oddGroup (oddTileRow 293)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 293)))
      oddTile293 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `294` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile294 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 294) (oddTileD 294) (oddTileW 294) oddNodeRowE
    (oddGroup (oddTileRow 294))
    (tileInput angular oddGroup (oddTileRow 294) (oddTileL 294) (oddTileIdx 294)))

/-- Tile `294` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile294_cert : oddTile294 =
    tileCert gNode (oddTileS 294) (oddTileD 294) (oddTileW 294) oddNodeRowE
    (oddGroup (oddTileRow 294))
    (tileInput angular oddGroup (oddTileRow 294) (oddTileL 294) (oddTileIdx 294)) ∧
    tileCheck angular (oddTileL 294) (oddTileW 294)
      (oddGroup (oddTileRow 294)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 294)))
      oddTile294 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `295` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile295 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 295) (oddTileD 295) (oddTileW 295) oddNodeRowE
    (oddGroup (oddTileRow 295))
    (tileInput angular oddGroup (oddTileRow 295) (oddTileL 295) (oddTileIdx 295)))

/-- Tile `295` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile295_cert : oddTile295 =
    tileCert gNode (oddTileS 295) (oddTileD 295) (oddTileW 295) oddNodeRowE
    (oddGroup (oddTileRow 295))
    (tileInput angular oddGroup (oddTileRow 295) (oddTileL 295) (oddTileIdx 295)) ∧
    tileCheck angular (oddTileL 295) (oddTileW 295)
      (oddGroup (oddTileRow 295)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 295)))
      oddTile295 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `296` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile296 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 296) (oddTileD 296) (oddTileW 296) oddNodeRowE
    (oddGroup (oddTileRow 296))
    (tileInput angular oddGroup (oddTileRow 296) (oddTileL 296) (oddTileIdx 296)))

/-- Tile `296` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile296_cert : oddTile296 =
    tileCert gNode (oddTileS 296) (oddTileD 296) (oddTileW 296) oddNodeRowE
    (oddGroup (oddTileRow 296))
    (tileInput angular oddGroup (oddTileRow 296) (oddTileL 296) (oddTileIdx 296)) ∧
    tileCheck angular (oddTileL 296) (oddTileW 296)
      (oddGroup (oddTileRow 296)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 296)))
      oddTile296 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `297` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile297 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 297) (oddTileD 297) (oddTileW 297) oddNodeRowE
    (oddGroup (oddTileRow 297))
    (tileInput angular oddGroup (oddTileRow 297) (oddTileL 297) (oddTileIdx 297)))

/-- Tile `297` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile297_cert : oddTile297 =
    tileCert gNode (oddTileS 297) (oddTileD 297) (oddTileW 297) oddNodeRowE
    (oddGroup (oddTileRow 297))
    (tileInput angular oddGroup (oddTileRow 297) (oddTileL 297) (oddTileIdx 297)) ∧
    tileCheck angular (oddTileL 297) (oddTileW 297)
      (oddGroup (oddTileRow 297)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 297)))
      oddTile297 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `298` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile298 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 298) (oddTileD 298) (oddTileW 298) oddNodeRowE
    (oddGroup (oddTileRow 298))
    (tileInput angular oddGroup (oddTileRow 298) (oddTileL 298) (oddTileIdx 298)))

/-- Tile `298` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile298_cert : oddTile298 =
    tileCert gNode (oddTileS 298) (oddTileD 298) (oddTileW 298) oddNodeRowE
    (oddGroup (oddTileRow 298))
    (tileInput angular oddGroup (oddTileRow 298) (oddTileL 298) (oddTileIdx 298)) ∧
    tileCheck angular (oddTileL 298) (oddTileW 298)
      (oddGroup (oddTileRow 298)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 298)))
      oddTile298 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `299` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile299 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 299) (oddTileD 299) (oddTileW 299) oddNodeRowE
    (oddGroup (oddTileRow 299))
    (tileInput angular oddGroup (oddTileRow 299) (oddTileL 299) (oddTileIdx 299)))

/-- Tile `299` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile299_cert : oddTile299 =
    tileCert gNode (oddTileS 299) (oddTileD 299) (oddTileW 299) oddNodeRowE
    (oddGroup (oddTileRow 299))
    (tileInput angular oddGroup (oddTileRow 299) (oddTileL 299) (oddTileIdx 299)) ∧
    tileCheck angular (oddTileL 299) (oddTileW 299)
      (oddGroup (oddTileRow 299)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 299)))
      oddTile299 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `300` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile300 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 300) (oddTileD 300) (oddTileW 300) oddNodeRowE
    (oddGroup (oddTileRow 300))
    (tileInput angular oddGroup (oddTileRow 300) (oddTileL 300) (oddTileIdx 300)))

/-- Tile `300` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile300_cert : oddTile300 =
    tileCert gNode (oddTileS 300) (oddTileD 300) (oddTileW 300) oddNodeRowE
    (oddGroup (oddTileRow 300))
    (tileInput angular oddGroup (oddTileRow 300) (oddTileL 300) (oddTileIdx 300)) ∧
    tileCheck angular (oddTileL 300) (oddTileW 300)
      (oddGroup (oddTileRow 300)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 300)))
      oddTile300 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `301` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile301 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 301) (oddTileD 301) (oddTileW 301) oddNodeRowE
    (oddGroup (oddTileRow 301))
    (tileInput angular oddGroup (oddTileRow 301) (oddTileL 301) (oddTileIdx 301)))

/-- Tile `301` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile301_cert : oddTile301 =
    tileCert gNode (oddTileS 301) (oddTileD 301) (oddTileW 301) oddNodeRowE
    (oddGroup (oddTileRow 301))
    (tileInput angular oddGroup (oddTileRow 301) (oddTileL 301) (oddTileIdx 301)) ∧
    tileCheck angular (oddTileL 301) (oddTileW 301)
      (oddGroup (oddTileRow 301)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 301)))
      oddTile301 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `302` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile302 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 302) (oddTileD 302) (oddTileW 302) oddNodeRowE
    (oddGroup (oddTileRow 302))
    (tileInput angular oddGroup (oddTileRow 302) (oddTileL 302) (oddTileIdx 302)))

/-- Tile `302` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile302_cert : oddTile302 =
    tileCert gNode (oddTileS 302) (oddTileD 302) (oddTileW 302) oddNodeRowE
    (oddGroup (oddTileRow 302))
    (tileInput angular oddGroup (oddTileRow 302) (oddTileL 302) (oddTileIdx 302)) ∧
    tileCheck angular (oddTileL 302) (oddTileW 302)
      (oddGroup (oddTileRow 302)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 302)))
      oddTile302 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `303` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile303 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 303) (oddTileD 303) (oddTileW 303) oddNodeRowE
    (oddGroup (oddTileRow 303))
    (tileInput angular oddGroup (oddTileRow 303) (oddTileL 303) (oddTileIdx 303)))

/-- Tile `303` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile303_cert : oddTile303 =
    tileCert gNode (oddTileS 303) (oddTileD 303) (oddTileW 303) oddNodeRowE
    (oddGroup (oddTileRow 303))
    (tileInput angular oddGroup (oddTileRow 303) (oddTileL 303) (oddTileIdx 303)) ∧
    tileCheck angular (oddTileL 303) (oddTileW 303)
      (oddGroup (oddTileRow 303)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 303)))
      oddTile303 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `304` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile304 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 304) (oddTileD 304) (oddTileW 304) oddNodeRowE
    (oddGroup (oddTileRow 304))
    (tileInput angular oddGroup (oddTileRow 304) (oddTileL 304) (oddTileIdx 304)))

/-- Tile `304` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile304_cert : oddTile304 =
    tileCert gNode (oddTileS 304) (oddTileD 304) (oddTileW 304) oddNodeRowE
    (oddGroup (oddTileRow 304))
    (tileInput angular oddGroup (oddTileRow 304) (oddTileL 304) (oddTileIdx 304)) ∧
    tileCheck angular (oddTileL 304) (oddTileW 304)
      (oddGroup (oddTileRow 304)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 304)))
      oddTile304 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `305` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile305 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 305) (oddTileD 305) (oddTileW 305) oddNodeRowE
    (oddGroup (oddTileRow 305))
    (tileInput angular oddGroup (oddTileRow 305) (oddTileL 305) (oddTileIdx 305)))

/-- Tile `305` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile305_cert : oddTile305 =
    tileCert gNode (oddTileS 305) (oddTileD 305) (oddTileW 305) oddNodeRowE
    (oddGroup (oddTileRow 305))
    (tileInput angular oddGroup (oddTileRow 305) (oddTileL 305) (oddTileIdx 305)) ∧
    tileCheck angular (oddTileL 305) (oddTileW 305)
      (oddGroup (oddTileRow 305)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 305)))
      oddTile305 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `306` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile306 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 306) (oddTileD 306) (oddTileW 306) oddNodeRowE
    (oddGroup (oddTileRow 306))
    (tileInput angular oddGroup (oddTileRow 306) (oddTileL 306) (oddTileIdx 306)))

/-- Tile `306` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile306_cert : oddTile306 =
    tileCert gNode (oddTileS 306) (oddTileD 306) (oddTileW 306) oddNodeRowE
    (oddGroup (oddTileRow 306))
    (tileInput angular oddGroup (oddTileRow 306) (oddTileL 306) (oddTileIdx 306)) ∧
    tileCheck angular (oddTileL 306) (oddTileW 306)
      (oddGroup (oddTileRow 306)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 306)))
      oddTile306 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
