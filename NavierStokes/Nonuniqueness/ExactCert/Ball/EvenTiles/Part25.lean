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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part22
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 280 to 291 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile280_cert` to `evenTile291_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `280` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile280 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 280) (evenTileD 280) (evenTileW 280) evenNodeRowE
    (evenGroup (evenTileRow 280))
    (tileInput angular evenGroup (evenTileRow 280) (evenTileL 280) (evenTileIdx 280)))

/-- Tile `280` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile280_cert : evenTile280 =
    tileCert gNode (evenTileS 280) (evenTileD 280) (evenTileW 280) evenNodeRowE
    (evenGroup (evenTileRow 280))
    (tileInput angular evenGroup (evenTileRow 280) (evenTileL 280) (evenTileIdx 280)) ∧
    tileCheck angular (evenTileL 280) (evenTileW 280)
      (evenGroup (evenTileRow 280)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 280)))
      evenTile280 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `281` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile281 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 281) (evenTileD 281) (evenTileW 281) evenNodeRowE
    (evenGroup (evenTileRow 281))
    (tileInput angular evenGroup (evenTileRow 281) (evenTileL 281) (evenTileIdx 281)))

/-- Tile `281` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile281_cert : evenTile281 =
    tileCert gNode (evenTileS 281) (evenTileD 281) (evenTileW 281) evenNodeRowE
    (evenGroup (evenTileRow 281))
    (tileInput angular evenGroup (evenTileRow 281) (evenTileL 281) (evenTileIdx 281)) ∧
    tileCheck angular (evenTileL 281) (evenTileW 281)
      (evenGroup (evenTileRow 281)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 281)))
      evenTile281 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `282` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile282 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 282) (evenTileD 282) (evenTileW 282) evenNodeRowE
    (evenGroup (evenTileRow 282))
    (tileInput angular evenGroup (evenTileRow 282) (evenTileL 282) (evenTileIdx 282)))

/-- Tile `282` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile282_cert : evenTile282 =
    tileCert gNode (evenTileS 282) (evenTileD 282) (evenTileW 282) evenNodeRowE
    (evenGroup (evenTileRow 282))
    (tileInput angular evenGroup (evenTileRow 282) (evenTileL 282) (evenTileIdx 282)) ∧
    tileCheck angular (evenTileL 282) (evenTileW 282)
      (evenGroup (evenTileRow 282)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 282)))
      evenTile282 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `283` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile283 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 283) (evenTileD 283) (evenTileW 283) evenNodeRowE
    (evenGroup (evenTileRow 283))
    (tileInput angular evenGroup (evenTileRow 283) (evenTileL 283) (evenTileIdx 283)))

/-- Tile `283` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile283_cert : evenTile283 =
    tileCert gNode (evenTileS 283) (evenTileD 283) (evenTileW 283) evenNodeRowE
    (evenGroup (evenTileRow 283))
    (tileInput angular evenGroup (evenTileRow 283) (evenTileL 283) (evenTileIdx 283)) ∧
    tileCheck angular (evenTileL 283) (evenTileW 283)
      (evenGroup (evenTileRow 283)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 283)))
      evenTile283 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `284` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile284 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 284) (evenTileD 284) (evenTileW 284) evenNodeRowE
    (evenGroup (evenTileRow 284))
    (tileInput angular evenGroup (evenTileRow 284) (evenTileL 284) (evenTileIdx 284)))

/-- Tile `284` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile284_cert : evenTile284 =
    tileCert gNode (evenTileS 284) (evenTileD 284) (evenTileW 284) evenNodeRowE
    (evenGroup (evenTileRow 284))
    (tileInput angular evenGroup (evenTileRow 284) (evenTileL 284) (evenTileIdx 284)) ∧
    tileCheck angular (evenTileL 284) (evenTileW 284)
      (evenGroup (evenTileRow 284)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 284)))
      evenTile284 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `285` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile285 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 285) (evenTileD 285) (evenTileW 285) evenNodeRowE
    (evenGroup (evenTileRow 285))
    (tileInput angular evenGroup (evenTileRow 285) (evenTileL 285) (evenTileIdx 285)))

/-- Tile `285` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile285_cert : evenTile285 =
    tileCert gNode (evenTileS 285) (evenTileD 285) (evenTileW 285) evenNodeRowE
    (evenGroup (evenTileRow 285))
    (tileInput angular evenGroup (evenTileRow 285) (evenTileL 285) (evenTileIdx 285)) ∧
    tileCheck angular (evenTileL 285) (evenTileW 285)
      (evenGroup (evenTileRow 285)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 285)))
      evenTile285 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `286` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile286 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 286) (evenTileD 286) (evenTileW 286) evenNodeRowE
    (evenGroup (evenTileRow 286))
    (tileInput angular evenGroup (evenTileRow 286) (evenTileL 286) (evenTileIdx 286)))

/-- Tile `286` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile286_cert : evenTile286 =
    tileCert gNode (evenTileS 286) (evenTileD 286) (evenTileW 286) evenNodeRowE
    (evenGroup (evenTileRow 286))
    (tileInput angular evenGroup (evenTileRow 286) (evenTileL 286) (evenTileIdx 286)) ∧
    tileCheck angular (evenTileL 286) (evenTileW 286)
      (evenGroup (evenTileRow 286)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 286)))
      evenTile286 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `287` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile287 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 287) (evenTileD 287) (evenTileW 287) evenNodeRowE
    (evenGroup (evenTileRow 287))
    (tileInput angular evenGroup (evenTileRow 287) (evenTileL 287) (evenTileIdx 287)))

/-- Tile `287` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile287_cert : evenTile287 =
    tileCert gNode (evenTileS 287) (evenTileD 287) (evenTileW 287) evenNodeRowE
    (evenGroup (evenTileRow 287))
    (tileInput angular evenGroup (evenTileRow 287) (evenTileL 287) (evenTileIdx 287)) ∧
    tileCheck angular (evenTileL 287) (evenTileW 287)
      (evenGroup (evenTileRow 287)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 287)))
      evenTile287 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `288` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile288 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 288) (evenTileD 288) (evenTileW 288) evenNodeRowE
    (evenGroup (evenTileRow 288))
    (tileInput angular evenGroup (evenTileRow 288) (evenTileL 288) (evenTileIdx 288)))

/-- Tile `288` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile288_cert : evenTile288 =
    tileCert gNode (evenTileS 288) (evenTileD 288) (evenTileW 288) evenNodeRowE
    (evenGroup (evenTileRow 288))
    (tileInput angular evenGroup (evenTileRow 288) (evenTileL 288) (evenTileIdx 288)) ∧
    tileCheck angular (evenTileL 288) (evenTileW 288)
      (evenGroup (evenTileRow 288)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 288)))
      evenTile288 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `289` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile289 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 289) (evenTileD 289) (evenTileW 289) evenNodeRowE
    (evenGroup (evenTileRow 289))
    (tileInput angular evenGroup (evenTileRow 289) (evenTileL 289) (evenTileIdx 289)))

/-- Tile `289` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile289_cert : evenTile289 =
    tileCert gNode (evenTileS 289) (evenTileD 289) (evenTileW 289) evenNodeRowE
    (evenGroup (evenTileRow 289))
    (tileInput angular evenGroup (evenTileRow 289) (evenTileL 289) (evenTileIdx 289)) ∧
    tileCheck angular (evenTileL 289) (evenTileW 289)
      (evenGroup (evenTileRow 289)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 289)))
      evenTile289 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `290` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile290 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 290) (evenTileD 290) (evenTileW 290) evenNodeRowE
    (evenGroup (evenTileRow 290))
    (tileInput angular evenGroup (evenTileRow 290) (evenTileL 290) (evenTileIdx 290)))

/-- Tile `290` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile290_cert : evenTile290 =
    tileCert gNode (evenTileS 290) (evenTileD 290) (evenTileW 290) evenNodeRowE
    (evenGroup (evenTileRow 290))
    (tileInput angular evenGroup (evenTileRow 290) (evenTileL 290) (evenTileIdx 290)) ∧
    tileCheck angular (evenTileL 290) (evenTileW 290)
      (evenGroup (evenTileRow 290)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 290)))
      evenTile290 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `291` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile291 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 291) (evenTileD 291) (evenTileW 291) evenNodeRowE
    (evenGroup (evenTileRow 291))
    (tileInput angular evenGroup (evenTileRow 291) (evenTileL 291) (evenTileIdx 291)))

/-- Tile `291` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile291_cert : evenTile291 =
    tileCert gNode (evenTileS 291) (evenTileD 291) (evenTileW 291) evenNodeRowE
    (evenGroup (evenTileRow 291))
    (tileInput angular evenGroup (evenTileRow 291) (evenTileL 291) (evenTileIdx 291)) ∧
    tileCheck angular (evenTileL 291) (evenTileW 291)
      (evenGroup (evenTileRow 291)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 291)))
      evenTile291 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
