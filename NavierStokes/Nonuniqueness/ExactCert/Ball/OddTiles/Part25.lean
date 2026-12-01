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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part22
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 280 to 291 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile280_cert` to `oddTile291_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `280` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile280 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 280) (oddTileD 280) (oddTileW 280) oddNodeRowE
    (oddGroup (oddTileRow 280))
    (tileInput angular oddGroup (oddTileRow 280) (oddTileL 280) (oddTileIdx 280)))

/-- Tile `280` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile280_cert : oddTile280 =
    tileCert gNode (oddTileS 280) (oddTileD 280) (oddTileW 280) oddNodeRowE
    (oddGroup (oddTileRow 280))
    (tileInput angular oddGroup (oddTileRow 280) (oddTileL 280) (oddTileIdx 280)) ∧
    tileCheck angular (oddTileL 280) (oddTileW 280)
      (oddGroup (oddTileRow 280)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 280)))
      oddTile280 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `281` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile281 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 281) (oddTileD 281) (oddTileW 281) oddNodeRowE
    (oddGroup (oddTileRow 281))
    (tileInput angular oddGroup (oddTileRow 281) (oddTileL 281) (oddTileIdx 281)))

/-- Tile `281` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile281_cert : oddTile281 =
    tileCert gNode (oddTileS 281) (oddTileD 281) (oddTileW 281) oddNodeRowE
    (oddGroup (oddTileRow 281))
    (tileInput angular oddGroup (oddTileRow 281) (oddTileL 281) (oddTileIdx 281)) ∧
    tileCheck angular (oddTileL 281) (oddTileW 281)
      (oddGroup (oddTileRow 281)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 281)))
      oddTile281 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `282` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile282 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 282) (oddTileD 282) (oddTileW 282) oddNodeRowE
    (oddGroup (oddTileRow 282))
    (tileInput angular oddGroup (oddTileRow 282) (oddTileL 282) (oddTileIdx 282)))

/-- Tile `282` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile282_cert : oddTile282 =
    tileCert gNode (oddTileS 282) (oddTileD 282) (oddTileW 282) oddNodeRowE
    (oddGroup (oddTileRow 282))
    (tileInput angular oddGroup (oddTileRow 282) (oddTileL 282) (oddTileIdx 282)) ∧
    tileCheck angular (oddTileL 282) (oddTileW 282)
      (oddGroup (oddTileRow 282)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 282)))
      oddTile282 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `283` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile283 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 283) (oddTileD 283) (oddTileW 283) oddNodeRowE
    (oddGroup (oddTileRow 283))
    (tileInput angular oddGroup (oddTileRow 283) (oddTileL 283) (oddTileIdx 283)))

/-- Tile `283` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile283_cert : oddTile283 =
    tileCert gNode (oddTileS 283) (oddTileD 283) (oddTileW 283) oddNodeRowE
    (oddGroup (oddTileRow 283))
    (tileInput angular oddGroup (oddTileRow 283) (oddTileL 283) (oddTileIdx 283)) ∧
    tileCheck angular (oddTileL 283) (oddTileW 283)
      (oddGroup (oddTileRow 283)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 283)))
      oddTile283 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `284` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile284 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 284) (oddTileD 284) (oddTileW 284) oddNodeRowE
    (oddGroup (oddTileRow 284))
    (tileInput angular oddGroup (oddTileRow 284) (oddTileL 284) (oddTileIdx 284)))

/-- Tile `284` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile284_cert : oddTile284 =
    tileCert gNode (oddTileS 284) (oddTileD 284) (oddTileW 284) oddNodeRowE
    (oddGroup (oddTileRow 284))
    (tileInput angular oddGroup (oddTileRow 284) (oddTileL 284) (oddTileIdx 284)) ∧
    tileCheck angular (oddTileL 284) (oddTileW 284)
      (oddGroup (oddTileRow 284)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 284)))
      oddTile284 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `285` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile285 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 285) (oddTileD 285) (oddTileW 285) oddNodeRowE
    (oddGroup (oddTileRow 285))
    (tileInput angular oddGroup (oddTileRow 285) (oddTileL 285) (oddTileIdx 285)))

/-- Tile `285` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile285_cert : oddTile285 =
    tileCert gNode (oddTileS 285) (oddTileD 285) (oddTileW 285) oddNodeRowE
    (oddGroup (oddTileRow 285))
    (tileInput angular oddGroup (oddTileRow 285) (oddTileL 285) (oddTileIdx 285)) ∧
    tileCheck angular (oddTileL 285) (oddTileW 285)
      (oddGroup (oddTileRow 285)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 285)))
      oddTile285 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `286` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile286 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 286) (oddTileD 286) (oddTileW 286) oddNodeRowE
    (oddGroup (oddTileRow 286))
    (tileInput angular oddGroup (oddTileRow 286) (oddTileL 286) (oddTileIdx 286)))

/-- Tile `286` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile286_cert : oddTile286 =
    tileCert gNode (oddTileS 286) (oddTileD 286) (oddTileW 286) oddNodeRowE
    (oddGroup (oddTileRow 286))
    (tileInput angular oddGroup (oddTileRow 286) (oddTileL 286) (oddTileIdx 286)) ∧
    tileCheck angular (oddTileL 286) (oddTileW 286)
      (oddGroup (oddTileRow 286)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 286)))
      oddTile286 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `287` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile287 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 287) (oddTileD 287) (oddTileW 287) oddNodeRowE
    (oddGroup (oddTileRow 287))
    (tileInput angular oddGroup (oddTileRow 287) (oddTileL 287) (oddTileIdx 287)))

/-- Tile `287` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile287_cert : oddTile287 =
    tileCert gNode (oddTileS 287) (oddTileD 287) (oddTileW 287) oddNodeRowE
    (oddGroup (oddTileRow 287))
    (tileInput angular oddGroup (oddTileRow 287) (oddTileL 287) (oddTileIdx 287)) ∧
    tileCheck angular (oddTileL 287) (oddTileW 287)
      (oddGroup (oddTileRow 287)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 287)))
      oddTile287 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `288` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile288 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 288) (oddTileD 288) (oddTileW 288) oddNodeRowE
    (oddGroup (oddTileRow 288))
    (tileInput angular oddGroup (oddTileRow 288) (oddTileL 288) (oddTileIdx 288)))

/-- Tile `288` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile288_cert : oddTile288 =
    tileCert gNode (oddTileS 288) (oddTileD 288) (oddTileW 288) oddNodeRowE
    (oddGroup (oddTileRow 288))
    (tileInput angular oddGroup (oddTileRow 288) (oddTileL 288) (oddTileIdx 288)) ∧
    tileCheck angular (oddTileL 288) (oddTileW 288)
      (oddGroup (oddTileRow 288)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 288)))
      oddTile288 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `289` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile289 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 289) (oddTileD 289) (oddTileW 289) oddNodeRowE
    (oddGroup (oddTileRow 289))
    (tileInput angular oddGroup (oddTileRow 289) (oddTileL 289) (oddTileIdx 289)))

/-- Tile `289` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile289_cert : oddTile289 =
    tileCert gNode (oddTileS 289) (oddTileD 289) (oddTileW 289) oddNodeRowE
    (oddGroup (oddTileRow 289))
    (tileInput angular oddGroup (oddTileRow 289) (oddTileL 289) (oddTileIdx 289)) ∧
    tileCheck angular (oddTileL 289) (oddTileW 289)
      (oddGroup (oddTileRow 289)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 289)))
      oddTile289 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `290` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile290 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 290) (oddTileD 290) (oddTileW 290) oddNodeRowE
    (oddGroup (oddTileRow 290))
    (tileInput angular oddGroup (oddTileRow 290) (oddTileL 290) (oddTileIdx 290)))

/-- Tile `290` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile290_cert : oddTile290 =
    tileCert gNode (oddTileS 290) (oddTileD 290) (oddTileW 290) oddNodeRowE
    (oddGroup (oddTileRow 290))
    (tileInput angular oddGroup (oddTileRow 290) (oddTileL 290) (oddTileIdx 290)) ∧
    tileCheck angular (oddTileL 290) (oddTileW 290)
      (oddGroup (oddTileRow 290)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 290)))
      oddTile290 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `291` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile291 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 291) (oddTileD 291) (oddTileW 291) oddNodeRowE
    (oddGroup (oddTileRow 291))
    (tileInput angular oddGroup (oddTileRow 291) (oddTileL 291) (oddTileIdx 291)))

/-- Tile `291` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile291_cert : oddTile291 =
    tileCert gNode (oddTileS 291) (oddTileD 291) (oddTileW 291) oddNodeRowE
    (oddGroup (oddTileRow 291))
    (tileInput angular oddGroup (oddTileRow 291) (oddTileL 291) (oddTileIdx 291)) ∧
    tileCheck angular (oddTileL 291) (oddTileW 291)
      (oddGroup (oddTileRow 291)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 291)))
      oddTile291 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
