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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part24
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 307 to 318 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile307_cert` to `oddTile318_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `307` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile307 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 307) (oddTileD 307) (oddTileW 307) oddNodeRowE
    (oddGroup (oddTileRow 307))
    (tileInput angular oddGroup (oddTileRow 307) (oddTileL 307) (oddTileIdx 307)))

/-- Tile `307` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile307_cert : oddTile307 =
    tileCert gNode (oddTileS 307) (oddTileD 307) (oddTileW 307) oddNodeRowE
    (oddGroup (oddTileRow 307))
    (tileInput angular oddGroup (oddTileRow 307) (oddTileL 307) (oddTileIdx 307)) ∧
    tileCheck angular (oddTileL 307) (oddTileW 307)
      (oddGroup (oddTileRow 307)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 307)))
      oddTile307 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `308` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile308 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 308) (oddTileD 308) (oddTileW 308) oddNodeRowE
    (oddGroup (oddTileRow 308))
    (tileInput angular oddGroup (oddTileRow 308) (oddTileL 308) (oddTileIdx 308)))

/-- Tile `308` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile308_cert : oddTile308 =
    tileCert gNode (oddTileS 308) (oddTileD 308) (oddTileW 308) oddNodeRowE
    (oddGroup (oddTileRow 308))
    (tileInput angular oddGroup (oddTileRow 308) (oddTileL 308) (oddTileIdx 308)) ∧
    tileCheck angular (oddTileL 308) (oddTileW 308)
      (oddGroup (oddTileRow 308)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 308)))
      oddTile308 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `309` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile309 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 309) (oddTileD 309) (oddTileW 309) oddNodeRowE
    (oddGroup (oddTileRow 309))
    (tileInput angular oddGroup (oddTileRow 309) (oddTileL 309) (oddTileIdx 309)))

/-- Tile `309` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile309_cert : oddTile309 =
    tileCert gNode (oddTileS 309) (oddTileD 309) (oddTileW 309) oddNodeRowE
    (oddGroup (oddTileRow 309))
    (tileInput angular oddGroup (oddTileRow 309) (oddTileL 309) (oddTileIdx 309)) ∧
    tileCheck angular (oddTileL 309) (oddTileW 309)
      (oddGroup (oddTileRow 309)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 309)))
      oddTile309 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `310` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile310 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 310) (oddTileD 310) (oddTileW 310) oddNodeRowE
    (oddGroup (oddTileRow 310))
    (tileInput angular oddGroup (oddTileRow 310) (oddTileL 310) (oddTileIdx 310)))

/-- Tile `310` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile310_cert : oddTile310 =
    tileCert gNode (oddTileS 310) (oddTileD 310) (oddTileW 310) oddNodeRowE
    (oddGroup (oddTileRow 310))
    (tileInput angular oddGroup (oddTileRow 310) (oddTileL 310) (oddTileIdx 310)) ∧
    tileCheck angular (oddTileL 310) (oddTileW 310)
      (oddGroup (oddTileRow 310)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 310)))
      oddTile310 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `311` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile311 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 311) (oddTileD 311) (oddTileW 311) oddNodeRowE
    (oddGroup (oddTileRow 311))
    (tileInput angular oddGroup (oddTileRow 311) (oddTileL 311) (oddTileIdx 311)))

/-- Tile `311` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile311_cert : oddTile311 =
    tileCert gNode (oddTileS 311) (oddTileD 311) (oddTileW 311) oddNodeRowE
    (oddGroup (oddTileRow 311))
    (tileInput angular oddGroup (oddTileRow 311) (oddTileL 311) (oddTileIdx 311)) ∧
    tileCheck angular (oddTileL 311) (oddTileW 311)
      (oddGroup (oddTileRow 311)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 311)))
      oddTile311 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `312` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile312 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 312) (oddTileD 312) (oddTileW 312) oddNodeRowE
    (oddGroup (oddTileRow 312))
    (tileInput angular oddGroup (oddTileRow 312) (oddTileL 312) (oddTileIdx 312)))

/-- Tile `312` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile312_cert : oddTile312 =
    tileCert gNode (oddTileS 312) (oddTileD 312) (oddTileW 312) oddNodeRowE
    (oddGroup (oddTileRow 312))
    (tileInput angular oddGroup (oddTileRow 312) (oddTileL 312) (oddTileIdx 312)) ∧
    tileCheck angular (oddTileL 312) (oddTileW 312)
      (oddGroup (oddTileRow 312)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 312)))
      oddTile312 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `313` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile313 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 313) (oddTileD 313) (oddTileW 313) oddNodeRowE
    (oddGroup (oddTileRow 313))
    (tileInput angular oddGroup (oddTileRow 313) (oddTileL 313) (oddTileIdx 313)))

/-- Tile `313` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile313_cert : oddTile313 =
    tileCert gNode (oddTileS 313) (oddTileD 313) (oddTileW 313) oddNodeRowE
    (oddGroup (oddTileRow 313))
    (tileInput angular oddGroup (oddTileRow 313) (oddTileL 313) (oddTileIdx 313)) ∧
    tileCheck angular (oddTileL 313) (oddTileW 313)
      (oddGroup (oddTileRow 313)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 313)))
      oddTile313 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `314` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile314 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 314) (oddTileD 314) (oddTileW 314) oddNodeRowE
    (oddGroup (oddTileRow 314))
    (tileInput angular oddGroup (oddTileRow 314) (oddTileL 314) (oddTileIdx 314)))

/-- Tile `314` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile314_cert : oddTile314 =
    tileCert gNode (oddTileS 314) (oddTileD 314) (oddTileW 314) oddNodeRowE
    (oddGroup (oddTileRow 314))
    (tileInput angular oddGroup (oddTileRow 314) (oddTileL 314) (oddTileIdx 314)) ∧
    tileCheck angular (oddTileL 314) (oddTileW 314)
      (oddGroup (oddTileRow 314)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 314)))
      oddTile314 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `315` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile315 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 315) (oddTileD 315) (oddTileW 315) oddNodeRowE
    (oddGroup (oddTileRow 315))
    (tileInput angular oddGroup (oddTileRow 315) (oddTileL 315) (oddTileIdx 315)))

/-- Tile `315` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile315_cert : oddTile315 =
    tileCert gNode (oddTileS 315) (oddTileD 315) (oddTileW 315) oddNodeRowE
    (oddGroup (oddTileRow 315))
    (tileInput angular oddGroup (oddTileRow 315) (oddTileL 315) (oddTileIdx 315)) ∧
    tileCheck angular (oddTileL 315) (oddTileW 315)
      (oddGroup (oddTileRow 315)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 315)))
      oddTile315 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `316` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile316 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 316) (oddTileD 316) (oddTileW 316) oddNodeRowE
    (oddGroup (oddTileRow 316))
    (tileInput angular oddGroup (oddTileRow 316) (oddTileL 316) (oddTileIdx 316)))

/-- Tile `316` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile316_cert : oddTile316 =
    tileCert gNode (oddTileS 316) (oddTileD 316) (oddTileW 316) oddNodeRowE
    (oddGroup (oddTileRow 316))
    (tileInput angular oddGroup (oddTileRow 316) (oddTileL 316) (oddTileIdx 316)) ∧
    tileCheck angular (oddTileL 316) (oddTileW 316)
      (oddGroup (oddTileRow 316)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 316)))
      oddTile316 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `317` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile317 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 317) (oddTileD 317) (oddTileW 317) oddNodeRowE
    (oddGroup (oddTileRow 317))
    (tileInput angular oddGroup (oddTileRow 317) (oddTileL 317) (oddTileIdx 317)))

/-- Tile `317` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile317_cert : oddTile317 =
    tileCert gNode (oddTileS 317) (oddTileD 317) (oddTileW 317) oddNodeRowE
    (oddGroup (oddTileRow 317))
    (tileInput angular oddGroup (oddTileRow 317) (oddTileL 317) (oddTileIdx 317)) ∧
    tileCheck angular (oddTileL 317) (oddTileW 317)
      (oddGroup (oddTileRow 317)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 317)))
      oddTile317 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `318` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile318 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 318) (oddTileD 318) (oddTileW 318) oddNodeRowE
    (oddGroup (oddTileRow 318))
    (tileInput angular oddGroup (oddTileRow 318) (oddTileL 318) (oddTileIdx 318)))

/-- Tile `318` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile318_cert : oddTile318 =
    tileCert gNode (oddTileS 318) (oddTileD 318) (oddTileW 318) oddNodeRowE
    (oddGroup (oddTileRow 318))
    (tileInput angular oddGroup (oddTileRow 318) (oddTileL 318) (oddTileIdx 318)) ∧
    tileCheck angular (oddTileL 318) (oddTileW 318)
      (oddGroup (oddTileRow 318)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 318)))
      oddTile318 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
