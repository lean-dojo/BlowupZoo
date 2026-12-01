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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part24
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 307 to 318 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile307_cert` to `evenTile318_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `307` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile307 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 307) (evenTileD 307) (evenTileW 307) evenNodeRowE
    (evenGroup (evenTileRow 307))
    (tileInput angular evenGroup (evenTileRow 307) (evenTileL 307) (evenTileIdx 307)))

/-- Tile `307` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile307_cert : evenTile307 =
    tileCert gNode (evenTileS 307) (evenTileD 307) (evenTileW 307) evenNodeRowE
    (evenGroup (evenTileRow 307))
    (tileInput angular evenGroup (evenTileRow 307) (evenTileL 307) (evenTileIdx 307)) ∧
    tileCheck angular (evenTileL 307) (evenTileW 307)
      (evenGroup (evenTileRow 307)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 307)))
      evenTile307 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `308` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile308 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 308) (evenTileD 308) (evenTileW 308) evenNodeRowE
    (evenGroup (evenTileRow 308))
    (tileInput angular evenGroup (evenTileRow 308) (evenTileL 308) (evenTileIdx 308)))

/-- Tile `308` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile308_cert : evenTile308 =
    tileCert gNode (evenTileS 308) (evenTileD 308) (evenTileW 308) evenNodeRowE
    (evenGroup (evenTileRow 308))
    (tileInput angular evenGroup (evenTileRow 308) (evenTileL 308) (evenTileIdx 308)) ∧
    tileCheck angular (evenTileL 308) (evenTileW 308)
      (evenGroup (evenTileRow 308)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 308)))
      evenTile308 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `309` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile309 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 309) (evenTileD 309) (evenTileW 309) evenNodeRowE
    (evenGroup (evenTileRow 309))
    (tileInput angular evenGroup (evenTileRow 309) (evenTileL 309) (evenTileIdx 309)))

/-- Tile `309` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile309_cert : evenTile309 =
    tileCert gNode (evenTileS 309) (evenTileD 309) (evenTileW 309) evenNodeRowE
    (evenGroup (evenTileRow 309))
    (tileInput angular evenGroup (evenTileRow 309) (evenTileL 309) (evenTileIdx 309)) ∧
    tileCheck angular (evenTileL 309) (evenTileW 309)
      (evenGroup (evenTileRow 309)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 309)))
      evenTile309 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `310` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile310 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 310) (evenTileD 310) (evenTileW 310) evenNodeRowE
    (evenGroup (evenTileRow 310))
    (tileInput angular evenGroup (evenTileRow 310) (evenTileL 310) (evenTileIdx 310)))

/-- Tile `310` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile310_cert : evenTile310 =
    tileCert gNode (evenTileS 310) (evenTileD 310) (evenTileW 310) evenNodeRowE
    (evenGroup (evenTileRow 310))
    (tileInput angular evenGroup (evenTileRow 310) (evenTileL 310) (evenTileIdx 310)) ∧
    tileCheck angular (evenTileL 310) (evenTileW 310)
      (evenGroup (evenTileRow 310)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 310)))
      evenTile310 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `311` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile311 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 311) (evenTileD 311) (evenTileW 311) evenNodeRowE
    (evenGroup (evenTileRow 311))
    (tileInput angular evenGroup (evenTileRow 311) (evenTileL 311) (evenTileIdx 311)))

/-- Tile `311` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile311_cert : evenTile311 =
    tileCert gNode (evenTileS 311) (evenTileD 311) (evenTileW 311) evenNodeRowE
    (evenGroup (evenTileRow 311))
    (tileInput angular evenGroup (evenTileRow 311) (evenTileL 311) (evenTileIdx 311)) ∧
    tileCheck angular (evenTileL 311) (evenTileW 311)
      (evenGroup (evenTileRow 311)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 311)))
      evenTile311 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `312` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile312 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 312) (evenTileD 312) (evenTileW 312) evenNodeRowE
    (evenGroup (evenTileRow 312))
    (tileInput angular evenGroup (evenTileRow 312) (evenTileL 312) (evenTileIdx 312)))

/-- Tile `312` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile312_cert : evenTile312 =
    tileCert gNode (evenTileS 312) (evenTileD 312) (evenTileW 312) evenNodeRowE
    (evenGroup (evenTileRow 312))
    (tileInput angular evenGroup (evenTileRow 312) (evenTileL 312) (evenTileIdx 312)) ∧
    tileCheck angular (evenTileL 312) (evenTileW 312)
      (evenGroup (evenTileRow 312)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 312)))
      evenTile312 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `313` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile313 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 313) (evenTileD 313) (evenTileW 313) evenNodeRowE
    (evenGroup (evenTileRow 313))
    (tileInput angular evenGroup (evenTileRow 313) (evenTileL 313) (evenTileIdx 313)))

/-- Tile `313` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile313_cert : evenTile313 =
    tileCert gNode (evenTileS 313) (evenTileD 313) (evenTileW 313) evenNodeRowE
    (evenGroup (evenTileRow 313))
    (tileInput angular evenGroup (evenTileRow 313) (evenTileL 313) (evenTileIdx 313)) ∧
    tileCheck angular (evenTileL 313) (evenTileW 313)
      (evenGroup (evenTileRow 313)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 313)))
      evenTile313 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `314` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile314 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 314) (evenTileD 314) (evenTileW 314) evenNodeRowE
    (evenGroup (evenTileRow 314))
    (tileInput angular evenGroup (evenTileRow 314) (evenTileL 314) (evenTileIdx 314)))

/-- Tile `314` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile314_cert : evenTile314 =
    tileCert gNode (evenTileS 314) (evenTileD 314) (evenTileW 314) evenNodeRowE
    (evenGroup (evenTileRow 314))
    (tileInput angular evenGroup (evenTileRow 314) (evenTileL 314) (evenTileIdx 314)) ∧
    tileCheck angular (evenTileL 314) (evenTileW 314)
      (evenGroup (evenTileRow 314)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 314)))
      evenTile314 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `315` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile315 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 315) (evenTileD 315) (evenTileW 315) evenNodeRowE
    (evenGroup (evenTileRow 315))
    (tileInput angular evenGroup (evenTileRow 315) (evenTileL 315) (evenTileIdx 315)))

/-- Tile `315` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile315_cert : evenTile315 =
    tileCert gNode (evenTileS 315) (evenTileD 315) (evenTileW 315) evenNodeRowE
    (evenGroup (evenTileRow 315))
    (tileInput angular evenGroup (evenTileRow 315) (evenTileL 315) (evenTileIdx 315)) ∧
    tileCheck angular (evenTileL 315) (evenTileW 315)
      (evenGroup (evenTileRow 315)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 315)))
      evenTile315 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `316` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile316 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 316) (evenTileD 316) (evenTileW 316) evenNodeRowE
    (evenGroup (evenTileRow 316))
    (tileInput angular evenGroup (evenTileRow 316) (evenTileL 316) (evenTileIdx 316)))

/-- Tile `316` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile316_cert : evenTile316 =
    tileCert gNode (evenTileS 316) (evenTileD 316) (evenTileW 316) evenNodeRowE
    (evenGroup (evenTileRow 316))
    (tileInput angular evenGroup (evenTileRow 316) (evenTileL 316) (evenTileIdx 316)) ∧
    tileCheck angular (evenTileL 316) (evenTileW 316)
      (evenGroup (evenTileRow 316)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 316)))
      evenTile316 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `317` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile317 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 317) (evenTileD 317) (evenTileW 317) evenNodeRowE
    (evenGroup (evenTileRow 317))
    (tileInput angular evenGroup (evenTileRow 317) (evenTileL 317) (evenTileIdx 317)))

/-- Tile `317` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile317_cert : evenTile317 =
    tileCert gNode (evenTileS 317) (evenTileD 317) (evenTileW 317) evenNodeRowE
    (evenGroup (evenTileRow 317))
    (tileInput angular evenGroup (evenTileRow 317) (evenTileL 317) (evenTileIdx 317)) ∧
    tileCheck angular (evenTileL 317) (evenTileW 317)
      (evenGroup (evenTileRow 317)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 317)))
      evenTile317 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `318` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile318 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 318) (evenTileD 318) (evenTileW 318) evenNodeRowE
    (evenGroup (evenTileRow 318))
    (tileInput angular evenGroup (evenTileRow 318) (evenTileL 318) (evenTileIdx 318)))

/-- Tile `318` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile318_cert : evenTile318 =
    tileCert gNode (evenTileS 318) (evenTileD 318) (evenTileW 318) evenNodeRowE
    (evenGroup (evenTileRow 318))
    (tileInput angular evenGroup (evenTileRow 318) (evenTileL 318) (evenTileIdx 318)) ∧
    tileCheck angular (evenTileL 318) (evenTileW 318)
      (evenGroup (evenTileRow 318)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 318)))
      evenTile318 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
