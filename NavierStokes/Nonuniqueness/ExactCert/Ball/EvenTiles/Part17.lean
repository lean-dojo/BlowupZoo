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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part14
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 211 to 217 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile211_cert` to `evenTile217_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `211` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile211 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 211) (evenTileD 211) (evenTileW 211) evenNodeRowE
    (evenGroup (evenTileRow 211))
    (tileInput angular evenGroup (evenTileRow 211) (evenTileL 211) (evenTileIdx 211)))

/-- Tile `211` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile211_cert : evenTile211 =
    tileCert gNode (evenTileS 211) (evenTileD 211) (evenTileW 211) evenNodeRowE
    (evenGroup (evenTileRow 211))
    (tileInput angular evenGroup (evenTileRow 211) (evenTileL 211) (evenTileIdx 211)) ∧
    tileCheck angular (evenTileL 211) (evenTileW 211)
      (evenGroup (evenTileRow 211)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 211)))
      evenTile211 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `212` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile212 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 212) (evenTileD 212) (evenTileW 212) evenNodeRowE
    (evenGroup (evenTileRow 212))
    (tileInput angular evenGroup (evenTileRow 212) (evenTileL 212) (evenTileIdx 212)))

/-- Tile `212` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile212_cert : evenTile212 =
    tileCert gNode (evenTileS 212) (evenTileD 212) (evenTileW 212) evenNodeRowE
    (evenGroup (evenTileRow 212))
    (tileInput angular evenGroup (evenTileRow 212) (evenTileL 212) (evenTileIdx 212)) ∧
    tileCheck angular (evenTileL 212) (evenTileW 212)
      (evenGroup (evenTileRow 212)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 212)))
      evenTile212 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `213` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile213 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 213) (evenTileD 213) (evenTileW 213) evenNodeRowE
    (evenGroup (evenTileRow 213))
    (tileInput angular evenGroup (evenTileRow 213) (evenTileL 213) (evenTileIdx 213)))

/-- Tile `213` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile213_cert : evenTile213 =
    tileCert gNode (evenTileS 213) (evenTileD 213) (evenTileW 213) evenNodeRowE
    (evenGroup (evenTileRow 213))
    (tileInput angular evenGroup (evenTileRow 213) (evenTileL 213) (evenTileIdx 213)) ∧
    tileCheck angular (evenTileL 213) (evenTileW 213)
      (evenGroup (evenTileRow 213)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 213)))
      evenTile213 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `214` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile214 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 214) (evenTileD 214) (evenTileW 214) evenNodeRowE
    (evenGroup (evenTileRow 214))
    (tileInput angular evenGroup (evenTileRow 214) (evenTileL 214) (evenTileIdx 214)))

/-- Tile `214` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile214_cert : evenTile214 =
    tileCert gNode (evenTileS 214) (evenTileD 214) (evenTileW 214) evenNodeRowE
    (evenGroup (evenTileRow 214))
    (tileInput angular evenGroup (evenTileRow 214) (evenTileL 214) (evenTileIdx 214)) ∧
    tileCheck angular (evenTileL 214) (evenTileW 214)
      (evenGroup (evenTileRow 214)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 214)))
      evenTile214 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `215` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile215 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 215) (evenTileD 215) (evenTileW 215) evenNodeRowE
    (evenGroup (evenTileRow 215))
    (tileInput angular evenGroup (evenTileRow 215) (evenTileL 215) (evenTileIdx 215)))

/-- Tile `215` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile215_cert : evenTile215 =
    tileCert gNode (evenTileS 215) (evenTileD 215) (evenTileW 215) evenNodeRowE
    (evenGroup (evenTileRow 215))
    (tileInput angular evenGroup (evenTileRow 215) (evenTileL 215) (evenTileIdx 215)) ∧
    tileCheck angular (evenTileL 215) (evenTileW 215)
      (evenGroup (evenTileRow 215)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 215)))
      evenTile215 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `216` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile216 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 216) (evenTileD 216) (evenTileW 216) evenNodeRowE
    (evenGroup (evenTileRow 216))
    (tileInput angular evenGroup (evenTileRow 216) (evenTileL 216) (evenTileIdx 216)))

/-- Tile `216` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile216_cert : evenTile216 =
    tileCert gNode (evenTileS 216) (evenTileD 216) (evenTileW 216) evenNodeRowE
    (evenGroup (evenTileRow 216))
    (tileInput angular evenGroup (evenTileRow 216) (evenTileL 216) (evenTileIdx 216)) ∧
    tileCheck angular (evenTileL 216) (evenTileW 216)
      (evenGroup (evenTileRow 216)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 216)))
      evenTile216 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `217` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile217 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 217) (evenTileD 217) (evenTileW 217) evenNodeRowE
    (evenGroup (evenTileRow 217))
    (tileInput angular evenGroup (evenTileRow 217) (evenTileL 217) (evenTileIdx 217)))

/-- Tile `217` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile217_cert : evenTile217 =
    tileCert gNode (evenTileS 217) (evenTileD 217) (evenTileW 217) evenNodeRowE
    (evenGroup (evenTileRow 217))
    (tileInput angular evenGroup (evenTileRow 217) (evenTileL 217) (evenTileIdx 217)) ∧
    tileCheck angular (evenTileL 217) (evenTileW 217)
      (evenGroup (evenTileRow 217)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 217)))
      evenTile217 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
