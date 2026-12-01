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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part14
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 212 to 218 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile212_cert` to `oddTile218_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `212` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile212 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 212) (oddTileD 212) (oddTileW 212) oddNodeRowE
    (oddGroup (oddTileRow 212))
    (tileInput angular oddGroup (oddTileRow 212) (oddTileL 212) (oddTileIdx 212)))

/-- Tile `212` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile212_cert : oddTile212 =
    tileCert gNode (oddTileS 212) (oddTileD 212) (oddTileW 212) oddNodeRowE
    (oddGroup (oddTileRow 212))
    (tileInput angular oddGroup (oddTileRow 212) (oddTileL 212) (oddTileIdx 212)) ∧
    tileCheck angular (oddTileL 212) (oddTileW 212)
      (oddGroup (oddTileRow 212)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 212)))
      oddTile212 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `213` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile213 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 213) (oddTileD 213) (oddTileW 213) oddNodeRowE
    (oddGroup (oddTileRow 213))
    (tileInput angular oddGroup (oddTileRow 213) (oddTileL 213) (oddTileIdx 213)))

/-- Tile `213` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile213_cert : oddTile213 =
    tileCert gNode (oddTileS 213) (oddTileD 213) (oddTileW 213) oddNodeRowE
    (oddGroup (oddTileRow 213))
    (tileInput angular oddGroup (oddTileRow 213) (oddTileL 213) (oddTileIdx 213)) ∧
    tileCheck angular (oddTileL 213) (oddTileW 213)
      (oddGroup (oddTileRow 213)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 213)))
      oddTile213 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `214` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile214 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 214) (oddTileD 214) (oddTileW 214) oddNodeRowE
    (oddGroup (oddTileRow 214))
    (tileInput angular oddGroup (oddTileRow 214) (oddTileL 214) (oddTileIdx 214)))

/-- Tile `214` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile214_cert : oddTile214 =
    tileCert gNode (oddTileS 214) (oddTileD 214) (oddTileW 214) oddNodeRowE
    (oddGroup (oddTileRow 214))
    (tileInput angular oddGroup (oddTileRow 214) (oddTileL 214) (oddTileIdx 214)) ∧
    tileCheck angular (oddTileL 214) (oddTileW 214)
      (oddGroup (oddTileRow 214)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 214)))
      oddTile214 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `215` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile215 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 215) (oddTileD 215) (oddTileW 215) oddNodeRowE
    (oddGroup (oddTileRow 215))
    (tileInput angular oddGroup (oddTileRow 215) (oddTileL 215) (oddTileIdx 215)))

/-- Tile `215` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile215_cert : oddTile215 =
    tileCert gNode (oddTileS 215) (oddTileD 215) (oddTileW 215) oddNodeRowE
    (oddGroup (oddTileRow 215))
    (tileInput angular oddGroup (oddTileRow 215) (oddTileL 215) (oddTileIdx 215)) ∧
    tileCheck angular (oddTileL 215) (oddTileW 215)
      (oddGroup (oddTileRow 215)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 215)))
      oddTile215 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `216` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile216 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 216) (oddTileD 216) (oddTileW 216) oddNodeRowE
    (oddGroup (oddTileRow 216))
    (tileInput angular oddGroup (oddTileRow 216) (oddTileL 216) (oddTileIdx 216)))

/-- Tile `216` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile216_cert : oddTile216 =
    tileCert gNode (oddTileS 216) (oddTileD 216) (oddTileW 216) oddNodeRowE
    (oddGroup (oddTileRow 216))
    (tileInput angular oddGroup (oddTileRow 216) (oddTileL 216) (oddTileIdx 216)) ∧
    tileCheck angular (oddTileL 216) (oddTileW 216)
      (oddGroup (oddTileRow 216)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 216)))
      oddTile216 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `217` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile217 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 217) (oddTileD 217) (oddTileW 217) oddNodeRowE
    (oddGroup (oddTileRow 217))
    (tileInput angular oddGroup (oddTileRow 217) (oddTileL 217) (oddTileIdx 217)))

/-- Tile `217` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile217_cert : oddTile217 =
    tileCert gNode (oddTileS 217) (oddTileD 217) (oddTileW 217) oddNodeRowE
    (oddGroup (oddTileRow 217))
    (tileInput angular oddGroup (oddTileRow 217) (oddTileL 217) (oddTileIdx 217)) ∧
    tileCheck angular (oddTileL 217) (oddTileW 217)
      (oddGroup (oddTileRow 217)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 217)))
      oddTile217 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `218` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile218 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 218) (oddTileD 218) (oddTileW 218) oddNodeRowE
    (oddGroup (oddTileRow 218))
    (tileInput angular oddGroup (oddTileRow 218) (oddTileL 218) (oddTileIdx 218)))

/-- Tile `218` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile218_cert : oddTile218 =
    tileCert gNode (oddTileS 218) (oddTileD 218) (oddTileW 218) oddNodeRowE
    (oddGroup (oddTileRow 218))
    (tileInput angular oddGroup (oddTileRow 218) (oddTileL 218) (oddTileIdx 218)) ∧
    tileCheck angular (oddTileL 218) (oddTileW 218)
      (oddGroup (oddTileRow 218)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 218)))
      oddTile218 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
