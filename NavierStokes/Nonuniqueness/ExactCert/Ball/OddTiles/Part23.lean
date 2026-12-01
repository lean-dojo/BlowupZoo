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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part20
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 260 to 268 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile260_cert` to `oddTile268_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `260` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile260 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 260) (oddTileD 260) (oddTileW 260) oddNodeRowE
    (oddGroup (oddTileRow 260))
    (tileInput angular oddGroup (oddTileRow 260) (oddTileL 260) (oddTileIdx 260)))

/-- Tile `260` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile260_cert : oddTile260 =
    tileCert gNode (oddTileS 260) (oddTileD 260) (oddTileW 260) oddNodeRowE
    (oddGroup (oddTileRow 260))
    (tileInput angular oddGroup (oddTileRow 260) (oddTileL 260) (oddTileIdx 260)) ∧
    tileCheck angular (oddTileL 260) (oddTileW 260)
      (oddGroup (oddTileRow 260)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 260)))
      oddTile260 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `261` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile261 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 261) (oddTileD 261) (oddTileW 261) oddNodeRowE
    (oddGroup (oddTileRow 261))
    (tileInput angular oddGroup (oddTileRow 261) (oddTileL 261) (oddTileIdx 261)))

/-- Tile `261` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile261_cert : oddTile261 =
    tileCert gNode (oddTileS 261) (oddTileD 261) (oddTileW 261) oddNodeRowE
    (oddGroup (oddTileRow 261))
    (tileInput angular oddGroup (oddTileRow 261) (oddTileL 261) (oddTileIdx 261)) ∧
    tileCheck angular (oddTileL 261) (oddTileW 261)
      (oddGroup (oddTileRow 261)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 261)))
      oddTile261 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `262` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile262 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 262) (oddTileD 262) (oddTileW 262) oddNodeRowE
    (oddGroup (oddTileRow 262))
    (tileInput angular oddGroup (oddTileRow 262) (oddTileL 262) (oddTileIdx 262)))

/-- Tile `262` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile262_cert : oddTile262 =
    tileCert gNode (oddTileS 262) (oddTileD 262) (oddTileW 262) oddNodeRowE
    (oddGroup (oddTileRow 262))
    (tileInput angular oddGroup (oddTileRow 262) (oddTileL 262) (oddTileIdx 262)) ∧
    tileCheck angular (oddTileL 262) (oddTileW 262)
      (oddGroup (oddTileRow 262)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 262)))
      oddTile262 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `263` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile263 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 263) (oddTileD 263) (oddTileW 263) oddNodeRowE
    (oddGroup (oddTileRow 263))
    (tileInput angular oddGroup (oddTileRow 263) (oddTileL 263) (oddTileIdx 263)))

/-- Tile `263` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile263_cert : oddTile263 =
    tileCert gNode (oddTileS 263) (oddTileD 263) (oddTileW 263) oddNodeRowE
    (oddGroup (oddTileRow 263))
    (tileInput angular oddGroup (oddTileRow 263) (oddTileL 263) (oddTileIdx 263)) ∧
    tileCheck angular (oddTileL 263) (oddTileW 263)
      (oddGroup (oddTileRow 263)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 263)))
      oddTile263 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `264` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile264 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 264) (oddTileD 264) (oddTileW 264) oddNodeRowE
    (oddGroup (oddTileRow 264))
    (tileInput angular oddGroup (oddTileRow 264) (oddTileL 264) (oddTileIdx 264)))

/-- Tile `264` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile264_cert : oddTile264 =
    tileCert gNode (oddTileS 264) (oddTileD 264) (oddTileW 264) oddNodeRowE
    (oddGroup (oddTileRow 264))
    (tileInput angular oddGroup (oddTileRow 264) (oddTileL 264) (oddTileIdx 264)) ∧
    tileCheck angular (oddTileL 264) (oddTileW 264)
      (oddGroup (oddTileRow 264)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 264)))
      oddTile264 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `265` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile265 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 265) (oddTileD 265) (oddTileW 265) oddNodeRowE
    (oddGroup (oddTileRow 265))
    (tileInput angular oddGroup (oddTileRow 265) (oddTileL 265) (oddTileIdx 265)))

/-- Tile `265` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile265_cert : oddTile265 =
    tileCert gNode (oddTileS 265) (oddTileD 265) (oddTileW 265) oddNodeRowE
    (oddGroup (oddTileRow 265))
    (tileInput angular oddGroup (oddTileRow 265) (oddTileL 265) (oddTileIdx 265)) ∧
    tileCheck angular (oddTileL 265) (oddTileW 265)
      (oddGroup (oddTileRow 265)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 265)))
      oddTile265 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `266` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile266 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 266) (oddTileD 266) (oddTileW 266) oddNodeRowE
    (oddGroup (oddTileRow 266))
    (tileInput angular oddGroup (oddTileRow 266) (oddTileL 266) (oddTileIdx 266)))

/-- Tile `266` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile266_cert : oddTile266 =
    tileCert gNode (oddTileS 266) (oddTileD 266) (oddTileW 266) oddNodeRowE
    (oddGroup (oddTileRow 266))
    (tileInput angular oddGroup (oddTileRow 266) (oddTileL 266) (oddTileIdx 266)) ∧
    tileCheck angular (oddTileL 266) (oddTileW 266)
      (oddGroup (oddTileRow 266)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 266)))
      oddTile266 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `267` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile267 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 267) (oddTileD 267) (oddTileW 267) oddNodeRowE
    (oddGroup (oddTileRow 267))
    (tileInput angular oddGroup (oddTileRow 267) (oddTileL 267) (oddTileIdx 267)))

/-- Tile `267` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile267_cert : oddTile267 =
    tileCert gNode (oddTileS 267) (oddTileD 267) (oddTileW 267) oddNodeRowE
    (oddGroup (oddTileRow 267))
    (tileInput angular oddGroup (oddTileRow 267) (oddTileL 267) (oddTileIdx 267)) ∧
    tileCheck angular (oddTileL 267) (oddTileW 267)
      (oddGroup (oddTileRow 267)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 267)))
      oddTile267 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `268` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile268 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 268) (oddTileD 268) (oddTileW 268) oddNodeRowE
    (oddGroup (oddTileRow 268))
    (tileInput angular oddGroup (oddTileRow 268) (oddTileL 268) (oddTileIdx 268)))

/-- Tile `268` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile268_cert : oddTile268 =
    tileCert gNode (oddTileS 268) (oddTileD 268) (oddTileW 268) oddNodeRowE
    (oddGroup (oddTileRow 268))
    (tileInput angular oddGroup (oddTileRow 268) (oddTileL 268) (oddTileIdx 268)) ∧
    tileCheck angular (oddTileL 268) (oddTileW 268)
      (oddGroup (oddTileRow 268)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 268)))
      oddTile268 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
