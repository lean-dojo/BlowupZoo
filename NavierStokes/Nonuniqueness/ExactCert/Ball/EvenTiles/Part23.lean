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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part20
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 260 to 268 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile260_cert` to `evenTile268_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `260` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile260 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 260) (evenTileD 260) (evenTileW 260) evenNodeRowE
    (evenGroup (evenTileRow 260))
    (tileInput angular evenGroup (evenTileRow 260) (evenTileL 260) (evenTileIdx 260)))

/-- Tile `260` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile260_cert : evenTile260 =
    tileCert gNode (evenTileS 260) (evenTileD 260) (evenTileW 260) evenNodeRowE
    (evenGroup (evenTileRow 260))
    (tileInput angular evenGroup (evenTileRow 260) (evenTileL 260) (evenTileIdx 260)) ∧
    tileCheck angular (evenTileL 260) (evenTileW 260)
      (evenGroup (evenTileRow 260)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 260)))
      evenTile260 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `261` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile261 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 261) (evenTileD 261) (evenTileW 261) evenNodeRowE
    (evenGroup (evenTileRow 261))
    (tileInput angular evenGroup (evenTileRow 261) (evenTileL 261) (evenTileIdx 261)))

/-- Tile `261` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile261_cert : evenTile261 =
    tileCert gNode (evenTileS 261) (evenTileD 261) (evenTileW 261) evenNodeRowE
    (evenGroup (evenTileRow 261))
    (tileInput angular evenGroup (evenTileRow 261) (evenTileL 261) (evenTileIdx 261)) ∧
    tileCheck angular (evenTileL 261) (evenTileW 261)
      (evenGroup (evenTileRow 261)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 261)))
      evenTile261 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `262` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile262 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 262) (evenTileD 262) (evenTileW 262) evenNodeRowE
    (evenGroup (evenTileRow 262))
    (tileInput angular evenGroup (evenTileRow 262) (evenTileL 262) (evenTileIdx 262)))

/-- Tile `262` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile262_cert : evenTile262 =
    tileCert gNode (evenTileS 262) (evenTileD 262) (evenTileW 262) evenNodeRowE
    (evenGroup (evenTileRow 262))
    (tileInput angular evenGroup (evenTileRow 262) (evenTileL 262) (evenTileIdx 262)) ∧
    tileCheck angular (evenTileL 262) (evenTileW 262)
      (evenGroup (evenTileRow 262)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 262)))
      evenTile262 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `263` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile263 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 263) (evenTileD 263) (evenTileW 263) evenNodeRowE
    (evenGroup (evenTileRow 263))
    (tileInput angular evenGroup (evenTileRow 263) (evenTileL 263) (evenTileIdx 263)))

/-- Tile `263` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile263_cert : evenTile263 =
    tileCert gNode (evenTileS 263) (evenTileD 263) (evenTileW 263) evenNodeRowE
    (evenGroup (evenTileRow 263))
    (tileInput angular evenGroup (evenTileRow 263) (evenTileL 263) (evenTileIdx 263)) ∧
    tileCheck angular (evenTileL 263) (evenTileW 263)
      (evenGroup (evenTileRow 263)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 263)))
      evenTile263 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `264` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile264 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 264) (evenTileD 264) (evenTileW 264) evenNodeRowE
    (evenGroup (evenTileRow 264))
    (tileInput angular evenGroup (evenTileRow 264) (evenTileL 264) (evenTileIdx 264)))

/-- Tile `264` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile264_cert : evenTile264 =
    tileCert gNode (evenTileS 264) (evenTileD 264) (evenTileW 264) evenNodeRowE
    (evenGroup (evenTileRow 264))
    (tileInput angular evenGroup (evenTileRow 264) (evenTileL 264) (evenTileIdx 264)) ∧
    tileCheck angular (evenTileL 264) (evenTileW 264)
      (evenGroup (evenTileRow 264)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 264)))
      evenTile264 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `265` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile265 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 265) (evenTileD 265) (evenTileW 265) evenNodeRowE
    (evenGroup (evenTileRow 265))
    (tileInput angular evenGroup (evenTileRow 265) (evenTileL 265) (evenTileIdx 265)))

/-- Tile `265` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile265_cert : evenTile265 =
    tileCert gNode (evenTileS 265) (evenTileD 265) (evenTileW 265) evenNodeRowE
    (evenGroup (evenTileRow 265))
    (tileInput angular evenGroup (evenTileRow 265) (evenTileL 265) (evenTileIdx 265)) ∧
    tileCheck angular (evenTileL 265) (evenTileW 265)
      (evenGroup (evenTileRow 265)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 265)))
      evenTile265 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `266` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile266 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 266) (evenTileD 266) (evenTileW 266) evenNodeRowE
    (evenGroup (evenTileRow 266))
    (tileInput angular evenGroup (evenTileRow 266) (evenTileL 266) (evenTileIdx 266)))

/-- Tile `266` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile266_cert : evenTile266 =
    tileCert gNode (evenTileS 266) (evenTileD 266) (evenTileW 266) evenNodeRowE
    (evenGroup (evenTileRow 266))
    (tileInput angular evenGroup (evenTileRow 266) (evenTileL 266) (evenTileIdx 266)) ∧
    tileCheck angular (evenTileL 266) (evenTileW 266)
      (evenGroup (evenTileRow 266)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 266)))
      evenTile266 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `267` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile267 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 267) (evenTileD 267) (evenTileW 267) evenNodeRowE
    (evenGroup (evenTileRow 267))
    (tileInput angular evenGroup (evenTileRow 267) (evenTileL 267) (evenTileIdx 267)))

/-- Tile `267` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile267_cert : evenTile267 =
    tileCert gNode (evenTileS 267) (evenTileD 267) (evenTileW 267) evenNodeRowE
    (evenGroup (evenTileRow 267))
    (tileInput angular evenGroup (evenTileRow 267) (evenTileL 267) (evenTileIdx 267)) ∧
    tileCheck angular (evenTileL 267) (evenTileW 267)
      (evenGroup (evenTileRow 267)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 267)))
      evenTile267 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `268` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile268 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 268) (evenTileD 268) (evenTileW 268) evenNodeRowE
    (evenGroup (evenTileRow 268))
    (tileInput angular evenGroup (evenTileRow 268) (evenTileL 268) (evenTileIdx 268)))

/-- Tile `268` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile268_cert : evenTile268 =
    tileCert gNode (evenTileS 268) (evenTileD 268) (evenTileW 268) evenNodeRowE
    (evenGroup (evenTileRow 268))
    (tileInput angular evenGroup (evenTileRow 268) (evenTileL 268) (evenTileIdx 268)) ∧
    tileCheck angular (evenTileL 268) (evenTileW 268)
      (evenGroup (evenTileRow 268)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 268)))
      evenTile268 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
