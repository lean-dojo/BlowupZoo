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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part17
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 234 to 240 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile234_cert` to `evenTile240_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `234` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile234 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 234) (evenTileD 234) (evenTileW 234) evenNodeRowE
    (evenGroup (evenTileRow 234))
    (tileInput angular evenGroup (evenTileRow 234) (evenTileL 234) (evenTileIdx 234)))

/-- Tile `234` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile234_cert : evenTile234 =
    tileCert gNode (evenTileS 234) (evenTileD 234) (evenTileW 234) evenNodeRowE
    (evenGroup (evenTileRow 234))
    (tileInput angular evenGroup (evenTileRow 234) (evenTileL 234) (evenTileIdx 234)) ∧
    tileCheck angular (evenTileL 234) (evenTileW 234)
      (evenGroup (evenTileRow 234)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 234)))
      evenTile234 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `235` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile235 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 235) (evenTileD 235) (evenTileW 235) evenNodeRowE
    (evenGroup (evenTileRow 235))
    (tileInput angular evenGroup (evenTileRow 235) (evenTileL 235) (evenTileIdx 235)))

/-- Tile `235` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile235_cert : evenTile235 =
    tileCert gNode (evenTileS 235) (evenTileD 235) (evenTileW 235) evenNodeRowE
    (evenGroup (evenTileRow 235))
    (tileInput angular evenGroup (evenTileRow 235) (evenTileL 235) (evenTileIdx 235)) ∧
    tileCheck angular (evenTileL 235) (evenTileW 235)
      (evenGroup (evenTileRow 235)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 235)))
      evenTile235 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `236` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile236 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 236) (evenTileD 236) (evenTileW 236) evenNodeRowE
    (evenGroup (evenTileRow 236))
    (tileInput angular evenGroup (evenTileRow 236) (evenTileL 236) (evenTileIdx 236)))

/-- Tile `236` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile236_cert : evenTile236 =
    tileCert gNode (evenTileS 236) (evenTileD 236) (evenTileW 236) evenNodeRowE
    (evenGroup (evenTileRow 236))
    (tileInput angular evenGroup (evenTileRow 236) (evenTileL 236) (evenTileIdx 236)) ∧
    tileCheck angular (evenTileL 236) (evenTileW 236)
      (evenGroup (evenTileRow 236)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 236)))
      evenTile236 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `237` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile237 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 237) (evenTileD 237) (evenTileW 237) evenNodeRowE
    (evenGroup (evenTileRow 237))
    (tileInput angular evenGroup (evenTileRow 237) (evenTileL 237) (evenTileIdx 237)))

/-- Tile `237` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile237_cert : evenTile237 =
    tileCert gNode (evenTileS 237) (evenTileD 237) (evenTileW 237) evenNodeRowE
    (evenGroup (evenTileRow 237))
    (tileInput angular evenGroup (evenTileRow 237) (evenTileL 237) (evenTileIdx 237)) ∧
    tileCheck angular (evenTileL 237) (evenTileW 237)
      (evenGroup (evenTileRow 237)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 237)))
      evenTile237 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `238` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile238 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 238) (evenTileD 238) (evenTileW 238) evenNodeRowE
    (evenGroup (evenTileRow 238))
    (tileInput angular evenGroup (evenTileRow 238) (evenTileL 238) (evenTileIdx 238)))

/-- Tile `238` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile238_cert : evenTile238 =
    tileCert gNode (evenTileS 238) (evenTileD 238) (evenTileW 238) evenNodeRowE
    (evenGroup (evenTileRow 238))
    (tileInput angular evenGroup (evenTileRow 238) (evenTileL 238) (evenTileIdx 238)) ∧
    tileCheck angular (evenTileL 238) (evenTileW 238)
      (evenGroup (evenTileRow 238)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 238)))
      evenTile238 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `239` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile239 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 239) (evenTileD 239) (evenTileW 239) evenNodeRowE
    (evenGroup (evenTileRow 239))
    (tileInput angular evenGroup (evenTileRow 239) (evenTileL 239) (evenTileIdx 239)))

/-- Tile `239` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile239_cert : evenTile239 =
    tileCert gNode (evenTileS 239) (evenTileD 239) (evenTileW 239) evenNodeRowE
    (evenGroup (evenTileRow 239))
    (tileInput angular evenGroup (evenTileRow 239) (evenTileL 239) (evenTileIdx 239)) ∧
    tileCheck angular (evenTileL 239) (evenTileW 239)
      (evenGroup (evenTileRow 239)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 239)))
      evenTile239 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `240` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile240 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 240) (evenTileD 240) (evenTileW 240) evenNodeRowE
    (evenGroup (evenTileRow 240))
    (tileInput angular evenGroup (evenTileRow 240) (evenTileL 240) (evenTileIdx 240)))

/-- Tile `240` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile240_cert : evenTile240 =
    tileCert gNode (evenTileS 240) (evenTileD 240) (evenTileW 240) evenNodeRowE
    (evenGroup (evenTileRow 240))
    (tileInput angular evenGroup (evenTileRow 240) (evenTileL 240) (evenTileIdx 240)) ∧
    tileCheck angular (evenTileL 240) (evenTileW 240)
      (evenGroup (evenTileRow 240)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 240)))
      evenTile240 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
