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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part17
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 234 to 241 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile234_cert` to `oddTile241_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `234` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile234 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 234) (oddTileD 234) (oddTileW 234) oddNodeRowE
    (oddGroup (oddTileRow 234))
    (tileInput angular oddGroup (oddTileRow 234) (oddTileL 234) (oddTileIdx 234)))

/-- Tile `234` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile234_cert : oddTile234 =
    tileCert gNode (oddTileS 234) (oddTileD 234) (oddTileW 234) oddNodeRowE
    (oddGroup (oddTileRow 234))
    (tileInput angular oddGroup (oddTileRow 234) (oddTileL 234) (oddTileIdx 234)) ∧
    tileCheck angular (oddTileL 234) (oddTileW 234)
      (oddGroup (oddTileRow 234)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 234)))
      oddTile234 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `235` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile235 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 235) (oddTileD 235) (oddTileW 235) oddNodeRowE
    (oddGroup (oddTileRow 235))
    (tileInput angular oddGroup (oddTileRow 235) (oddTileL 235) (oddTileIdx 235)))

/-- Tile `235` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile235_cert : oddTile235 =
    tileCert gNode (oddTileS 235) (oddTileD 235) (oddTileW 235) oddNodeRowE
    (oddGroup (oddTileRow 235))
    (tileInput angular oddGroup (oddTileRow 235) (oddTileL 235) (oddTileIdx 235)) ∧
    tileCheck angular (oddTileL 235) (oddTileW 235)
      (oddGroup (oddTileRow 235)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 235)))
      oddTile235 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `236` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile236 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 236) (oddTileD 236) (oddTileW 236) oddNodeRowE
    (oddGroup (oddTileRow 236))
    (tileInput angular oddGroup (oddTileRow 236) (oddTileL 236) (oddTileIdx 236)))

/-- Tile `236` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile236_cert : oddTile236 =
    tileCert gNode (oddTileS 236) (oddTileD 236) (oddTileW 236) oddNodeRowE
    (oddGroup (oddTileRow 236))
    (tileInput angular oddGroup (oddTileRow 236) (oddTileL 236) (oddTileIdx 236)) ∧
    tileCheck angular (oddTileL 236) (oddTileW 236)
      (oddGroup (oddTileRow 236)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 236)))
      oddTile236 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `237` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile237 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 237) (oddTileD 237) (oddTileW 237) oddNodeRowE
    (oddGroup (oddTileRow 237))
    (tileInput angular oddGroup (oddTileRow 237) (oddTileL 237) (oddTileIdx 237)))

/-- Tile `237` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile237_cert : oddTile237 =
    tileCert gNode (oddTileS 237) (oddTileD 237) (oddTileW 237) oddNodeRowE
    (oddGroup (oddTileRow 237))
    (tileInput angular oddGroup (oddTileRow 237) (oddTileL 237) (oddTileIdx 237)) ∧
    tileCheck angular (oddTileL 237) (oddTileW 237)
      (oddGroup (oddTileRow 237)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 237)))
      oddTile237 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `238` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile238 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 238) (oddTileD 238) (oddTileW 238) oddNodeRowE
    (oddGroup (oddTileRow 238))
    (tileInput angular oddGroup (oddTileRow 238) (oddTileL 238) (oddTileIdx 238)))

/-- Tile `238` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile238_cert : oddTile238 =
    tileCert gNode (oddTileS 238) (oddTileD 238) (oddTileW 238) oddNodeRowE
    (oddGroup (oddTileRow 238))
    (tileInput angular oddGroup (oddTileRow 238) (oddTileL 238) (oddTileIdx 238)) ∧
    tileCheck angular (oddTileL 238) (oddTileW 238)
      (oddGroup (oddTileRow 238)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 238)))
      oddTile238 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `239` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile239 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 239) (oddTileD 239) (oddTileW 239) oddNodeRowE
    (oddGroup (oddTileRow 239))
    (tileInput angular oddGroup (oddTileRow 239) (oddTileL 239) (oddTileIdx 239)))

/-- Tile `239` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile239_cert : oddTile239 =
    tileCert gNode (oddTileS 239) (oddTileD 239) (oddTileW 239) oddNodeRowE
    (oddGroup (oddTileRow 239))
    (tileInput angular oddGroup (oddTileRow 239) (oddTileL 239) (oddTileIdx 239)) ∧
    tileCheck angular (oddTileL 239) (oddTileW 239)
      (oddGroup (oddTileRow 239)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 239)))
      oddTile239 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `240` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile240 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 240) (oddTileD 240) (oddTileW 240) oddNodeRowE
    (oddGroup (oddTileRow 240))
    (tileInput angular oddGroup (oddTileRow 240) (oddTileL 240) (oddTileIdx 240)))

/-- Tile `240` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile240_cert : oddTile240 =
    tileCert gNode (oddTileS 240) (oddTileD 240) (oddTileW 240) oddNodeRowE
    (oddGroup (oddTileRow 240))
    (tileInput angular oddGroup (oddTileRow 240) (oddTileL 240) (oddTileIdx 240)) ∧
    tileCheck angular (oddTileL 240) (oddTileW 240)
      (oddGroup (oddTileRow 240)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 240)))
      oddTile240 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `241` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile241 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 241) (oddTileD 241) (oddTileW 241) oddNodeRowE
    (oddGroup (oddTileRow 241))
    (tileInput angular oddGroup (oddTileRow 241) (oddTileL 241) (oddTileIdx 241)))

/-- Tile `241` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile241_cert : oddTile241 =
    tileCert gNode (oddTileS 241) (oddTileD 241) (oddTileW 241) oddNodeRowE
    (oddGroup (oddTileRow 241))
    (tileInput angular oddGroup (oddTileRow 241) (oddTileL 241) (oddTileIdx 241)) ∧
    tileCheck angular (oddTileL 241) (oddTileW 241)
      (oddGroup (oddTileRow 241)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 241)))
      oddTile241 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
