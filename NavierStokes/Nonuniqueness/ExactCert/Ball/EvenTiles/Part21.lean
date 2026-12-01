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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part18
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 241 to 249 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile241_cert` to `evenTile249_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `241` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile241 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 241) (evenTileD 241) (evenTileW 241) evenNodeRowE
    (evenGroup (evenTileRow 241))
    (tileInput angular evenGroup (evenTileRow 241) (evenTileL 241) (evenTileIdx 241)))

/-- Tile `241` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile241_cert : evenTile241 =
    tileCert gNode (evenTileS 241) (evenTileD 241) (evenTileW 241) evenNodeRowE
    (evenGroup (evenTileRow 241))
    (tileInput angular evenGroup (evenTileRow 241) (evenTileL 241) (evenTileIdx 241)) ∧
    tileCheck angular (evenTileL 241) (evenTileW 241)
      (evenGroup (evenTileRow 241)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 241)))
      evenTile241 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `242` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile242 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 242) (evenTileD 242) (evenTileW 242) evenNodeRowE
    (evenGroup (evenTileRow 242))
    (tileInput angular evenGroup (evenTileRow 242) (evenTileL 242) (evenTileIdx 242)))

/-- Tile `242` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile242_cert : evenTile242 =
    tileCert gNode (evenTileS 242) (evenTileD 242) (evenTileW 242) evenNodeRowE
    (evenGroup (evenTileRow 242))
    (tileInput angular evenGroup (evenTileRow 242) (evenTileL 242) (evenTileIdx 242)) ∧
    tileCheck angular (evenTileL 242) (evenTileW 242)
      (evenGroup (evenTileRow 242)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 242)))
      evenTile242 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `243` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile243 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 243) (evenTileD 243) (evenTileW 243) evenNodeRowE
    (evenGroup (evenTileRow 243))
    (tileInput angular evenGroup (evenTileRow 243) (evenTileL 243) (evenTileIdx 243)))

/-- Tile `243` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile243_cert : evenTile243 =
    tileCert gNode (evenTileS 243) (evenTileD 243) (evenTileW 243) evenNodeRowE
    (evenGroup (evenTileRow 243))
    (tileInput angular evenGroup (evenTileRow 243) (evenTileL 243) (evenTileIdx 243)) ∧
    tileCheck angular (evenTileL 243) (evenTileW 243)
      (evenGroup (evenTileRow 243)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 243)))
      evenTile243 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `244` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile244 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 244) (evenTileD 244) (evenTileW 244) evenNodeRowE
    (evenGroup (evenTileRow 244))
    (tileInput angular evenGroup (evenTileRow 244) (evenTileL 244) (evenTileIdx 244)))

/-- Tile `244` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile244_cert : evenTile244 =
    tileCert gNode (evenTileS 244) (evenTileD 244) (evenTileW 244) evenNodeRowE
    (evenGroup (evenTileRow 244))
    (tileInput angular evenGroup (evenTileRow 244) (evenTileL 244) (evenTileIdx 244)) ∧
    tileCheck angular (evenTileL 244) (evenTileW 244)
      (evenGroup (evenTileRow 244)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 244)))
      evenTile244 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `245` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile245 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 245) (evenTileD 245) (evenTileW 245) evenNodeRowE
    (evenGroup (evenTileRow 245))
    (tileInput angular evenGroup (evenTileRow 245) (evenTileL 245) (evenTileIdx 245)))

/-- Tile `245` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile245_cert : evenTile245 =
    tileCert gNode (evenTileS 245) (evenTileD 245) (evenTileW 245) evenNodeRowE
    (evenGroup (evenTileRow 245))
    (tileInput angular evenGroup (evenTileRow 245) (evenTileL 245) (evenTileIdx 245)) ∧
    tileCheck angular (evenTileL 245) (evenTileW 245)
      (evenGroup (evenTileRow 245)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 245)))
      evenTile245 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `246` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile246 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 246) (evenTileD 246) (evenTileW 246) evenNodeRowE
    (evenGroup (evenTileRow 246))
    (tileInput angular evenGroup (evenTileRow 246) (evenTileL 246) (evenTileIdx 246)))

/-- Tile `246` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile246_cert : evenTile246 =
    tileCert gNode (evenTileS 246) (evenTileD 246) (evenTileW 246) evenNodeRowE
    (evenGroup (evenTileRow 246))
    (tileInput angular evenGroup (evenTileRow 246) (evenTileL 246) (evenTileIdx 246)) ∧
    tileCheck angular (evenTileL 246) (evenTileW 246)
      (evenGroup (evenTileRow 246)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 246)))
      evenTile246 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `247` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile247 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 247) (evenTileD 247) (evenTileW 247) evenNodeRowE
    (evenGroup (evenTileRow 247))
    (tileInput angular evenGroup (evenTileRow 247) (evenTileL 247) (evenTileIdx 247)))

/-- Tile `247` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile247_cert : evenTile247 =
    tileCert gNode (evenTileS 247) (evenTileD 247) (evenTileW 247) evenNodeRowE
    (evenGroup (evenTileRow 247))
    (tileInput angular evenGroup (evenTileRow 247) (evenTileL 247) (evenTileIdx 247)) ∧
    tileCheck angular (evenTileL 247) (evenTileW 247)
      (evenGroup (evenTileRow 247)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 247)))
      evenTile247 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `248` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile248 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 248) (evenTileD 248) (evenTileW 248) evenNodeRowE
    (evenGroup (evenTileRow 248))
    (tileInput angular evenGroup (evenTileRow 248) (evenTileL 248) (evenTileIdx 248)))

/-- Tile `248` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile248_cert : evenTile248 =
    tileCert gNode (evenTileS 248) (evenTileD 248) (evenTileW 248) evenNodeRowE
    (evenGroup (evenTileRow 248))
    (tileInput angular evenGroup (evenTileRow 248) (evenTileL 248) (evenTileIdx 248)) ∧
    tileCheck angular (evenTileL 248) (evenTileW 248)
      (evenGroup (evenTileRow 248)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 248)))
      evenTile248 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `249` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile249 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 249) (evenTileD 249) (evenTileW 249) evenNodeRowE
    (evenGroup (evenTileRow 249))
    (tileInput angular evenGroup (evenTileRow 249) (evenTileL 249) (evenTileIdx 249)))

/-- Tile `249` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile249_cert : evenTile249 =
    tileCert gNode (evenTileS 249) (evenTileD 249) (evenTileW 249) evenNodeRowE
    (evenGroup (evenTileRow 249))
    (tileInput angular evenGroup (evenTileRow 249) (evenTileL 249) (evenTileIdx 249)) ∧
    tileCheck angular (evenTileL 249) (evenTileW 249)
      (evenGroup (evenTileRow 249)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 249)))
      evenTile249 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
