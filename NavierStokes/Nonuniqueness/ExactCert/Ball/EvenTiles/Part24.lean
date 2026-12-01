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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part21
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 269 to 279 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile269_cert` to `evenTile279_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `269` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile269 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 269) (evenTileD 269) (evenTileW 269) evenNodeRowE
    (evenGroup (evenTileRow 269))
    (tileInput angular evenGroup (evenTileRow 269) (evenTileL 269) (evenTileIdx 269)))

/-- Tile `269` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile269_cert : evenTile269 =
    tileCert gNode (evenTileS 269) (evenTileD 269) (evenTileW 269) evenNodeRowE
    (evenGroup (evenTileRow 269))
    (tileInput angular evenGroup (evenTileRow 269) (evenTileL 269) (evenTileIdx 269)) ∧
    tileCheck angular (evenTileL 269) (evenTileW 269)
      (evenGroup (evenTileRow 269)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 269)))
      evenTile269 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `270` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile270 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 270) (evenTileD 270) (evenTileW 270) evenNodeRowE
    (evenGroup (evenTileRow 270))
    (tileInput angular evenGroup (evenTileRow 270) (evenTileL 270) (evenTileIdx 270)))

/-- Tile `270` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile270_cert : evenTile270 =
    tileCert gNode (evenTileS 270) (evenTileD 270) (evenTileW 270) evenNodeRowE
    (evenGroup (evenTileRow 270))
    (tileInput angular evenGroup (evenTileRow 270) (evenTileL 270) (evenTileIdx 270)) ∧
    tileCheck angular (evenTileL 270) (evenTileW 270)
      (evenGroup (evenTileRow 270)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 270)))
      evenTile270 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `271` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile271 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 271) (evenTileD 271) (evenTileW 271) evenNodeRowE
    (evenGroup (evenTileRow 271))
    (tileInput angular evenGroup (evenTileRow 271) (evenTileL 271) (evenTileIdx 271)))

/-- Tile `271` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile271_cert : evenTile271 =
    tileCert gNode (evenTileS 271) (evenTileD 271) (evenTileW 271) evenNodeRowE
    (evenGroup (evenTileRow 271))
    (tileInput angular evenGroup (evenTileRow 271) (evenTileL 271) (evenTileIdx 271)) ∧
    tileCheck angular (evenTileL 271) (evenTileW 271)
      (evenGroup (evenTileRow 271)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 271)))
      evenTile271 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `272` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile272 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 272) (evenTileD 272) (evenTileW 272) evenNodeRowE
    (evenGroup (evenTileRow 272))
    (tileInput angular evenGroup (evenTileRow 272) (evenTileL 272) (evenTileIdx 272)))

/-- Tile `272` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile272_cert : evenTile272 =
    tileCert gNode (evenTileS 272) (evenTileD 272) (evenTileW 272) evenNodeRowE
    (evenGroup (evenTileRow 272))
    (tileInput angular evenGroup (evenTileRow 272) (evenTileL 272) (evenTileIdx 272)) ∧
    tileCheck angular (evenTileL 272) (evenTileW 272)
      (evenGroup (evenTileRow 272)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 272)))
      evenTile272 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `273` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile273 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 273) (evenTileD 273) (evenTileW 273) evenNodeRowE
    (evenGroup (evenTileRow 273))
    (tileInput angular evenGroup (evenTileRow 273) (evenTileL 273) (evenTileIdx 273)))

/-- Tile `273` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile273_cert : evenTile273 =
    tileCert gNode (evenTileS 273) (evenTileD 273) (evenTileW 273) evenNodeRowE
    (evenGroup (evenTileRow 273))
    (tileInput angular evenGroup (evenTileRow 273) (evenTileL 273) (evenTileIdx 273)) ∧
    tileCheck angular (evenTileL 273) (evenTileW 273)
      (evenGroup (evenTileRow 273)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 273)))
      evenTile273 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `274` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile274 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 274) (evenTileD 274) (evenTileW 274) evenNodeRowE
    (evenGroup (evenTileRow 274))
    (tileInput angular evenGroup (evenTileRow 274) (evenTileL 274) (evenTileIdx 274)))

/-- Tile `274` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile274_cert : evenTile274 =
    tileCert gNode (evenTileS 274) (evenTileD 274) (evenTileW 274) evenNodeRowE
    (evenGroup (evenTileRow 274))
    (tileInput angular evenGroup (evenTileRow 274) (evenTileL 274) (evenTileIdx 274)) ∧
    tileCheck angular (evenTileL 274) (evenTileW 274)
      (evenGroup (evenTileRow 274)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 274)))
      evenTile274 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `275` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile275 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 275) (evenTileD 275) (evenTileW 275) evenNodeRowE
    (evenGroup (evenTileRow 275))
    (tileInput angular evenGroup (evenTileRow 275) (evenTileL 275) (evenTileIdx 275)))

/-- Tile `275` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile275_cert : evenTile275 =
    tileCert gNode (evenTileS 275) (evenTileD 275) (evenTileW 275) evenNodeRowE
    (evenGroup (evenTileRow 275))
    (tileInput angular evenGroup (evenTileRow 275) (evenTileL 275) (evenTileIdx 275)) ∧
    tileCheck angular (evenTileL 275) (evenTileW 275)
      (evenGroup (evenTileRow 275)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 275)))
      evenTile275 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `276` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile276 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 276) (evenTileD 276) (evenTileW 276) evenNodeRowE
    (evenGroup (evenTileRow 276))
    (tileInput angular evenGroup (evenTileRow 276) (evenTileL 276) (evenTileIdx 276)))

/-- Tile `276` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile276_cert : evenTile276 =
    tileCert gNode (evenTileS 276) (evenTileD 276) (evenTileW 276) evenNodeRowE
    (evenGroup (evenTileRow 276))
    (tileInput angular evenGroup (evenTileRow 276) (evenTileL 276) (evenTileIdx 276)) ∧
    tileCheck angular (evenTileL 276) (evenTileW 276)
      (evenGroup (evenTileRow 276)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 276)))
      evenTile276 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `277` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile277 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 277) (evenTileD 277) (evenTileW 277) evenNodeRowE
    (evenGroup (evenTileRow 277))
    (tileInput angular evenGroup (evenTileRow 277) (evenTileL 277) (evenTileIdx 277)))

/-- Tile `277` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile277_cert : evenTile277 =
    tileCert gNode (evenTileS 277) (evenTileD 277) (evenTileW 277) evenNodeRowE
    (evenGroup (evenTileRow 277))
    (tileInput angular evenGroup (evenTileRow 277) (evenTileL 277) (evenTileIdx 277)) ∧
    tileCheck angular (evenTileL 277) (evenTileW 277)
      (evenGroup (evenTileRow 277)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 277)))
      evenTile277 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `278` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile278 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 278) (evenTileD 278) (evenTileW 278) evenNodeRowE
    (evenGroup (evenTileRow 278))
    (tileInput angular evenGroup (evenTileRow 278) (evenTileL 278) (evenTileIdx 278)))

/-- Tile `278` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile278_cert : evenTile278 =
    tileCert gNode (evenTileS 278) (evenTileD 278) (evenTileW 278) evenNodeRowE
    (evenGroup (evenTileRow 278))
    (tileInput angular evenGroup (evenTileRow 278) (evenTileL 278) (evenTileIdx 278)) ∧
    tileCheck angular (evenTileL 278) (evenTileW 278)
      (evenGroup (evenTileRow 278)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 278)))
      evenTile278 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `279` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile279 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 279) (evenTileD 279) (evenTileW 279) evenNodeRowE
    (evenGroup (evenTileRow 279))
    (tileInput angular evenGroup (evenTileRow 279) (evenTileL 279) (evenTileIdx 279)))

/-- Tile `279` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile279_cert : evenTile279 =
    tileCert gNode (evenTileS 279) (evenTileD 279) (evenTileW 279) evenNodeRowE
    (evenGroup (evenTileRow 279))
    (tileInput angular evenGroup (evenTileRow 279) (evenTileL 279) (evenTileIdx 279)) ∧
    tileCheck angular (evenTileL 279) (evenTileW 279)
      (evenGroup (evenTileRow 279)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 279)))
      evenTile279 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
