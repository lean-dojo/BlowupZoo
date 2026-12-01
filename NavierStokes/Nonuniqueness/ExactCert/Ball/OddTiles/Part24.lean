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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part21
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 269 to 279 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile269_cert` to `oddTile279_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `269` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile269 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 269) (oddTileD 269) (oddTileW 269) oddNodeRowE
    (oddGroup (oddTileRow 269))
    (tileInput angular oddGroup (oddTileRow 269) (oddTileL 269) (oddTileIdx 269)))

/-- Tile `269` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile269_cert : oddTile269 =
    tileCert gNode (oddTileS 269) (oddTileD 269) (oddTileW 269) oddNodeRowE
    (oddGroup (oddTileRow 269))
    (tileInput angular oddGroup (oddTileRow 269) (oddTileL 269) (oddTileIdx 269)) ∧
    tileCheck angular (oddTileL 269) (oddTileW 269)
      (oddGroup (oddTileRow 269)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 269)))
      oddTile269 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `270` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile270 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 270) (oddTileD 270) (oddTileW 270) oddNodeRowE
    (oddGroup (oddTileRow 270))
    (tileInput angular oddGroup (oddTileRow 270) (oddTileL 270) (oddTileIdx 270)))

/-- Tile `270` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile270_cert : oddTile270 =
    tileCert gNode (oddTileS 270) (oddTileD 270) (oddTileW 270) oddNodeRowE
    (oddGroup (oddTileRow 270))
    (tileInput angular oddGroup (oddTileRow 270) (oddTileL 270) (oddTileIdx 270)) ∧
    tileCheck angular (oddTileL 270) (oddTileW 270)
      (oddGroup (oddTileRow 270)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 270)))
      oddTile270 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `271` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile271 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 271) (oddTileD 271) (oddTileW 271) oddNodeRowE
    (oddGroup (oddTileRow 271))
    (tileInput angular oddGroup (oddTileRow 271) (oddTileL 271) (oddTileIdx 271)))

/-- Tile `271` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile271_cert : oddTile271 =
    tileCert gNode (oddTileS 271) (oddTileD 271) (oddTileW 271) oddNodeRowE
    (oddGroup (oddTileRow 271))
    (tileInput angular oddGroup (oddTileRow 271) (oddTileL 271) (oddTileIdx 271)) ∧
    tileCheck angular (oddTileL 271) (oddTileW 271)
      (oddGroup (oddTileRow 271)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 271)))
      oddTile271 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `272` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile272 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 272) (oddTileD 272) (oddTileW 272) oddNodeRowE
    (oddGroup (oddTileRow 272))
    (tileInput angular oddGroup (oddTileRow 272) (oddTileL 272) (oddTileIdx 272)))

/-- Tile `272` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile272_cert : oddTile272 =
    tileCert gNode (oddTileS 272) (oddTileD 272) (oddTileW 272) oddNodeRowE
    (oddGroup (oddTileRow 272))
    (tileInput angular oddGroup (oddTileRow 272) (oddTileL 272) (oddTileIdx 272)) ∧
    tileCheck angular (oddTileL 272) (oddTileW 272)
      (oddGroup (oddTileRow 272)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 272)))
      oddTile272 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `273` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile273 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 273) (oddTileD 273) (oddTileW 273) oddNodeRowE
    (oddGroup (oddTileRow 273))
    (tileInput angular oddGroup (oddTileRow 273) (oddTileL 273) (oddTileIdx 273)))

/-- Tile `273` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile273_cert : oddTile273 =
    tileCert gNode (oddTileS 273) (oddTileD 273) (oddTileW 273) oddNodeRowE
    (oddGroup (oddTileRow 273))
    (tileInput angular oddGroup (oddTileRow 273) (oddTileL 273) (oddTileIdx 273)) ∧
    tileCheck angular (oddTileL 273) (oddTileW 273)
      (oddGroup (oddTileRow 273)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 273)))
      oddTile273 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `274` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile274 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 274) (oddTileD 274) (oddTileW 274) oddNodeRowE
    (oddGroup (oddTileRow 274))
    (tileInput angular oddGroup (oddTileRow 274) (oddTileL 274) (oddTileIdx 274)))

/-- Tile `274` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile274_cert : oddTile274 =
    tileCert gNode (oddTileS 274) (oddTileD 274) (oddTileW 274) oddNodeRowE
    (oddGroup (oddTileRow 274))
    (tileInput angular oddGroup (oddTileRow 274) (oddTileL 274) (oddTileIdx 274)) ∧
    tileCheck angular (oddTileL 274) (oddTileW 274)
      (oddGroup (oddTileRow 274)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 274)))
      oddTile274 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `275` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile275 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 275) (oddTileD 275) (oddTileW 275) oddNodeRowE
    (oddGroup (oddTileRow 275))
    (tileInput angular oddGroup (oddTileRow 275) (oddTileL 275) (oddTileIdx 275)))

/-- Tile `275` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile275_cert : oddTile275 =
    tileCert gNode (oddTileS 275) (oddTileD 275) (oddTileW 275) oddNodeRowE
    (oddGroup (oddTileRow 275))
    (tileInput angular oddGroup (oddTileRow 275) (oddTileL 275) (oddTileIdx 275)) ∧
    tileCheck angular (oddTileL 275) (oddTileW 275)
      (oddGroup (oddTileRow 275)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 275)))
      oddTile275 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `276` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile276 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 276) (oddTileD 276) (oddTileW 276) oddNodeRowE
    (oddGroup (oddTileRow 276))
    (tileInput angular oddGroup (oddTileRow 276) (oddTileL 276) (oddTileIdx 276)))

/-- Tile `276` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile276_cert : oddTile276 =
    tileCert gNode (oddTileS 276) (oddTileD 276) (oddTileW 276) oddNodeRowE
    (oddGroup (oddTileRow 276))
    (tileInput angular oddGroup (oddTileRow 276) (oddTileL 276) (oddTileIdx 276)) ∧
    tileCheck angular (oddTileL 276) (oddTileW 276)
      (oddGroup (oddTileRow 276)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 276)))
      oddTile276 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `277` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile277 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 277) (oddTileD 277) (oddTileW 277) oddNodeRowE
    (oddGroup (oddTileRow 277))
    (tileInput angular oddGroup (oddTileRow 277) (oddTileL 277) (oddTileIdx 277)))

/-- Tile `277` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile277_cert : oddTile277 =
    tileCert gNode (oddTileS 277) (oddTileD 277) (oddTileW 277) oddNodeRowE
    (oddGroup (oddTileRow 277))
    (tileInput angular oddGroup (oddTileRow 277) (oddTileL 277) (oddTileIdx 277)) ∧
    tileCheck angular (oddTileL 277) (oddTileW 277)
      (oddGroup (oddTileRow 277)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 277)))
      oddTile277 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `278` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile278 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 278) (oddTileD 278) (oddTileW 278) oddNodeRowE
    (oddGroup (oddTileRow 278))
    (tileInput angular oddGroup (oddTileRow 278) (oddTileL 278) (oddTileIdx 278)))

/-- Tile `278` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile278_cert : oddTile278 =
    tileCert gNode (oddTileS 278) (oddTileD 278) (oddTileW 278) oddNodeRowE
    (oddGroup (oddTileRow 278))
    (tileInput angular oddGroup (oddTileRow 278) (oddTileL 278) (oddTileIdx 278)) ∧
    tileCheck angular (oddTileL 278) (oddTileW 278)
      (oddGroup (oddTileRow 278)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 278)))
      oddTile278 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `279` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile279 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 279) (oddTileD 279) (oddTileW 279) oddNodeRowE
    (oddGroup (oddTileRow 279))
    (tileInput angular oddGroup (oddTileRow 279) (oddTileL 279) (oddTileIdx 279)))

/-- Tile `279` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile279_cert : oddTile279 =
    tileCert gNode (oddTileS 279) (oddTileD 279) (oddTileW 279) oddNodeRowE
    (oddGroup (oddTileRow 279))
    (tileInput angular oddGroup (oddTileRow 279) (oddTileL 279) (oddTileIdx 279)) ∧
    tileCheck angular (oddTileL 279) (oddTileW 279)
      (oddGroup (oddTileRow 279)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 279)))
      oddTile279 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
