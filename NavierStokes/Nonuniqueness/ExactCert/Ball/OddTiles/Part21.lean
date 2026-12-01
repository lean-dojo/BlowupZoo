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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part18
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 242 to 250 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile242_cert` to `oddTile250_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `242` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile242 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 242) (oddTileD 242) (oddTileW 242) oddNodeRowE
    (oddGroup (oddTileRow 242))
    (tileInput angular oddGroup (oddTileRow 242) (oddTileL 242) (oddTileIdx 242)))

/-- Tile `242` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile242_cert : oddTile242 =
    tileCert gNode (oddTileS 242) (oddTileD 242) (oddTileW 242) oddNodeRowE
    (oddGroup (oddTileRow 242))
    (tileInput angular oddGroup (oddTileRow 242) (oddTileL 242) (oddTileIdx 242)) ∧
    tileCheck angular (oddTileL 242) (oddTileW 242)
      (oddGroup (oddTileRow 242)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 242)))
      oddTile242 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `243` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile243 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 243) (oddTileD 243) (oddTileW 243) oddNodeRowE
    (oddGroup (oddTileRow 243))
    (tileInput angular oddGroup (oddTileRow 243) (oddTileL 243) (oddTileIdx 243)))

/-- Tile `243` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile243_cert : oddTile243 =
    tileCert gNode (oddTileS 243) (oddTileD 243) (oddTileW 243) oddNodeRowE
    (oddGroup (oddTileRow 243))
    (tileInput angular oddGroup (oddTileRow 243) (oddTileL 243) (oddTileIdx 243)) ∧
    tileCheck angular (oddTileL 243) (oddTileW 243)
      (oddGroup (oddTileRow 243)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 243)))
      oddTile243 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `244` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile244 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 244) (oddTileD 244) (oddTileW 244) oddNodeRowE
    (oddGroup (oddTileRow 244))
    (tileInput angular oddGroup (oddTileRow 244) (oddTileL 244) (oddTileIdx 244)))

/-- Tile `244` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile244_cert : oddTile244 =
    tileCert gNode (oddTileS 244) (oddTileD 244) (oddTileW 244) oddNodeRowE
    (oddGroup (oddTileRow 244))
    (tileInput angular oddGroup (oddTileRow 244) (oddTileL 244) (oddTileIdx 244)) ∧
    tileCheck angular (oddTileL 244) (oddTileW 244)
      (oddGroup (oddTileRow 244)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 244)))
      oddTile244 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `245` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile245 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 245) (oddTileD 245) (oddTileW 245) oddNodeRowE
    (oddGroup (oddTileRow 245))
    (tileInput angular oddGroup (oddTileRow 245) (oddTileL 245) (oddTileIdx 245)))

/-- Tile `245` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile245_cert : oddTile245 =
    tileCert gNode (oddTileS 245) (oddTileD 245) (oddTileW 245) oddNodeRowE
    (oddGroup (oddTileRow 245))
    (tileInput angular oddGroup (oddTileRow 245) (oddTileL 245) (oddTileIdx 245)) ∧
    tileCheck angular (oddTileL 245) (oddTileW 245)
      (oddGroup (oddTileRow 245)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 245)))
      oddTile245 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `246` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile246 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 246) (oddTileD 246) (oddTileW 246) oddNodeRowE
    (oddGroup (oddTileRow 246))
    (tileInput angular oddGroup (oddTileRow 246) (oddTileL 246) (oddTileIdx 246)))

/-- Tile `246` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile246_cert : oddTile246 =
    tileCert gNode (oddTileS 246) (oddTileD 246) (oddTileW 246) oddNodeRowE
    (oddGroup (oddTileRow 246))
    (tileInput angular oddGroup (oddTileRow 246) (oddTileL 246) (oddTileIdx 246)) ∧
    tileCheck angular (oddTileL 246) (oddTileW 246)
      (oddGroup (oddTileRow 246)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 246)))
      oddTile246 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `247` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile247 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 247) (oddTileD 247) (oddTileW 247) oddNodeRowE
    (oddGroup (oddTileRow 247))
    (tileInput angular oddGroup (oddTileRow 247) (oddTileL 247) (oddTileIdx 247)))

/-- Tile `247` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile247_cert : oddTile247 =
    tileCert gNode (oddTileS 247) (oddTileD 247) (oddTileW 247) oddNodeRowE
    (oddGroup (oddTileRow 247))
    (tileInput angular oddGroup (oddTileRow 247) (oddTileL 247) (oddTileIdx 247)) ∧
    tileCheck angular (oddTileL 247) (oddTileW 247)
      (oddGroup (oddTileRow 247)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 247)))
      oddTile247 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `248` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile248 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 248) (oddTileD 248) (oddTileW 248) oddNodeRowE
    (oddGroup (oddTileRow 248))
    (tileInput angular oddGroup (oddTileRow 248) (oddTileL 248) (oddTileIdx 248)))

/-- Tile `248` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile248_cert : oddTile248 =
    tileCert gNode (oddTileS 248) (oddTileD 248) (oddTileW 248) oddNodeRowE
    (oddGroup (oddTileRow 248))
    (tileInput angular oddGroup (oddTileRow 248) (oddTileL 248) (oddTileIdx 248)) ∧
    tileCheck angular (oddTileL 248) (oddTileW 248)
      (oddGroup (oddTileRow 248)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 248)))
      oddTile248 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `249` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile249 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 249) (oddTileD 249) (oddTileW 249) oddNodeRowE
    (oddGroup (oddTileRow 249))
    (tileInput angular oddGroup (oddTileRow 249) (oddTileL 249) (oddTileIdx 249)))

/-- Tile `249` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile249_cert : oddTile249 =
    tileCert gNode (oddTileS 249) (oddTileD 249) (oddTileW 249) oddNodeRowE
    (oddGroup (oddTileRow 249))
    (tileInput angular oddGroup (oddTileRow 249) (oddTileL 249) (oddTileIdx 249)) ∧
    tileCheck angular (oddTileL 249) (oddTileW 249)
      (oddGroup (oddTileRow 249)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 249)))
      oddTile249 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `250` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile250 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 250) (oddTileD 250) (oddTileW 250) oddNodeRowE
    (oddGroup (oddTileRow 250))
    (tileInput angular oddGroup (oddTileRow 250) (oddTileL 250) (oddTileIdx 250)))

/-- Tile `250` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile250_cert : oddTile250 =
    tileCert gNode (oddTileS 250) (oddTileD 250) (oddTileW 250) oddNodeRowE
    (oddGroup (oddTileRow 250))
    (tileInput angular oddGroup (oddTileRow 250) (oddTileL 250) (oddTileIdx 250)) ∧
    tileCheck angular (oddTileL 250) (oddTileW 250)
      (oddGroup (oddTileRow 250)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 250)))
      oddTile250 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
