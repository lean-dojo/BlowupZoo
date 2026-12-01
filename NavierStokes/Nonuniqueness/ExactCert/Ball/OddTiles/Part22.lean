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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part19
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 251 to 259 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile251_cert` to `oddTile259_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `251` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile251 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 251) (oddTileD 251) (oddTileW 251) oddNodeRowE
    (oddGroup (oddTileRow 251))
    (tileInput angular oddGroup (oddTileRow 251) (oddTileL 251) (oddTileIdx 251)))

/-- Tile `251` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile251_cert : oddTile251 =
    tileCert gNode (oddTileS 251) (oddTileD 251) (oddTileW 251) oddNodeRowE
    (oddGroup (oddTileRow 251))
    (tileInput angular oddGroup (oddTileRow 251) (oddTileL 251) (oddTileIdx 251)) ∧
    tileCheck angular (oddTileL 251) (oddTileW 251)
      (oddGroup (oddTileRow 251)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 251)))
      oddTile251 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `252` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile252 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 252) (oddTileD 252) (oddTileW 252) oddNodeRowE
    (oddGroup (oddTileRow 252))
    (tileInput angular oddGroup (oddTileRow 252) (oddTileL 252) (oddTileIdx 252)))

/-- Tile `252` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile252_cert : oddTile252 =
    tileCert gNode (oddTileS 252) (oddTileD 252) (oddTileW 252) oddNodeRowE
    (oddGroup (oddTileRow 252))
    (tileInput angular oddGroup (oddTileRow 252) (oddTileL 252) (oddTileIdx 252)) ∧
    tileCheck angular (oddTileL 252) (oddTileW 252)
      (oddGroup (oddTileRow 252)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 252)))
      oddTile252 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `253` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile253 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 253) (oddTileD 253) (oddTileW 253) oddNodeRowE
    (oddGroup (oddTileRow 253))
    (tileInput angular oddGroup (oddTileRow 253) (oddTileL 253) (oddTileIdx 253)))

/-- Tile `253` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile253_cert : oddTile253 =
    tileCert gNode (oddTileS 253) (oddTileD 253) (oddTileW 253) oddNodeRowE
    (oddGroup (oddTileRow 253))
    (tileInput angular oddGroup (oddTileRow 253) (oddTileL 253) (oddTileIdx 253)) ∧
    tileCheck angular (oddTileL 253) (oddTileW 253)
      (oddGroup (oddTileRow 253)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 253)))
      oddTile253 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `254` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile254 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 254) (oddTileD 254) (oddTileW 254) oddNodeRowE
    (oddGroup (oddTileRow 254))
    (tileInput angular oddGroup (oddTileRow 254) (oddTileL 254) (oddTileIdx 254)))

/-- Tile `254` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile254_cert : oddTile254 =
    tileCert gNode (oddTileS 254) (oddTileD 254) (oddTileW 254) oddNodeRowE
    (oddGroup (oddTileRow 254))
    (tileInput angular oddGroup (oddTileRow 254) (oddTileL 254) (oddTileIdx 254)) ∧
    tileCheck angular (oddTileL 254) (oddTileW 254)
      (oddGroup (oddTileRow 254)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 254)))
      oddTile254 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `255` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile255 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 255) (oddTileD 255) (oddTileW 255) oddNodeRowE
    (oddGroup (oddTileRow 255))
    (tileInput angular oddGroup (oddTileRow 255) (oddTileL 255) (oddTileIdx 255)))

/-- Tile `255` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile255_cert : oddTile255 =
    tileCert gNode (oddTileS 255) (oddTileD 255) (oddTileW 255) oddNodeRowE
    (oddGroup (oddTileRow 255))
    (tileInput angular oddGroup (oddTileRow 255) (oddTileL 255) (oddTileIdx 255)) ∧
    tileCheck angular (oddTileL 255) (oddTileW 255)
      (oddGroup (oddTileRow 255)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 255)))
      oddTile255 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `256` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile256 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 256) (oddTileD 256) (oddTileW 256) oddNodeRowE
    (oddGroup (oddTileRow 256))
    (tileInput angular oddGroup (oddTileRow 256) (oddTileL 256) (oddTileIdx 256)))

/-- Tile `256` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile256_cert : oddTile256 =
    tileCert gNode (oddTileS 256) (oddTileD 256) (oddTileW 256) oddNodeRowE
    (oddGroup (oddTileRow 256))
    (tileInput angular oddGroup (oddTileRow 256) (oddTileL 256) (oddTileIdx 256)) ∧
    tileCheck angular (oddTileL 256) (oddTileW 256)
      (oddGroup (oddTileRow 256)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 256)))
      oddTile256 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `257` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile257 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 257) (oddTileD 257) (oddTileW 257) oddNodeRowE
    (oddGroup (oddTileRow 257))
    (tileInput angular oddGroup (oddTileRow 257) (oddTileL 257) (oddTileIdx 257)))

/-- Tile `257` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile257_cert : oddTile257 =
    tileCert gNode (oddTileS 257) (oddTileD 257) (oddTileW 257) oddNodeRowE
    (oddGroup (oddTileRow 257))
    (tileInput angular oddGroup (oddTileRow 257) (oddTileL 257) (oddTileIdx 257)) ∧
    tileCheck angular (oddTileL 257) (oddTileW 257)
      (oddGroup (oddTileRow 257)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 257)))
      oddTile257 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `258` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile258 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 258) (oddTileD 258) (oddTileW 258) oddNodeRowE
    (oddGroup (oddTileRow 258))
    (tileInput angular oddGroup (oddTileRow 258) (oddTileL 258) (oddTileIdx 258)))

/-- Tile `258` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile258_cert : oddTile258 =
    tileCert gNode (oddTileS 258) (oddTileD 258) (oddTileW 258) oddNodeRowE
    (oddGroup (oddTileRow 258))
    (tileInput angular oddGroup (oddTileRow 258) (oddTileL 258) (oddTileIdx 258)) ∧
    tileCheck angular (oddTileL 258) (oddTileW 258)
      (oddGroup (oddTileRow 258)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 258)))
      oddTile258 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `259` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile259 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 259) (oddTileD 259) (oddTileW 259) oddNodeRowE
    (oddGroup (oddTileRow 259))
    (tileInput angular oddGroup (oddTileRow 259) (oddTileL 259) (oddTileIdx 259)))

/-- Tile `259` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile259_cert : oddTile259 =
    tileCert gNode (oddTileS 259) (oddTileD 259) (oddTileW 259) oddNodeRowE
    (oddGroup (oddTileRow 259))
    (tileInput angular oddGroup (oddTileRow 259) (oddTileL 259) (oddTileIdx 259)) ∧
    tileCheck angular (oddTileL 259) (oddTileW 259)
      (oddGroup (oddTileRow 259)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 259)))
      oddTile259 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
