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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part19
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 250 to 259 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile250_cert` to `evenTile259_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `250` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile250 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 250) (evenTileD 250) (evenTileW 250) evenNodeRowE
    (evenGroup (evenTileRow 250))
    (tileInput angular evenGroup (evenTileRow 250) (evenTileL 250) (evenTileIdx 250)))

/-- Tile `250` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile250_cert : evenTile250 =
    tileCert gNode (evenTileS 250) (evenTileD 250) (evenTileW 250) evenNodeRowE
    (evenGroup (evenTileRow 250))
    (tileInput angular evenGroup (evenTileRow 250) (evenTileL 250) (evenTileIdx 250)) ∧
    tileCheck angular (evenTileL 250) (evenTileW 250)
      (evenGroup (evenTileRow 250)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 250)))
      evenTile250 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `251` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile251 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 251) (evenTileD 251) (evenTileW 251) evenNodeRowE
    (evenGroup (evenTileRow 251))
    (tileInput angular evenGroup (evenTileRow 251) (evenTileL 251) (evenTileIdx 251)))

/-- Tile `251` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile251_cert : evenTile251 =
    tileCert gNode (evenTileS 251) (evenTileD 251) (evenTileW 251) evenNodeRowE
    (evenGroup (evenTileRow 251))
    (tileInput angular evenGroup (evenTileRow 251) (evenTileL 251) (evenTileIdx 251)) ∧
    tileCheck angular (evenTileL 251) (evenTileW 251)
      (evenGroup (evenTileRow 251)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 251)))
      evenTile251 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `252` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile252 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 252) (evenTileD 252) (evenTileW 252) evenNodeRowE
    (evenGroup (evenTileRow 252))
    (tileInput angular evenGroup (evenTileRow 252) (evenTileL 252) (evenTileIdx 252)))

/-- Tile `252` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile252_cert : evenTile252 =
    tileCert gNode (evenTileS 252) (evenTileD 252) (evenTileW 252) evenNodeRowE
    (evenGroup (evenTileRow 252))
    (tileInput angular evenGroup (evenTileRow 252) (evenTileL 252) (evenTileIdx 252)) ∧
    tileCheck angular (evenTileL 252) (evenTileW 252)
      (evenGroup (evenTileRow 252)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 252)))
      evenTile252 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `253` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile253 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 253) (evenTileD 253) (evenTileW 253) evenNodeRowE
    (evenGroup (evenTileRow 253))
    (tileInput angular evenGroup (evenTileRow 253) (evenTileL 253) (evenTileIdx 253)))

/-- Tile `253` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile253_cert : evenTile253 =
    tileCert gNode (evenTileS 253) (evenTileD 253) (evenTileW 253) evenNodeRowE
    (evenGroup (evenTileRow 253))
    (tileInput angular evenGroup (evenTileRow 253) (evenTileL 253) (evenTileIdx 253)) ∧
    tileCheck angular (evenTileL 253) (evenTileW 253)
      (evenGroup (evenTileRow 253)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 253)))
      evenTile253 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `254` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile254 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 254) (evenTileD 254) (evenTileW 254) evenNodeRowE
    (evenGroup (evenTileRow 254))
    (tileInput angular evenGroup (evenTileRow 254) (evenTileL 254) (evenTileIdx 254)))

/-- Tile `254` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile254_cert : evenTile254 =
    tileCert gNode (evenTileS 254) (evenTileD 254) (evenTileW 254) evenNodeRowE
    (evenGroup (evenTileRow 254))
    (tileInput angular evenGroup (evenTileRow 254) (evenTileL 254) (evenTileIdx 254)) ∧
    tileCheck angular (evenTileL 254) (evenTileW 254)
      (evenGroup (evenTileRow 254)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 254)))
      evenTile254 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `255` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile255 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 255) (evenTileD 255) (evenTileW 255) evenNodeRowE
    (evenGroup (evenTileRow 255))
    (tileInput angular evenGroup (evenTileRow 255) (evenTileL 255) (evenTileIdx 255)))

/-- Tile `255` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile255_cert : evenTile255 =
    tileCert gNode (evenTileS 255) (evenTileD 255) (evenTileW 255) evenNodeRowE
    (evenGroup (evenTileRow 255))
    (tileInput angular evenGroup (evenTileRow 255) (evenTileL 255) (evenTileIdx 255)) ∧
    tileCheck angular (evenTileL 255) (evenTileW 255)
      (evenGroup (evenTileRow 255)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 255)))
      evenTile255 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `256` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile256 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 256) (evenTileD 256) (evenTileW 256) evenNodeRowE
    (evenGroup (evenTileRow 256))
    (tileInput angular evenGroup (evenTileRow 256) (evenTileL 256) (evenTileIdx 256)))

/-- Tile `256` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile256_cert : evenTile256 =
    tileCert gNode (evenTileS 256) (evenTileD 256) (evenTileW 256) evenNodeRowE
    (evenGroup (evenTileRow 256))
    (tileInput angular evenGroup (evenTileRow 256) (evenTileL 256) (evenTileIdx 256)) ∧
    tileCheck angular (evenTileL 256) (evenTileW 256)
      (evenGroup (evenTileRow 256)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 256)))
      evenTile256 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `257` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile257 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 257) (evenTileD 257) (evenTileW 257) evenNodeRowE
    (evenGroup (evenTileRow 257))
    (tileInput angular evenGroup (evenTileRow 257) (evenTileL 257) (evenTileIdx 257)))

/-- Tile `257` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile257_cert : evenTile257 =
    tileCert gNode (evenTileS 257) (evenTileD 257) (evenTileW 257) evenNodeRowE
    (evenGroup (evenTileRow 257))
    (tileInput angular evenGroup (evenTileRow 257) (evenTileL 257) (evenTileIdx 257)) ∧
    tileCheck angular (evenTileL 257) (evenTileW 257)
      (evenGroup (evenTileRow 257)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 257)))
      evenTile257 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `258` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile258 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 258) (evenTileD 258) (evenTileW 258) evenNodeRowE
    (evenGroup (evenTileRow 258))
    (tileInput angular evenGroup (evenTileRow 258) (evenTileL 258) (evenTileIdx 258)))

/-- Tile `258` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile258_cert : evenTile258 =
    tileCert gNode (evenTileS 258) (evenTileD 258) (evenTileW 258) evenNodeRowE
    (evenGroup (evenTileRow 258))
    (tileInput angular evenGroup (evenTileRow 258) (evenTileL 258) (evenTileIdx 258)) ∧
    tileCheck angular (evenTileL 258) (evenTileW 258)
      (evenGroup (evenTileRow 258)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 258)))
      evenTile258 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `259` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile259 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 259) (evenTileD 259) (evenTileW 259) evenNodeRowE
    (evenGroup (evenTileRow 259))
    (tileInput angular evenGroup (evenTileRow 259) (evenTileL 259) (evenTileIdx 259)))

/-- Tile `259` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile259_cert : evenTile259 =
    tileCert gNode (evenTileS 259) (evenTileD 259) (evenTileW 259) evenNodeRowE
    (evenGroup (evenTileRow 259))
    (tileInput angular evenGroup (evenTileRow 259) (evenTileL 259) (evenTileIdx 259)) ∧
    tileCheck angular (evenTileL 259) (evenTileW 259)
      (evenGroup (evenTileRow 259)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 259)))
      evenTile259 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
