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
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 23 to 33 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile23_cert` to `evenTile33_cert` (one example each, the November `Q`): the
  literal is the tile program, every block passed its checks, and its angular rows are stored.

## Relations

`tileCert`, `tileInput`, `tileCheck` (`Exact/Ball/Pairing/Programs.lean`); `gNode` (`Nodes.lean`);
level 8's layout `evenTileS`, `evenTileD`, `evenTileW`, `evenTileRow`, `evenTileL`,
`evenTileIdx`. `EvenTiles.lean` collects the tiles.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The certified block outputs of tile `23` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile23 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 23) (evenTileD 23) (evenTileW 23) evenNodeRowE
    (evenGroup (evenTileRow 23))
    (tileInput angular evenGroup (evenTileRow 23) (evenTileL 23) (evenTileIdx 23)))

/-- Tile `23` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile23_cert : evenTile23 =
    tileCert gNode (evenTileS 23) (evenTileD 23) (evenTileW 23) evenNodeRowE
    (evenGroup (evenTileRow 23))
    (tileInput angular evenGroup (evenTileRow 23) (evenTileL 23) (evenTileIdx 23)) ∧
    tileCheck angular (evenTileL 23) (evenTileW 23)
      (evenGroup (evenTileRow 23)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 23)))
      evenTile23 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `24` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile24 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 24) (evenTileD 24) (evenTileW 24) evenNodeRowE
    (evenGroup (evenTileRow 24))
    (tileInput angular evenGroup (evenTileRow 24) (evenTileL 24) (evenTileIdx 24)))

/-- Tile `24` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile24_cert : evenTile24 =
    tileCert gNode (evenTileS 24) (evenTileD 24) (evenTileW 24) evenNodeRowE
    (evenGroup (evenTileRow 24))
    (tileInput angular evenGroup (evenTileRow 24) (evenTileL 24) (evenTileIdx 24)) ∧
    tileCheck angular (evenTileL 24) (evenTileW 24)
      (evenGroup (evenTileRow 24)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 24)))
      evenTile24 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `25` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile25 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 25) (evenTileD 25) (evenTileW 25) evenNodeRowE
    (evenGroup (evenTileRow 25))
    (tileInput angular evenGroup (evenTileRow 25) (evenTileL 25) (evenTileIdx 25)))

/-- Tile `25` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile25_cert : evenTile25 =
    tileCert gNode (evenTileS 25) (evenTileD 25) (evenTileW 25) evenNodeRowE
    (evenGroup (evenTileRow 25))
    (tileInput angular evenGroup (evenTileRow 25) (evenTileL 25) (evenTileIdx 25)) ∧
    tileCheck angular (evenTileL 25) (evenTileW 25)
      (evenGroup (evenTileRow 25)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 25)))
      evenTile25 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `26` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile26 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 26) (evenTileD 26) (evenTileW 26) evenNodeRowE
    (evenGroup (evenTileRow 26))
    (tileInput angular evenGroup (evenTileRow 26) (evenTileL 26) (evenTileIdx 26)))

/-- Tile `26` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile26_cert : evenTile26 =
    tileCert gNode (evenTileS 26) (evenTileD 26) (evenTileW 26) evenNodeRowE
    (evenGroup (evenTileRow 26))
    (tileInput angular evenGroup (evenTileRow 26) (evenTileL 26) (evenTileIdx 26)) ∧
    tileCheck angular (evenTileL 26) (evenTileW 26)
      (evenGroup (evenTileRow 26)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 26)))
      evenTile26 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `27` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile27 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 27) (evenTileD 27) (evenTileW 27) evenNodeRowE
    (evenGroup (evenTileRow 27))
    (tileInput angular evenGroup (evenTileRow 27) (evenTileL 27) (evenTileIdx 27)))

/-- Tile `27` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile27_cert : evenTile27 =
    tileCert gNode (evenTileS 27) (evenTileD 27) (evenTileW 27) evenNodeRowE
    (evenGroup (evenTileRow 27))
    (tileInput angular evenGroup (evenTileRow 27) (evenTileL 27) (evenTileIdx 27)) ∧
    tileCheck angular (evenTileL 27) (evenTileW 27)
      (evenGroup (evenTileRow 27)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 27)))
      evenTile27 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `28` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile28 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 28) (evenTileD 28) (evenTileW 28) evenNodeRowE
    (evenGroup (evenTileRow 28))
    (tileInput angular evenGroup (evenTileRow 28) (evenTileL 28) (evenTileIdx 28)))

/-- Tile `28` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile28_cert : evenTile28 =
    tileCert gNode (evenTileS 28) (evenTileD 28) (evenTileW 28) evenNodeRowE
    (evenGroup (evenTileRow 28))
    (tileInput angular evenGroup (evenTileRow 28) (evenTileL 28) (evenTileIdx 28)) ∧
    tileCheck angular (evenTileL 28) (evenTileW 28)
      (evenGroup (evenTileRow 28)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 28)))
      evenTile28 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `29` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile29 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 29) (evenTileD 29) (evenTileW 29) evenNodeRowE
    (evenGroup (evenTileRow 29))
    (tileInput angular evenGroup (evenTileRow 29) (evenTileL 29) (evenTileIdx 29)))

/-- Tile `29` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile29_cert : evenTile29 =
    tileCert gNode (evenTileS 29) (evenTileD 29) (evenTileW 29) evenNodeRowE
    (evenGroup (evenTileRow 29))
    (tileInput angular evenGroup (evenTileRow 29) (evenTileL 29) (evenTileIdx 29)) ∧
    tileCheck angular (evenTileL 29) (evenTileW 29)
      (evenGroup (evenTileRow 29)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 29)))
      evenTile29 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `30` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile30 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 30) (evenTileD 30) (evenTileW 30) evenNodeRowE
    (evenGroup (evenTileRow 30))
    (tileInput angular evenGroup (evenTileRow 30) (evenTileL 30) (evenTileIdx 30)))

/-- Tile `30` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile30_cert : evenTile30 =
    tileCert gNode (evenTileS 30) (evenTileD 30) (evenTileW 30) evenNodeRowE
    (evenGroup (evenTileRow 30))
    (tileInput angular evenGroup (evenTileRow 30) (evenTileL 30) (evenTileIdx 30)) ∧
    tileCheck angular (evenTileL 30) (evenTileW 30)
      (evenGroup (evenTileRow 30)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 30)))
      evenTile30 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `31` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile31 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 31) (evenTileD 31) (evenTileW 31) evenNodeRowE
    (evenGroup (evenTileRow 31))
    (tileInput angular evenGroup (evenTileRow 31) (evenTileL 31) (evenTileIdx 31)))

/-- Tile `31` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile31_cert : evenTile31 =
    tileCert gNode (evenTileS 31) (evenTileD 31) (evenTileW 31) evenNodeRowE
    (evenGroup (evenTileRow 31))
    (tileInput angular evenGroup (evenTileRow 31) (evenTileL 31) (evenTileIdx 31)) ∧
    tileCheck angular (evenTileL 31) (evenTileW 31)
      (evenGroup (evenTileRow 31)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 31)))
      evenTile31 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `32` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile32 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 32) (evenTileD 32) (evenTileW 32) evenNodeRowE
    (evenGroup (evenTileRow 32))
    (tileInput angular evenGroup (evenTileRow 32) (evenTileL 32) (evenTileIdx 32)))

/-- Tile `32` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile32_cert : evenTile32 =
    tileCert gNode (evenTileS 32) (evenTileD 32) (evenTileW 32) evenNodeRowE
    (evenGroup (evenTileRow 32))
    (tileInput angular evenGroup (evenTileRow 32) (evenTileL 32) (evenTileIdx 32)) ∧
    tileCheck angular (evenTileL 32) (evenTileW 32)
      (evenGroup (evenTileRow 32)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 32)))
      evenTile32 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `33` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile33 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 33) (evenTileD 33) (evenTileW 33) evenNodeRowE
    (evenGroup (evenTileRow 33))
    (tileInput angular evenGroup (evenTileRow 33) (evenTileL 33) (evenTileIdx 33)))

/-- Tile `33` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile33_cert : evenTile33 =
    tileCert gNode (evenTileS 33) (evenTileD 33) (evenTileW 33) evenNodeRowE
    (evenGroup (evenTileRow 33))
    (tileInput angular evenGroup (evenTileRow 33) (evenTileL 33) (evenTileIdx 33)) ∧
    tileCheck angular (evenTileL 33) (evenTileW 33)
      (evenGroup (evenTileRow 33)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 33)))
      evenTile33 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
