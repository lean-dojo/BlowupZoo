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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part0
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 34 to 45 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile34_cert` to `evenTile45_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `34` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile34 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 34) (evenTileD 34) (evenTileW 34) evenNodeRowE
    (evenGroup (evenTileRow 34))
    (tileInput angular evenGroup (evenTileRow 34) (evenTileL 34) (evenTileIdx 34)))

/-- Tile `34` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile34_cert : evenTile34 =
    tileCert gNode (evenTileS 34) (evenTileD 34) (evenTileW 34) evenNodeRowE
    (evenGroup (evenTileRow 34))
    (tileInput angular evenGroup (evenTileRow 34) (evenTileL 34) (evenTileIdx 34)) ∧
    tileCheck angular (evenTileL 34) (evenTileW 34)
      (evenGroup (evenTileRow 34)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 34)))
      evenTile34 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `35` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile35 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 35) (evenTileD 35) (evenTileW 35) evenNodeRowE
    (evenGroup (evenTileRow 35))
    (tileInput angular evenGroup (evenTileRow 35) (evenTileL 35) (evenTileIdx 35)))

/-- Tile `35` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile35_cert : evenTile35 =
    tileCert gNode (evenTileS 35) (evenTileD 35) (evenTileW 35) evenNodeRowE
    (evenGroup (evenTileRow 35))
    (tileInput angular evenGroup (evenTileRow 35) (evenTileL 35) (evenTileIdx 35)) ∧
    tileCheck angular (evenTileL 35) (evenTileW 35)
      (evenGroup (evenTileRow 35)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 35)))
      evenTile35 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `36` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile36 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 36) (evenTileD 36) (evenTileW 36) evenNodeRowE
    (evenGroup (evenTileRow 36))
    (tileInput angular evenGroup (evenTileRow 36) (evenTileL 36) (evenTileIdx 36)))

/-- Tile `36` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile36_cert : evenTile36 =
    tileCert gNode (evenTileS 36) (evenTileD 36) (evenTileW 36) evenNodeRowE
    (evenGroup (evenTileRow 36))
    (tileInput angular evenGroup (evenTileRow 36) (evenTileL 36) (evenTileIdx 36)) ∧
    tileCheck angular (evenTileL 36) (evenTileW 36)
      (evenGroup (evenTileRow 36)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 36)))
      evenTile36 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `37` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile37 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 37) (evenTileD 37) (evenTileW 37) evenNodeRowE
    (evenGroup (evenTileRow 37))
    (tileInput angular evenGroup (evenTileRow 37) (evenTileL 37) (evenTileIdx 37)))

/-- Tile `37` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile37_cert : evenTile37 =
    tileCert gNode (evenTileS 37) (evenTileD 37) (evenTileW 37) evenNodeRowE
    (evenGroup (evenTileRow 37))
    (tileInput angular evenGroup (evenTileRow 37) (evenTileL 37) (evenTileIdx 37)) ∧
    tileCheck angular (evenTileL 37) (evenTileW 37)
      (evenGroup (evenTileRow 37)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 37)))
      evenTile37 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `38` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile38 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 38) (evenTileD 38) (evenTileW 38) evenNodeRowE
    (evenGroup (evenTileRow 38))
    (tileInput angular evenGroup (evenTileRow 38) (evenTileL 38) (evenTileIdx 38)))

/-- Tile `38` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile38_cert : evenTile38 =
    tileCert gNode (evenTileS 38) (evenTileD 38) (evenTileW 38) evenNodeRowE
    (evenGroup (evenTileRow 38))
    (tileInput angular evenGroup (evenTileRow 38) (evenTileL 38) (evenTileIdx 38)) ∧
    tileCheck angular (evenTileL 38) (evenTileW 38)
      (evenGroup (evenTileRow 38)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 38)))
      evenTile38 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `39` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile39 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 39) (evenTileD 39) (evenTileW 39) evenNodeRowE
    (evenGroup (evenTileRow 39))
    (tileInput angular evenGroup (evenTileRow 39) (evenTileL 39) (evenTileIdx 39)))

/-- Tile `39` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile39_cert : evenTile39 =
    tileCert gNode (evenTileS 39) (evenTileD 39) (evenTileW 39) evenNodeRowE
    (evenGroup (evenTileRow 39))
    (tileInput angular evenGroup (evenTileRow 39) (evenTileL 39) (evenTileIdx 39)) ∧
    tileCheck angular (evenTileL 39) (evenTileW 39)
      (evenGroup (evenTileRow 39)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 39)))
      evenTile39 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `40` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile40 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 40) (evenTileD 40) (evenTileW 40) evenNodeRowE
    (evenGroup (evenTileRow 40))
    (tileInput angular evenGroup (evenTileRow 40) (evenTileL 40) (evenTileIdx 40)))

/-- Tile `40` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile40_cert : evenTile40 =
    tileCert gNode (evenTileS 40) (evenTileD 40) (evenTileW 40) evenNodeRowE
    (evenGroup (evenTileRow 40))
    (tileInput angular evenGroup (evenTileRow 40) (evenTileL 40) (evenTileIdx 40)) ∧
    tileCheck angular (evenTileL 40) (evenTileW 40)
      (evenGroup (evenTileRow 40)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 40)))
      evenTile40 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `41` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile41 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 41) (evenTileD 41) (evenTileW 41) evenNodeRowE
    (evenGroup (evenTileRow 41))
    (tileInput angular evenGroup (evenTileRow 41) (evenTileL 41) (evenTileIdx 41)))

/-- Tile `41` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile41_cert : evenTile41 =
    tileCert gNode (evenTileS 41) (evenTileD 41) (evenTileW 41) evenNodeRowE
    (evenGroup (evenTileRow 41))
    (tileInput angular evenGroup (evenTileRow 41) (evenTileL 41) (evenTileIdx 41)) ∧
    tileCheck angular (evenTileL 41) (evenTileW 41)
      (evenGroup (evenTileRow 41)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 41)))
      evenTile41 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `42` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile42 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 42) (evenTileD 42) (evenTileW 42) evenNodeRowE
    (evenGroup (evenTileRow 42))
    (tileInput angular evenGroup (evenTileRow 42) (evenTileL 42) (evenTileIdx 42)))

/-- Tile `42` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile42_cert : evenTile42 =
    tileCert gNode (evenTileS 42) (evenTileD 42) (evenTileW 42) evenNodeRowE
    (evenGroup (evenTileRow 42))
    (tileInput angular evenGroup (evenTileRow 42) (evenTileL 42) (evenTileIdx 42)) ∧
    tileCheck angular (evenTileL 42) (evenTileW 42)
      (evenGroup (evenTileRow 42)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 42)))
      evenTile42 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `43` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile43 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 43) (evenTileD 43) (evenTileW 43) evenNodeRowE
    (evenGroup (evenTileRow 43))
    (tileInput angular evenGroup (evenTileRow 43) (evenTileL 43) (evenTileIdx 43)))

/-- Tile `43` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile43_cert : evenTile43 =
    tileCert gNode (evenTileS 43) (evenTileD 43) (evenTileW 43) evenNodeRowE
    (evenGroup (evenTileRow 43))
    (tileInput angular evenGroup (evenTileRow 43) (evenTileL 43) (evenTileIdx 43)) ∧
    tileCheck angular (evenTileL 43) (evenTileW 43)
      (evenGroup (evenTileRow 43)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 43)))
      evenTile43 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `44` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile44 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 44) (evenTileD 44) (evenTileW 44) evenNodeRowE
    (evenGroup (evenTileRow 44))
    (tileInput angular evenGroup (evenTileRow 44) (evenTileL 44) (evenTileIdx 44)))

/-- Tile `44` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile44_cert : evenTile44 =
    tileCert gNode (evenTileS 44) (evenTileD 44) (evenTileW 44) evenNodeRowE
    (evenGroup (evenTileRow 44))
    (tileInput angular evenGroup (evenTileRow 44) (evenTileL 44) (evenTileIdx 44)) ∧
    tileCheck angular (evenTileL 44) (evenTileW 44)
      (evenGroup (evenTileRow 44)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 44)))
      evenTile44 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `45` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile45 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 45) (evenTileD 45) (evenTileW 45) evenNodeRowE
    (evenGroup (evenTileRow 45))
    (tileInput angular evenGroup (evenTileRow 45) (evenTileL 45) (evenTileIdx 45)))

/-- Tile `45` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile45_cert : evenTile45 =
    tileCert gNode (evenTileS 45) (evenTileD 45) (evenTileW 45) evenNodeRowE
    (evenGroup (evenTileRow 45))
    (tileInput angular evenGroup (evenTileRow 45) (evenTileL 45) (evenTileIdx 45)) ∧
    tileCheck angular (evenTileL 45) (evenTileW 45)
      (evenGroup (evenTileRow 45)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 45)))
      evenTile45 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
