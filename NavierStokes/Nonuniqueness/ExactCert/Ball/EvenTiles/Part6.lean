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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part3
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 68 to 79 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile68_cert` to `evenTile79_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `68` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile68 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 68) (evenTileD 68) (evenTileW 68) evenNodeRowE
    (evenGroup (evenTileRow 68))
    (tileInput angular evenGroup (evenTileRow 68) (evenTileL 68) (evenTileIdx 68)))

/-- Tile `68` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile68_cert : evenTile68 =
    tileCert gNode (evenTileS 68) (evenTileD 68) (evenTileW 68) evenNodeRowE
    (evenGroup (evenTileRow 68))
    (tileInput angular evenGroup (evenTileRow 68) (evenTileL 68) (evenTileIdx 68)) ∧
    tileCheck angular (evenTileL 68) (evenTileW 68)
      (evenGroup (evenTileRow 68)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 68)))
      evenTile68 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `69` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile69 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 69) (evenTileD 69) (evenTileW 69) evenNodeRowE
    (evenGroup (evenTileRow 69))
    (tileInput angular evenGroup (evenTileRow 69) (evenTileL 69) (evenTileIdx 69)))

/-- Tile `69` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile69_cert : evenTile69 =
    tileCert gNode (evenTileS 69) (evenTileD 69) (evenTileW 69) evenNodeRowE
    (evenGroup (evenTileRow 69))
    (tileInput angular evenGroup (evenTileRow 69) (evenTileL 69) (evenTileIdx 69)) ∧
    tileCheck angular (evenTileL 69) (evenTileW 69)
      (evenGroup (evenTileRow 69)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 69)))
      evenTile69 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `70` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile70 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 70) (evenTileD 70) (evenTileW 70) evenNodeRowE
    (evenGroup (evenTileRow 70))
    (tileInput angular evenGroup (evenTileRow 70) (evenTileL 70) (evenTileIdx 70)))

/-- Tile `70` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile70_cert : evenTile70 =
    tileCert gNode (evenTileS 70) (evenTileD 70) (evenTileW 70) evenNodeRowE
    (evenGroup (evenTileRow 70))
    (tileInput angular evenGroup (evenTileRow 70) (evenTileL 70) (evenTileIdx 70)) ∧
    tileCheck angular (evenTileL 70) (evenTileW 70)
      (evenGroup (evenTileRow 70)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 70)))
      evenTile70 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `71` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile71 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 71) (evenTileD 71) (evenTileW 71) evenNodeRowE
    (evenGroup (evenTileRow 71))
    (tileInput angular evenGroup (evenTileRow 71) (evenTileL 71) (evenTileIdx 71)))

/-- Tile `71` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile71_cert : evenTile71 =
    tileCert gNode (evenTileS 71) (evenTileD 71) (evenTileW 71) evenNodeRowE
    (evenGroup (evenTileRow 71))
    (tileInput angular evenGroup (evenTileRow 71) (evenTileL 71) (evenTileIdx 71)) ∧
    tileCheck angular (evenTileL 71) (evenTileW 71)
      (evenGroup (evenTileRow 71)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 71)))
      evenTile71 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `72` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile72 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 72) (evenTileD 72) (evenTileW 72) evenNodeRowE
    (evenGroup (evenTileRow 72))
    (tileInput angular evenGroup (evenTileRow 72) (evenTileL 72) (evenTileIdx 72)))

/-- Tile `72` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile72_cert : evenTile72 =
    tileCert gNode (evenTileS 72) (evenTileD 72) (evenTileW 72) evenNodeRowE
    (evenGroup (evenTileRow 72))
    (tileInput angular evenGroup (evenTileRow 72) (evenTileL 72) (evenTileIdx 72)) ∧
    tileCheck angular (evenTileL 72) (evenTileW 72)
      (evenGroup (evenTileRow 72)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 72)))
      evenTile72 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `73` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile73 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 73) (evenTileD 73) (evenTileW 73) evenNodeRowE
    (evenGroup (evenTileRow 73))
    (tileInput angular evenGroup (evenTileRow 73) (evenTileL 73) (evenTileIdx 73)))

/-- Tile `73` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile73_cert : evenTile73 =
    tileCert gNode (evenTileS 73) (evenTileD 73) (evenTileW 73) evenNodeRowE
    (evenGroup (evenTileRow 73))
    (tileInput angular evenGroup (evenTileRow 73) (evenTileL 73) (evenTileIdx 73)) ∧
    tileCheck angular (evenTileL 73) (evenTileW 73)
      (evenGroup (evenTileRow 73)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 73)))
      evenTile73 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `74` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile74 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 74) (evenTileD 74) (evenTileW 74) evenNodeRowE
    (evenGroup (evenTileRow 74))
    (tileInput angular evenGroup (evenTileRow 74) (evenTileL 74) (evenTileIdx 74)))

/-- Tile `74` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile74_cert : evenTile74 =
    tileCert gNode (evenTileS 74) (evenTileD 74) (evenTileW 74) evenNodeRowE
    (evenGroup (evenTileRow 74))
    (tileInput angular evenGroup (evenTileRow 74) (evenTileL 74) (evenTileIdx 74)) ∧
    tileCheck angular (evenTileL 74) (evenTileW 74)
      (evenGroup (evenTileRow 74)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 74)))
      evenTile74 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `75` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile75 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 75) (evenTileD 75) (evenTileW 75) evenNodeRowE
    (evenGroup (evenTileRow 75))
    (tileInput angular evenGroup (evenTileRow 75) (evenTileL 75) (evenTileIdx 75)))

/-- Tile `75` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile75_cert : evenTile75 =
    tileCert gNode (evenTileS 75) (evenTileD 75) (evenTileW 75) evenNodeRowE
    (evenGroup (evenTileRow 75))
    (tileInput angular evenGroup (evenTileRow 75) (evenTileL 75) (evenTileIdx 75)) ∧
    tileCheck angular (evenTileL 75) (evenTileW 75)
      (evenGroup (evenTileRow 75)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 75)))
      evenTile75 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `76` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile76 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 76) (evenTileD 76) (evenTileW 76) evenNodeRowE
    (evenGroup (evenTileRow 76))
    (tileInput angular evenGroup (evenTileRow 76) (evenTileL 76) (evenTileIdx 76)))

/-- Tile `76` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile76_cert : evenTile76 =
    tileCert gNode (evenTileS 76) (evenTileD 76) (evenTileW 76) evenNodeRowE
    (evenGroup (evenTileRow 76))
    (tileInput angular evenGroup (evenTileRow 76) (evenTileL 76) (evenTileIdx 76)) ∧
    tileCheck angular (evenTileL 76) (evenTileW 76)
      (evenGroup (evenTileRow 76)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 76)))
      evenTile76 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `77` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile77 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 77) (evenTileD 77) (evenTileW 77) evenNodeRowE
    (evenGroup (evenTileRow 77))
    (tileInput angular evenGroup (evenTileRow 77) (evenTileL 77) (evenTileIdx 77)))

/-- Tile `77` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile77_cert : evenTile77 =
    tileCert gNode (evenTileS 77) (evenTileD 77) (evenTileW 77) evenNodeRowE
    (evenGroup (evenTileRow 77))
    (tileInput angular evenGroup (evenTileRow 77) (evenTileL 77) (evenTileIdx 77)) ∧
    tileCheck angular (evenTileL 77) (evenTileW 77)
      (evenGroup (evenTileRow 77)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 77)))
      evenTile77 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `78` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile78 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 78) (evenTileD 78) (evenTileW 78) evenNodeRowE
    (evenGroup (evenTileRow 78))
    (tileInput angular evenGroup (evenTileRow 78) (evenTileL 78) (evenTileIdx 78)))

/-- Tile `78` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile78_cert : evenTile78 =
    tileCert gNode (evenTileS 78) (evenTileD 78) (evenTileW 78) evenNodeRowE
    (evenGroup (evenTileRow 78))
    (tileInput angular evenGroup (evenTileRow 78) (evenTileL 78) (evenTileIdx 78)) ∧
    tileCheck angular (evenTileL 78) (evenTileW 78)
      (evenGroup (evenTileRow 78)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 78)))
      evenTile78 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `79` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile79 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 79) (evenTileD 79) (evenTileW 79) evenNodeRowE
    (evenGroup (evenTileRow 79))
    (tileInput angular evenGroup (evenTileRow 79) (evenTileL 79) (evenTileIdx 79)))

/-- Tile `79` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile79_cert : evenTile79 =
    tileCert gNode (evenTileS 79) (evenTileD 79) (evenTileW 79) evenNodeRowE
    (evenGroup (evenTileRow 79))
    (tileInput angular evenGroup (evenTileRow 79) (evenTileL 79) (evenTileIdx 79)) ∧
    tileCheck angular (evenTileL 79) (evenTileW 79)
      (evenGroup (evenTileRow 79)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 79)))
      evenTile79 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
