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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part1
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 46 to 56 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile46_cert` to `evenTile56_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `46` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile46 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 46) (evenTileD 46) (evenTileW 46) evenNodeRowE
    (evenGroup (evenTileRow 46))
    (tileInput angular evenGroup (evenTileRow 46) (evenTileL 46) (evenTileIdx 46)))

/-- Tile `46` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile46_cert : evenTile46 =
    tileCert gNode (evenTileS 46) (evenTileD 46) (evenTileW 46) evenNodeRowE
    (evenGroup (evenTileRow 46))
    (tileInput angular evenGroup (evenTileRow 46) (evenTileL 46) (evenTileIdx 46)) ∧
    tileCheck angular (evenTileL 46) (evenTileW 46)
      (evenGroup (evenTileRow 46)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 46)))
      evenTile46 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `47` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile47 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 47) (evenTileD 47) (evenTileW 47) evenNodeRowE
    (evenGroup (evenTileRow 47))
    (tileInput angular evenGroup (evenTileRow 47) (evenTileL 47) (evenTileIdx 47)))

/-- Tile `47` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile47_cert : evenTile47 =
    tileCert gNode (evenTileS 47) (evenTileD 47) (evenTileW 47) evenNodeRowE
    (evenGroup (evenTileRow 47))
    (tileInput angular evenGroup (evenTileRow 47) (evenTileL 47) (evenTileIdx 47)) ∧
    tileCheck angular (evenTileL 47) (evenTileW 47)
      (evenGroup (evenTileRow 47)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 47)))
      evenTile47 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `48` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile48 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 48) (evenTileD 48) (evenTileW 48) evenNodeRowE
    (evenGroup (evenTileRow 48))
    (tileInput angular evenGroup (evenTileRow 48) (evenTileL 48) (evenTileIdx 48)))

/-- Tile `48` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile48_cert : evenTile48 =
    tileCert gNode (evenTileS 48) (evenTileD 48) (evenTileW 48) evenNodeRowE
    (evenGroup (evenTileRow 48))
    (tileInput angular evenGroup (evenTileRow 48) (evenTileL 48) (evenTileIdx 48)) ∧
    tileCheck angular (evenTileL 48) (evenTileW 48)
      (evenGroup (evenTileRow 48)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 48)))
      evenTile48 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `49` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile49 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 49) (evenTileD 49) (evenTileW 49) evenNodeRowE
    (evenGroup (evenTileRow 49))
    (tileInput angular evenGroup (evenTileRow 49) (evenTileL 49) (evenTileIdx 49)))

/-- Tile `49` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile49_cert : evenTile49 =
    tileCert gNode (evenTileS 49) (evenTileD 49) (evenTileW 49) evenNodeRowE
    (evenGroup (evenTileRow 49))
    (tileInput angular evenGroup (evenTileRow 49) (evenTileL 49) (evenTileIdx 49)) ∧
    tileCheck angular (evenTileL 49) (evenTileW 49)
      (evenGroup (evenTileRow 49)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 49)))
      evenTile49 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `50` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile50 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 50) (evenTileD 50) (evenTileW 50) evenNodeRowE
    (evenGroup (evenTileRow 50))
    (tileInput angular evenGroup (evenTileRow 50) (evenTileL 50) (evenTileIdx 50)))

/-- Tile `50` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile50_cert : evenTile50 =
    tileCert gNode (evenTileS 50) (evenTileD 50) (evenTileW 50) evenNodeRowE
    (evenGroup (evenTileRow 50))
    (tileInput angular evenGroup (evenTileRow 50) (evenTileL 50) (evenTileIdx 50)) ∧
    tileCheck angular (evenTileL 50) (evenTileW 50)
      (evenGroup (evenTileRow 50)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 50)))
      evenTile50 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `51` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile51 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 51) (evenTileD 51) (evenTileW 51) evenNodeRowE
    (evenGroup (evenTileRow 51))
    (tileInput angular evenGroup (evenTileRow 51) (evenTileL 51) (evenTileIdx 51)))

/-- Tile `51` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile51_cert : evenTile51 =
    tileCert gNode (evenTileS 51) (evenTileD 51) (evenTileW 51) evenNodeRowE
    (evenGroup (evenTileRow 51))
    (tileInput angular evenGroup (evenTileRow 51) (evenTileL 51) (evenTileIdx 51)) ∧
    tileCheck angular (evenTileL 51) (evenTileW 51)
      (evenGroup (evenTileRow 51)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 51)))
      evenTile51 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `52` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile52 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 52) (evenTileD 52) (evenTileW 52) evenNodeRowE
    (evenGroup (evenTileRow 52))
    (tileInput angular evenGroup (evenTileRow 52) (evenTileL 52) (evenTileIdx 52)))

/-- Tile `52` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile52_cert : evenTile52 =
    tileCert gNode (evenTileS 52) (evenTileD 52) (evenTileW 52) evenNodeRowE
    (evenGroup (evenTileRow 52))
    (tileInput angular evenGroup (evenTileRow 52) (evenTileL 52) (evenTileIdx 52)) ∧
    tileCheck angular (evenTileL 52) (evenTileW 52)
      (evenGroup (evenTileRow 52)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 52)))
      evenTile52 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `53` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile53 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 53) (evenTileD 53) (evenTileW 53) evenNodeRowE
    (evenGroup (evenTileRow 53))
    (tileInput angular evenGroup (evenTileRow 53) (evenTileL 53) (evenTileIdx 53)))

/-- Tile `53` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile53_cert : evenTile53 =
    tileCert gNode (evenTileS 53) (evenTileD 53) (evenTileW 53) evenNodeRowE
    (evenGroup (evenTileRow 53))
    (tileInput angular evenGroup (evenTileRow 53) (evenTileL 53) (evenTileIdx 53)) ∧
    tileCheck angular (evenTileL 53) (evenTileW 53)
      (evenGroup (evenTileRow 53)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 53)))
      evenTile53 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `54` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile54 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 54) (evenTileD 54) (evenTileW 54) evenNodeRowE
    (evenGroup (evenTileRow 54))
    (tileInput angular evenGroup (evenTileRow 54) (evenTileL 54) (evenTileIdx 54)))

/-- Tile `54` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile54_cert : evenTile54 =
    tileCert gNode (evenTileS 54) (evenTileD 54) (evenTileW 54) evenNodeRowE
    (evenGroup (evenTileRow 54))
    (tileInput angular evenGroup (evenTileRow 54) (evenTileL 54) (evenTileIdx 54)) ∧
    tileCheck angular (evenTileL 54) (evenTileW 54)
      (evenGroup (evenTileRow 54)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 54)))
      evenTile54 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `55` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile55 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 55) (evenTileD 55) (evenTileW 55) evenNodeRowE
    (evenGroup (evenTileRow 55))
    (tileInput angular evenGroup (evenTileRow 55) (evenTileL 55) (evenTileIdx 55)))

/-- Tile `55` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile55_cert : evenTile55 =
    tileCert gNode (evenTileS 55) (evenTileD 55) (evenTileW 55) evenNodeRowE
    (evenGroup (evenTileRow 55))
    (tileInput angular evenGroup (evenTileRow 55) (evenTileL 55) (evenTileIdx 55)) ∧
    tileCheck angular (evenTileL 55) (evenTileW 55)
      (evenGroup (evenTileRow 55)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 55)))
      evenTile55 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `56` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile56 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 56) (evenTileD 56) (evenTileW 56) evenNodeRowE
    (evenGroup (evenTileRow 56))
    (tileInput angular evenGroup (evenTileRow 56) (evenTileL 56) (evenTileIdx 56)))

/-- Tile `56` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile56_cert : evenTile56 =
    tileCert gNode (evenTileS 56) (evenTileD 56) (evenTileW 56) evenNodeRowE
    (evenGroup (evenTileRow 56))
    (tileInput angular evenGroup (evenTileRow 56) (evenTileL 56) (evenTileIdx 56)) ∧
    tileCheck angular (evenTileL 56) (evenTileW 56)
      (evenGroup (evenTileRow 56)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 56)))
      evenTile56 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
