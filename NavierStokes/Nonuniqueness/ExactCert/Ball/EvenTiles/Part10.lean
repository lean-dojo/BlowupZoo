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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part7
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 116 to 127 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile116_cert` to `evenTile127_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `116` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile116 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 116) (evenTileD 116) (evenTileW 116) evenNodeRowE
    (evenGroup (evenTileRow 116))
    (tileInput angular evenGroup (evenTileRow 116) (evenTileL 116) (evenTileIdx 116)))

/-- Tile `116` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile116_cert : evenTile116 =
    tileCert gNode (evenTileS 116) (evenTileD 116) (evenTileW 116) evenNodeRowE
    (evenGroup (evenTileRow 116))
    (tileInput angular evenGroup (evenTileRow 116) (evenTileL 116) (evenTileIdx 116)) ∧
    tileCheck angular (evenTileL 116) (evenTileW 116)
      (evenGroup (evenTileRow 116)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 116)))
      evenTile116 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `117` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile117 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 117) (evenTileD 117) (evenTileW 117) evenNodeRowE
    (evenGroup (evenTileRow 117))
    (tileInput angular evenGroup (evenTileRow 117) (evenTileL 117) (evenTileIdx 117)))

/-- Tile `117` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile117_cert : evenTile117 =
    tileCert gNode (evenTileS 117) (evenTileD 117) (evenTileW 117) evenNodeRowE
    (evenGroup (evenTileRow 117))
    (tileInput angular evenGroup (evenTileRow 117) (evenTileL 117) (evenTileIdx 117)) ∧
    tileCheck angular (evenTileL 117) (evenTileW 117)
      (evenGroup (evenTileRow 117)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 117)))
      evenTile117 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `118` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile118 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 118) (evenTileD 118) (evenTileW 118) evenNodeRowE
    (evenGroup (evenTileRow 118))
    (tileInput angular evenGroup (evenTileRow 118) (evenTileL 118) (evenTileIdx 118)))

/-- Tile `118` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile118_cert : evenTile118 =
    tileCert gNode (evenTileS 118) (evenTileD 118) (evenTileW 118) evenNodeRowE
    (evenGroup (evenTileRow 118))
    (tileInput angular evenGroup (evenTileRow 118) (evenTileL 118) (evenTileIdx 118)) ∧
    tileCheck angular (evenTileL 118) (evenTileW 118)
      (evenGroup (evenTileRow 118)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 118)))
      evenTile118 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `119` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile119 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 119) (evenTileD 119) (evenTileW 119) evenNodeRowE
    (evenGroup (evenTileRow 119))
    (tileInput angular evenGroup (evenTileRow 119) (evenTileL 119) (evenTileIdx 119)))

/-- Tile `119` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile119_cert : evenTile119 =
    tileCert gNode (evenTileS 119) (evenTileD 119) (evenTileW 119) evenNodeRowE
    (evenGroup (evenTileRow 119))
    (tileInput angular evenGroup (evenTileRow 119) (evenTileL 119) (evenTileIdx 119)) ∧
    tileCheck angular (evenTileL 119) (evenTileW 119)
      (evenGroup (evenTileRow 119)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 119)))
      evenTile119 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `120` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile120 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 120) (evenTileD 120) (evenTileW 120) evenNodeRowE
    (evenGroup (evenTileRow 120))
    (tileInput angular evenGroup (evenTileRow 120) (evenTileL 120) (evenTileIdx 120)))

/-- Tile `120` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile120_cert : evenTile120 =
    tileCert gNode (evenTileS 120) (evenTileD 120) (evenTileW 120) evenNodeRowE
    (evenGroup (evenTileRow 120))
    (tileInput angular evenGroup (evenTileRow 120) (evenTileL 120) (evenTileIdx 120)) ∧
    tileCheck angular (evenTileL 120) (evenTileW 120)
      (evenGroup (evenTileRow 120)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 120)))
      evenTile120 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `121` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile121 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 121) (evenTileD 121) (evenTileW 121) evenNodeRowE
    (evenGroup (evenTileRow 121))
    (tileInput angular evenGroup (evenTileRow 121) (evenTileL 121) (evenTileIdx 121)))

/-- Tile `121` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile121_cert : evenTile121 =
    tileCert gNode (evenTileS 121) (evenTileD 121) (evenTileW 121) evenNodeRowE
    (evenGroup (evenTileRow 121))
    (tileInput angular evenGroup (evenTileRow 121) (evenTileL 121) (evenTileIdx 121)) ∧
    tileCheck angular (evenTileL 121) (evenTileW 121)
      (evenGroup (evenTileRow 121)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 121)))
      evenTile121 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `122` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile122 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 122) (evenTileD 122) (evenTileW 122) evenNodeRowE
    (evenGroup (evenTileRow 122))
    (tileInput angular evenGroup (evenTileRow 122) (evenTileL 122) (evenTileIdx 122)))

/-- Tile `122` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile122_cert : evenTile122 =
    tileCert gNode (evenTileS 122) (evenTileD 122) (evenTileW 122) evenNodeRowE
    (evenGroup (evenTileRow 122))
    (tileInput angular evenGroup (evenTileRow 122) (evenTileL 122) (evenTileIdx 122)) ∧
    tileCheck angular (evenTileL 122) (evenTileW 122)
      (evenGroup (evenTileRow 122)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 122)))
      evenTile122 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `123` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile123 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 123) (evenTileD 123) (evenTileW 123) evenNodeRowE
    (evenGroup (evenTileRow 123))
    (tileInput angular evenGroup (evenTileRow 123) (evenTileL 123) (evenTileIdx 123)))

/-- Tile `123` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile123_cert : evenTile123 =
    tileCert gNode (evenTileS 123) (evenTileD 123) (evenTileW 123) evenNodeRowE
    (evenGroup (evenTileRow 123))
    (tileInput angular evenGroup (evenTileRow 123) (evenTileL 123) (evenTileIdx 123)) ∧
    tileCheck angular (evenTileL 123) (evenTileW 123)
      (evenGroup (evenTileRow 123)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 123)))
      evenTile123 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `124` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile124 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 124) (evenTileD 124) (evenTileW 124) evenNodeRowE
    (evenGroup (evenTileRow 124))
    (tileInput angular evenGroup (evenTileRow 124) (evenTileL 124) (evenTileIdx 124)))

/-- Tile `124` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile124_cert : evenTile124 =
    tileCert gNode (evenTileS 124) (evenTileD 124) (evenTileW 124) evenNodeRowE
    (evenGroup (evenTileRow 124))
    (tileInput angular evenGroup (evenTileRow 124) (evenTileL 124) (evenTileIdx 124)) ∧
    tileCheck angular (evenTileL 124) (evenTileW 124)
      (evenGroup (evenTileRow 124)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 124)))
      evenTile124 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `125` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile125 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 125) (evenTileD 125) (evenTileW 125) evenNodeRowE
    (evenGroup (evenTileRow 125))
    (tileInput angular evenGroup (evenTileRow 125) (evenTileL 125) (evenTileIdx 125)))

/-- Tile `125` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile125_cert : evenTile125 =
    tileCert gNode (evenTileS 125) (evenTileD 125) (evenTileW 125) evenNodeRowE
    (evenGroup (evenTileRow 125))
    (tileInput angular evenGroup (evenTileRow 125) (evenTileL 125) (evenTileIdx 125)) ∧
    tileCheck angular (evenTileL 125) (evenTileW 125)
      (evenGroup (evenTileRow 125)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 125)))
      evenTile125 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `126` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile126 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 126) (evenTileD 126) (evenTileW 126) evenNodeRowE
    (evenGroup (evenTileRow 126))
    (tileInput angular evenGroup (evenTileRow 126) (evenTileL 126) (evenTileIdx 126)))

/-- Tile `126` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile126_cert : evenTile126 =
    tileCert gNode (evenTileS 126) (evenTileD 126) (evenTileW 126) evenNodeRowE
    (evenGroup (evenTileRow 126))
    (tileInput angular evenGroup (evenTileRow 126) (evenTileL 126) (evenTileIdx 126)) ∧
    tileCheck angular (evenTileL 126) (evenTileW 126)
      (evenGroup (evenTileRow 126)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 126)))
      evenTile126 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `127` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile127 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 127) (evenTileD 127) (evenTileW 127) evenNodeRowE
    (evenGroup (evenTileRow 127))
    (tileInput angular evenGroup (evenTileRow 127) (evenTileL 127) (evenTileIdx 127)))

/-- Tile `127` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile127_cert : evenTile127 =
    tileCert gNode (evenTileS 127) (evenTileD 127) (evenTileW 127) evenNodeRowE
    (evenGroup (evenTileRow 127))
    (tileInput angular evenGroup (evenTileRow 127) (evenTileL 127) (evenTileIdx 127)) ∧
    tileCheck angular (evenTileL 127) (evenTileW 127)
      (evenGroup (evenTileRow 127)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 127)))
      evenTile127 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
