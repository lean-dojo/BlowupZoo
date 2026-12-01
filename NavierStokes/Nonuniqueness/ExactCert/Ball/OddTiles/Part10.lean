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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part7
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 115 to 126 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile115_cert` to `oddTile126_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `115` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile115 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 115) (oddTileD 115) (oddTileW 115) oddNodeRowE
    (oddGroup (oddTileRow 115))
    (tileInput angular oddGroup (oddTileRow 115) (oddTileL 115) (oddTileIdx 115)))

/-- Tile `115` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile115_cert : oddTile115 =
    tileCert gNode (oddTileS 115) (oddTileD 115) (oddTileW 115) oddNodeRowE
    (oddGroup (oddTileRow 115))
    (tileInput angular oddGroup (oddTileRow 115) (oddTileL 115) (oddTileIdx 115)) ∧
    tileCheck angular (oddTileL 115) (oddTileW 115)
      (oddGroup (oddTileRow 115)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 115)))
      oddTile115 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `116` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile116 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 116) (oddTileD 116) (oddTileW 116) oddNodeRowE
    (oddGroup (oddTileRow 116))
    (tileInput angular oddGroup (oddTileRow 116) (oddTileL 116) (oddTileIdx 116)))

/-- Tile `116` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile116_cert : oddTile116 =
    tileCert gNode (oddTileS 116) (oddTileD 116) (oddTileW 116) oddNodeRowE
    (oddGroup (oddTileRow 116))
    (tileInput angular oddGroup (oddTileRow 116) (oddTileL 116) (oddTileIdx 116)) ∧
    tileCheck angular (oddTileL 116) (oddTileW 116)
      (oddGroup (oddTileRow 116)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 116)))
      oddTile116 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `117` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile117 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 117) (oddTileD 117) (oddTileW 117) oddNodeRowE
    (oddGroup (oddTileRow 117))
    (tileInput angular oddGroup (oddTileRow 117) (oddTileL 117) (oddTileIdx 117)))

/-- Tile `117` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile117_cert : oddTile117 =
    tileCert gNode (oddTileS 117) (oddTileD 117) (oddTileW 117) oddNodeRowE
    (oddGroup (oddTileRow 117))
    (tileInput angular oddGroup (oddTileRow 117) (oddTileL 117) (oddTileIdx 117)) ∧
    tileCheck angular (oddTileL 117) (oddTileW 117)
      (oddGroup (oddTileRow 117)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 117)))
      oddTile117 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `118` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile118 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 118) (oddTileD 118) (oddTileW 118) oddNodeRowE
    (oddGroup (oddTileRow 118))
    (tileInput angular oddGroup (oddTileRow 118) (oddTileL 118) (oddTileIdx 118)))

/-- Tile `118` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile118_cert : oddTile118 =
    tileCert gNode (oddTileS 118) (oddTileD 118) (oddTileW 118) oddNodeRowE
    (oddGroup (oddTileRow 118))
    (tileInput angular oddGroup (oddTileRow 118) (oddTileL 118) (oddTileIdx 118)) ∧
    tileCheck angular (oddTileL 118) (oddTileW 118)
      (oddGroup (oddTileRow 118)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 118)))
      oddTile118 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `119` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile119 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 119) (oddTileD 119) (oddTileW 119) oddNodeRowE
    (oddGroup (oddTileRow 119))
    (tileInput angular oddGroup (oddTileRow 119) (oddTileL 119) (oddTileIdx 119)))

/-- Tile `119` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile119_cert : oddTile119 =
    tileCert gNode (oddTileS 119) (oddTileD 119) (oddTileW 119) oddNodeRowE
    (oddGroup (oddTileRow 119))
    (tileInput angular oddGroup (oddTileRow 119) (oddTileL 119) (oddTileIdx 119)) ∧
    tileCheck angular (oddTileL 119) (oddTileW 119)
      (oddGroup (oddTileRow 119)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 119)))
      oddTile119 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `120` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile120 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 120) (oddTileD 120) (oddTileW 120) oddNodeRowE
    (oddGroup (oddTileRow 120))
    (tileInput angular oddGroup (oddTileRow 120) (oddTileL 120) (oddTileIdx 120)))

/-- Tile `120` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile120_cert : oddTile120 =
    tileCert gNode (oddTileS 120) (oddTileD 120) (oddTileW 120) oddNodeRowE
    (oddGroup (oddTileRow 120))
    (tileInput angular oddGroup (oddTileRow 120) (oddTileL 120) (oddTileIdx 120)) ∧
    tileCheck angular (oddTileL 120) (oddTileW 120)
      (oddGroup (oddTileRow 120)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 120)))
      oddTile120 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `121` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile121 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 121) (oddTileD 121) (oddTileW 121) oddNodeRowE
    (oddGroup (oddTileRow 121))
    (tileInput angular oddGroup (oddTileRow 121) (oddTileL 121) (oddTileIdx 121)))

/-- Tile `121` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile121_cert : oddTile121 =
    tileCert gNode (oddTileS 121) (oddTileD 121) (oddTileW 121) oddNodeRowE
    (oddGroup (oddTileRow 121))
    (tileInput angular oddGroup (oddTileRow 121) (oddTileL 121) (oddTileIdx 121)) ∧
    tileCheck angular (oddTileL 121) (oddTileW 121)
      (oddGroup (oddTileRow 121)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 121)))
      oddTile121 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `122` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile122 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 122) (oddTileD 122) (oddTileW 122) oddNodeRowE
    (oddGroup (oddTileRow 122))
    (tileInput angular oddGroup (oddTileRow 122) (oddTileL 122) (oddTileIdx 122)))

/-- Tile `122` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile122_cert : oddTile122 =
    tileCert gNode (oddTileS 122) (oddTileD 122) (oddTileW 122) oddNodeRowE
    (oddGroup (oddTileRow 122))
    (tileInput angular oddGroup (oddTileRow 122) (oddTileL 122) (oddTileIdx 122)) ∧
    tileCheck angular (oddTileL 122) (oddTileW 122)
      (oddGroup (oddTileRow 122)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 122)))
      oddTile122 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `123` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile123 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 123) (oddTileD 123) (oddTileW 123) oddNodeRowE
    (oddGroup (oddTileRow 123))
    (tileInput angular oddGroup (oddTileRow 123) (oddTileL 123) (oddTileIdx 123)))

/-- Tile `123` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile123_cert : oddTile123 =
    tileCert gNode (oddTileS 123) (oddTileD 123) (oddTileW 123) oddNodeRowE
    (oddGroup (oddTileRow 123))
    (tileInput angular oddGroup (oddTileRow 123) (oddTileL 123) (oddTileIdx 123)) ∧
    tileCheck angular (oddTileL 123) (oddTileW 123)
      (oddGroup (oddTileRow 123)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 123)))
      oddTile123 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `124` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile124 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 124) (oddTileD 124) (oddTileW 124) oddNodeRowE
    (oddGroup (oddTileRow 124))
    (tileInput angular oddGroup (oddTileRow 124) (oddTileL 124) (oddTileIdx 124)))

/-- Tile `124` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile124_cert : oddTile124 =
    tileCert gNode (oddTileS 124) (oddTileD 124) (oddTileW 124) oddNodeRowE
    (oddGroup (oddTileRow 124))
    (tileInput angular oddGroup (oddTileRow 124) (oddTileL 124) (oddTileIdx 124)) ∧
    tileCheck angular (oddTileL 124) (oddTileW 124)
      (oddGroup (oddTileRow 124)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 124)))
      oddTile124 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `125` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile125 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 125) (oddTileD 125) (oddTileW 125) oddNodeRowE
    (oddGroup (oddTileRow 125))
    (tileInput angular oddGroup (oddTileRow 125) (oddTileL 125) (oddTileIdx 125)))

/-- Tile `125` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile125_cert : oddTile125 =
    tileCert gNode (oddTileS 125) (oddTileD 125) (oddTileW 125) oddNodeRowE
    (oddGroup (oddTileRow 125))
    (tileInput angular oddGroup (oddTileRow 125) (oddTileL 125) (oddTileIdx 125)) ∧
    tileCheck angular (oddTileL 125) (oddTileW 125)
      (oddGroup (oddTileRow 125)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 125)))
      oddTile125 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `126` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile126 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 126) (oddTileD 126) (oddTileW 126) oddNodeRowE
    (oddGroup (oddTileRow 126))
    (tileInput angular oddGroup (oddTileRow 126) (oddTileL 126) (oddTileIdx 126)))

/-- Tile `126` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile126_cert : oddTile126 =
    tileCert gNode (oddTileS 126) (oddTileD 126) (oddTileW 126) oddNodeRowE
    (oddGroup (oddTileRow 126))
    (tileInput angular oddGroup (oddTileRow 126) (oddTileL 126) (oddTileIdx 126)) ∧
    tileCheck angular (oddTileL 126) (oddTileW 126)
      (oddGroup (oddTileRow 126)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 126)))
      oddTile126 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
