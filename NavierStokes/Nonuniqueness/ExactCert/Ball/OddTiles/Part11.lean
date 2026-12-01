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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part8
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 127 to 137 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile127_cert` to `oddTile137_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `127` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile127 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 127) (oddTileD 127) (oddTileW 127) oddNodeRowE
    (oddGroup (oddTileRow 127))
    (tileInput angular oddGroup (oddTileRow 127) (oddTileL 127) (oddTileIdx 127)))

/-- Tile `127` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile127_cert : oddTile127 =
    tileCert gNode (oddTileS 127) (oddTileD 127) (oddTileW 127) oddNodeRowE
    (oddGroup (oddTileRow 127))
    (tileInput angular oddGroup (oddTileRow 127) (oddTileL 127) (oddTileIdx 127)) ∧
    tileCheck angular (oddTileL 127) (oddTileW 127)
      (oddGroup (oddTileRow 127)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 127)))
      oddTile127 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `128` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile128 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 128) (oddTileD 128) (oddTileW 128) oddNodeRowE
    (oddGroup (oddTileRow 128))
    (tileInput angular oddGroup (oddTileRow 128) (oddTileL 128) (oddTileIdx 128)))

/-- Tile `128` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile128_cert : oddTile128 =
    tileCert gNode (oddTileS 128) (oddTileD 128) (oddTileW 128) oddNodeRowE
    (oddGroup (oddTileRow 128))
    (tileInput angular oddGroup (oddTileRow 128) (oddTileL 128) (oddTileIdx 128)) ∧
    tileCheck angular (oddTileL 128) (oddTileW 128)
      (oddGroup (oddTileRow 128)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 128)))
      oddTile128 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `129` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile129 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 129) (oddTileD 129) (oddTileW 129) oddNodeRowE
    (oddGroup (oddTileRow 129))
    (tileInput angular oddGroup (oddTileRow 129) (oddTileL 129) (oddTileIdx 129)))

/-- Tile `129` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile129_cert : oddTile129 =
    tileCert gNode (oddTileS 129) (oddTileD 129) (oddTileW 129) oddNodeRowE
    (oddGroup (oddTileRow 129))
    (tileInput angular oddGroup (oddTileRow 129) (oddTileL 129) (oddTileIdx 129)) ∧
    tileCheck angular (oddTileL 129) (oddTileW 129)
      (oddGroup (oddTileRow 129)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 129)))
      oddTile129 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `130` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile130 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 130) (oddTileD 130) (oddTileW 130) oddNodeRowE
    (oddGroup (oddTileRow 130))
    (tileInput angular oddGroup (oddTileRow 130) (oddTileL 130) (oddTileIdx 130)))

/-- Tile `130` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile130_cert : oddTile130 =
    tileCert gNode (oddTileS 130) (oddTileD 130) (oddTileW 130) oddNodeRowE
    (oddGroup (oddTileRow 130))
    (tileInput angular oddGroup (oddTileRow 130) (oddTileL 130) (oddTileIdx 130)) ∧
    tileCheck angular (oddTileL 130) (oddTileW 130)
      (oddGroup (oddTileRow 130)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 130)))
      oddTile130 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `131` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile131 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 131) (oddTileD 131) (oddTileW 131) oddNodeRowE
    (oddGroup (oddTileRow 131))
    (tileInput angular oddGroup (oddTileRow 131) (oddTileL 131) (oddTileIdx 131)))

/-- Tile `131` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile131_cert : oddTile131 =
    tileCert gNode (oddTileS 131) (oddTileD 131) (oddTileW 131) oddNodeRowE
    (oddGroup (oddTileRow 131))
    (tileInput angular oddGroup (oddTileRow 131) (oddTileL 131) (oddTileIdx 131)) ∧
    tileCheck angular (oddTileL 131) (oddTileW 131)
      (oddGroup (oddTileRow 131)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 131)))
      oddTile131 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `132` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile132 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 132) (oddTileD 132) (oddTileW 132) oddNodeRowE
    (oddGroup (oddTileRow 132))
    (tileInput angular oddGroup (oddTileRow 132) (oddTileL 132) (oddTileIdx 132)))

/-- Tile `132` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile132_cert : oddTile132 =
    tileCert gNode (oddTileS 132) (oddTileD 132) (oddTileW 132) oddNodeRowE
    (oddGroup (oddTileRow 132))
    (tileInput angular oddGroup (oddTileRow 132) (oddTileL 132) (oddTileIdx 132)) ∧
    tileCheck angular (oddTileL 132) (oddTileW 132)
      (oddGroup (oddTileRow 132)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 132)))
      oddTile132 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `133` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile133 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 133) (oddTileD 133) (oddTileW 133) oddNodeRowE
    (oddGroup (oddTileRow 133))
    (tileInput angular oddGroup (oddTileRow 133) (oddTileL 133) (oddTileIdx 133)))

/-- Tile `133` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile133_cert : oddTile133 =
    tileCert gNode (oddTileS 133) (oddTileD 133) (oddTileW 133) oddNodeRowE
    (oddGroup (oddTileRow 133))
    (tileInput angular oddGroup (oddTileRow 133) (oddTileL 133) (oddTileIdx 133)) ∧
    tileCheck angular (oddTileL 133) (oddTileW 133)
      (oddGroup (oddTileRow 133)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 133)))
      oddTile133 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `134` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile134 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 134) (oddTileD 134) (oddTileW 134) oddNodeRowE
    (oddGroup (oddTileRow 134))
    (tileInput angular oddGroup (oddTileRow 134) (oddTileL 134) (oddTileIdx 134)))

/-- Tile `134` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile134_cert : oddTile134 =
    tileCert gNode (oddTileS 134) (oddTileD 134) (oddTileW 134) oddNodeRowE
    (oddGroup (oddTileRow 134))
    (tileInput angular oddGroup (oddTileRow 134) (oddTileL 134) (oddTileIdx 134)) ∧
    tileCheck angular (oddTileL 134) (oddTileW 134)
      (oddGroup (oddTileRow 134)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 134)))
      oddTile134 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `135` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile135 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 135) (oddTileD 135) (oddTileW 135) oddNodeRowE
    (oddGroup (oddTileRow 135))
    (tileInput angular oddGroup (oddTileRow 135) (oddTileL 135) (oddTileIdx 135)))

/-- Tile `135` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile135_cert : oddTile135 =
    tileCert gNode (oddTileS 135) (oddTileD 135) (oddTileW 135) oddNodeRowE
    (oddGroup (oddTileRow 135))
    (tileInput angular oddGroup (oddTileRow 135) (oddTileL 135) (oddTileIdx 135)) ∧
    tileCheck angular (oddTileL 135) (oddTileW 135)
      (oddGroup (oddTileRow 135)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 135)))
      oddTile135 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `136` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile136 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 136) (oddTileD 136) (oddTileW 136) oddNodeRowE
    (oddGroup (oddTileRow 136))
    (tileInput angular oddGroup (oddTileRow 136) (oddTileL 136) (oddTileIdx 136)))

/-- Tile `136` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile136_cert : oddTile136 =
    tileCert gNode (oddTileS 136) (oddTileD 136) (oddTileW 136) oddNodeRowE
    (oddGroup (oddTileRow 136))
    (tileInput angular oddGroup (oddTileRow 136) (oddTileL 136) (oddTileIdx 136)) ∧
    tileCheck angular (oddTileL 136) (oddTileW 136)
      (oddGroup (oddTileRow 136)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 136)))
      oddTile136 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `137` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile137 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 137) (oddTileD 137) (oddTileW 137) oddNodeRowE
    (oddGroup (oddTileRow 137))
    (tileInput angular oddGroup (oddTileRow 137) (oddTileL 137) (oddTileIdx 137)))

/-- Tile `137` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile137_cert : oddTile137 =
    tileCert gNode (oddTileS 137) (oddTileD 137) (oddTileW 137) oddNodeRowE
    (oddGroup (oddTileRow 137))
    (tileInput angular oddGroup (oddTileRow 137) (oddTileL 137) (oddTileIdx 137)) ∧
    tileCheck angular (oddTileL 137) (oddTileW 137)
      (oddGroup (oddTileRow 137)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 137)))
      oddTile137 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
