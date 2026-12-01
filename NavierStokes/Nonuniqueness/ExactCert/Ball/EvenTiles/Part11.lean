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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part8
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 128 to 139 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile128_cert` to `evenTile139_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `128` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile128 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 128) (evenTileD 128) (evenTileW 128) evenNodeRowE
    (evenGroup (evenTileRow 128))
    (tileInput angular evenGroup (evenTileRow 128) (evenTileL 128) (evenTileIdx 128)))

/-- Tile `128` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile128_cert : evenTile128 =
    tileCert gNode (evenTileS 128) (evenTileD 128) (evenTileW 128) evenNodeRowE
    (evenGroup (evenTileRow 128))
    (tileInput angular evenGroup (evenTileRow 128) (evenTileL 128) (evenTileIdx 128)) ∧
    tileCheck angular (evenTileL 128) (evenTileW 128)
      (evenGroup (evenTileRow 128)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 128)))
      evenTile128 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `129` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile129 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 129) (evenTileD 129) (evenTileW 129) evenNodeRowE
    (evenGroup (evenTileRow 129))
    (tileInput angular evenGroup (evenTileRow 129) (evenTileL 129) (evenTileIdx 129)))

/-- Tile `129` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile129_cert : evenTile129 =
    tileCert gNode (evenTileS 129) (evenTileD 129) (evenTileW 129) evenNodeRowE
    (evenGroup (evenTileRow 129))
    (tileInput angular evenGroup (evenTileRow 129) (evenTileL 129) (evenTileIdx 129)) ∧
    tileCheck angular (evenTileL 129) (evenTileW 129)
      (evenGroup (evenTileRow 129)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 129)))
      evenTile129 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `130` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile130 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 130) (evenTileD 130) (evenTileW 130) evenNodeRowE
    (evenGroup (evenTileRow 130))
    (tileInput angular evenGroup (evenTileRow 130) (evenTileL 130) (evenTileIdx 130)))

/-- Tile `130` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile130_cert : evenTile130 =
    tileCert gNode (evenTileS 130) (evenTileD 130) (evenTileW 130) evenNodeRowE
    (evenGroup (evenTileRow 130))
    (tileInput angular evenGroup (evenTileRow 130) (evenTileL 130) (evenTileIdx 130)) ∧
    tileCheck angular (evenTileL 130) (evenTileW 130)
      (evenGroup (evenTileRow 130)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 130)))
      evenTile130 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `131` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile131 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 131) (evenTileD 131) (evenTileW 131) evenNodeRowE
    (evenGroup (evenTileRow 131))
    (tileInput angular evenGroup (evenTileRow 131) (evenTileL 131) (evenTileIdx 131)))

/-- Tile `131` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile131_cert : evenTile131 =
    tileCert gNode (evenTileS 131) (evenTileD 131) (evenTileW 131) evenNodeRowE
    (evenGroup (evenTileRow 131))
    (tileInput angular evenGroup (evenTileRow 131) (evenTileL 131) (evenTileIdx 131)) ∧
    tileCheck angular (evenTileL 131) (evenTileW 131)
      (evenGroup (evenTileRow 131)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 131)))
      evenTile131 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `132` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile132 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 132) (evenTileD 132) (evenTileW 132) evenNodeRowE
    (evenGroup (evenTileRow 132))
    (tileInput angular evenGroup (evenTileRow 132) (evenTileL 132) (evenTileIdx 132)))

/-- Tile `132` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile132_cert : evenTile132 =
    tileCert gNode (evenTileS 132) (evenTileD 132) (evenTileW 132) evenNodeRowE
    (evenGroup (evenTileRow 132))
    (tileInput angular evenGroup (evenTileRow 132) (evenTileL 132) (evenTileIdx 132)) ∧
    tileCheck angular (evenTileL 132) (evenTileW 132)
      (evenGroup (evenTileRow 132)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 132)))
      evenTile132 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `133` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile133 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 133) (evenTileD 133) (evenTileW 133) evenNodeRowE
    (evenGroup (evenTileRow 133))
    (tileInput angular evenGroup (evenTileRow 133) (evenTileL 133) (evenTileIdx 133)))

/-- Tile `133` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile133_cert : evenTile133 =
    tileCert gNode (evenTileS 133) (evenTileD 133) (evenTileW 133) evenNodeRowE
    (evenGroup (evenTileRow 133))
    (tileInput angular evenGroup (evenTileRow 133) (evenTileL 133) (evenTileIdx 133)) ∧
    tileCheck angular (evenTileL 133) (evenTileW 133)
      (evenGroup (evenTileRow 133)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 133)))
      evenTile133 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `134` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile134 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 134) (evenTileD 134) (evenTileW 134) evenNodeRowE
    (evenGroup (evenTileRow 134))
    (tileInput angular evenGroup (evenTileRow 134) (evenTileL 134) (evenTileIdx 134)))

/-- Tile `134` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile134_cert : evenTile134 =
    tileCert gNode (evenTileS 134) (evenTileD 134) (evenTileW 134) evenNodeRowE
    (evenGroup (evenTileRow 134))
    (tileInput angular evenGroup (evenTileRow 134) (evenTileL 134) (evenTileIdx 134)) ∧
    tileCheck angular (evenTileL 134) (evenTileW 134)
      (evenGroup (evenTileRow 134)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 134)))
      evenTile134 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `135` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile135 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 135) (evenTileD 135) (evenTileW 135) evenNodeRowE
    (evenGroup (evenTileRow 135))
    (tileInput angular evenGroup (evenTileRow 135) (evenTileL 135) (evenTileIdx 135)))

/-- Tile `135` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile135_cert : evenTile135 =
    tileCert gNode (evenTileS 135) (evenTileD 135) (evenTileW 135) evenNodeRowE
    (evenGroup (evenTileRow 135))
    (tileInput angular evenGroup (evenTileRow 135) (evenTileL 135) (evenTileIdx 135)) ∧
    tileCheck angular (evenTileL 135) (evenTileW 135)
      (evenGroup (evenTileRow 135)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 135)))
      evenTile135 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `136` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile136 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 136) (evenTileD 136) (evenTileW 136) evenNodeRowE
    (evenGroup (evenTileRow 136))
    (tileInput angular evenGroup (evenTileRow 136) (evenTileL 136) (evenTileIdx 136)))

/-- Tile `136` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile136_cert : evenTile136 =
    tileCert gNode (evenTileS 136) (evenTileD 136) (evenTileW 136) evenNodeRowE
    (evenGroup (evenTileRow 136))
    (tileInput angular evenGroup (evenTileRow 136) (evenTileL 136) (evenTileIdx 136)) ∧
    tileCheck angular (evenTileL 136) (evenTileW 136)
      (evenGroup (evenTileRow 136)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 136)))
      evenTile136 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `137` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile137 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 137) (evenTileD 137) (evenTileW 137) evenNodeRowE
    (evenGroup (evenTileRow 137))
    (tileInput angular evenGroup (evenTileRow 137) (evenTileL 137) (evenTileIdx 137)))

/-- Tile `137` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile137_cert : evenTile137 =
    tileCert gNode (evenTileS 137) (evenTileD 137) (evenTileW 137) evenNodeRowE
    (evenGroup (evenTileRow 137))
    (tileInput angular evenGroup (evenTileRow 137) (evenTileL 137) (evenTileIdx 137)) ∧
    tileCheck angular (evenTileL 137) (evenTileW 137)
      (evenGroup (evenTileRow 137)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 137)))
      evenTile137 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `138` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile138 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 138) (evenTileD 138) (evenTileW 138) evenNodeRowE
    (evenGroup (evenTileRow 138))
    (tileInput angular evenGroup (evenTileRow 138) (evenTileL 138) (evenTileIdx 138)))

/-- Tile `138` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile138_cert : evenTile138 =
    tileCert gNode (evenTileS 138) (evenTileD 138) (evenTileW 138) evenNodeRowE
    (evenGroup (evenTileRow 138))
    (tileInput angular evenGroup (evenTileRow 138) (evenTileL 138) (evenTileIdx 138)) ∧
    tileCheck angular (evenTileL 138) (evenTileW 138)
      (evenGroup (evenTileRow 138)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 138)))
      evenTile138 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `139` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile139 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 139) (evenTileD 139) (evenTileW 139) evenNodeRowE
    (evenGroup (evenTileRow 139))
    (tileInput angular evenGroup (evenTileRow 139) (evenTileL 139) (evenTileIdx 139)))

/-- Tile `139` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile139_cert : evenTile139 =
    tileCert gNode (evenTileS 139) (evenTileD 139) (evenTileW 139) evenNodeRowE
    (evenGroup (evenTileRow 139))
    (tileInput angular evenGroup (evenTileRow 139) (evenTileL 139) (evenTileIdx 139)) ∧
    tileCheck angular (evenTileL 139) (evenTileW 139)
      (evenGroup (evenTileRow 139)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 139)))
      evenTile139 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
