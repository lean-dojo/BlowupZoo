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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part9
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 140 to 152 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile140_cert` to `evenTile152_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `140` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile140 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 140) (evenTileD 140) (evenTileW 140) evenNodeRowE
    (evenGroup (evenTileRow 140))
    (tileInput angular evenGroup (evenTileRow 140) (evenTileL 140) (evenTileIdx 140)))

/-- Tile `140` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile140_cert : evenTile140 =
    tileCert gNode (evenTileS 140) (evenTileD 140) (evenTileW 140) evenNodeRowE
    (evenGroup (evenTileRow 140))
    (tileInput angular evenGroup (evenTileRow 140) (evenTileL 140) (evenTileIdx 140)) ∧
    tileCheck angular (evenTileL 140) (evenTileW 140)
      (evenGroup (evenTileRow 140)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 140)))
      evenTile140 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `141` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile141 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 141) (evenTileD 141) (evenTileW 141) evenNodeRowE
    (evenGroup (evenTileRow 141))
    (tileInput angular evenGroup (evenTileRow 141) (evenTileL 141) (evenTileIdx 141)))

/-- Tile `141` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile141_cert : evenTile141 =
    tileCert gNode (evenTileS 141) (evenTileD 141) (evenTileW 141) evenNodeRowE
    (evenGroup (evenTileRow 141))
    (tileInput angular evenGroup (evenTileRow 141) (evenTileL 141) (evenTileIdx 141)) ∧
    tileCheck angular (evenTileL 141) (evenTileW 141)
      (evenGroup (evenTileRow 141)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 141)))
      evenTile141 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `142` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile142 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 142) (evenTileD 142) (evenTileW 142) evenNodeRowE
    (evenGroup (evenTileRow 142))
    (tileInput angular evenGroup (evenTileRow 142) (evenTileL 142) (evenTileIdx 142)))

/-- Tile `142` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile142_cert : evenTile142 =
    tileCert gNode (evenTileS 142) (evenTileD 142) (evenTileW 142) evenNodeRowE
    (evenGroup (evenTileRow 142))
    (tileInput angular evenGroup (evenTileRow 142) (evenTileL 142) (evenTileIdx 142)) ∧
    tileCheck angular (evenTileL 142) (evenTileW 142)
      (evenGroup (evenTileRow 142)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 142)))
      evenTile142 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `143` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile143 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 143) (evenTileD 143) (evenTileW 143) evenNodeRowE
    (evenGroup (evenTileRow 143))
    (tileInput angular evenGroup (evenTileRow 143) (evenTileL 143) (evenTileIdx 143)))

/-- Tile `143` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile143_cert : evenTile143 =
    tileCert gNode (evenTileS 143) (evenTileD 143) (evenTileW 143) evenNodeRowE
    (evenGroup (evenTileRow 143))
    (tileInput angular evenGroup (evenTileRow 143) (evenTileL 143) (evenTileIdx 143)) ∧
    tileCheck angular (evenTileL 143) (evenTileW 143)
      (evenGroup (evenTileRow 143)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 143)))
      evenTile143 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `144` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile144 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 144) (evenTileD 144) (evenTileW 144) evenNodeRowE
    (evenGroup (evenTileRow 144))
    (tileInput angular evenGroup (evenTileRow 144) (evenTileL 144) (evenTileIdx 144)))

/-- Tile `144` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile144_cert : evenTile144 =
    tileCert gNode (evenTileS 144) (evenTileD 144) (evenTileW 144) evenNodeRowE
    (evenGroup (evenTileRow 144))
    (tileInput angular evenGroup (evenTileRow 144) (evenTileL 144) (evenTileIdx 144)) ∧
    tileCheck angular (evenTileL 144) (evenTileW 144)
      (evenGroup (evenTileRow 144)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 144)))
      evenTile144 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `145` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile145 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 145) (evenTileD 145) (evenTileW 145) evenNodeRowE
    (evenGroup (evenTileRow 145))
    (tileInput angular evenGroup (evenTileRow 145) (evenTileL 145) (evenTileIdx 145)))

/-- Tile `145` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile145_cert : evenTile145 =
    tileCert gNode (evenTileS 145) (evenTileD 145) (evenTileW 145) evenNodeRowE
    (evenGroup (evenTileRow 145))
    (tileInput angular evenGroup (evenTileRow 145) (evenTileL 145) (evenTileIdx 145)) ∧
    tileCheck angular (evenTileL 145) (evenTileW 145)
      (evenGroup (evenTileRow 145)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 145)))
      evenTile145 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `146` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile146 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 146) (evenTileD 146) (evenTileW 146) evenNodeRowE
    (evenGroup (evenTileRow 146))
    (tileInput angular evenGroup (evenTileRow 146) (evenTileL 146) (evenTileIdx 146)))

/-- Tile `146` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile146_cert : evenTile146 =
    tileCert gNode (evenTileS 146) (evenTileD 146) (evenTileW 146) evenNodeRowE
    (evenGroup (evenTileRow 146))
    (tileInput angular evenGroup (evenTileRow 146) (evenTileL 146) (evenTileIdx 146)) ∧
    tileCheck angular (evenTileL 146) (evenTileW 146)
      (evenGroup (evenTileRow 146)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 146)))
      evenTile146 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `147` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile147 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 147) (evenTileD 147) (evenTileW 147) evenNodeRowE
    (evenGroup (evenTileRow 147))
    (tileInput angular evenGroup (evenTileRow 147) (evenTileL 147) (evenTileIdx 147)))

/-- Tile `147` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile147_cert : evenTile147 =
    tileCert gNode (evenTileS 147) (evenTileD 147) (evenTileW 147) evenNodeRowE
    (evenGroup (evenTileRow 147))
    (tileInput angular evenGroup (evenTileRow 147) (evenTileL 147) (evenTileIdx 147)) ∧
    tileCheck angular (evenTileL 147) (evenTileW 147)
      (evenGroup (evenTileRow 147)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 147)))
      evenTile147 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `148` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile148 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 148) (evenTileD 148) (evenTileW 148) evenNodeRowE
    (evenGroup (evenTileRow 148))
    (tileInput angular evenGroup (evenTileRow 148) (evenTileL 148) (evenTileIdx 148)))

/-- Tile `148` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile148_cert : evenTile148 =
    tileCert gNode (evenTileS 148) (evenTileD 148) (evenTileW 148) evenNodeRowE
    (evenGroup (evenTileRow 148))
    (tileInput angular evenGroup (evenTileRow 148) (evenTileL 148) (evenTileIdx 148)) ∧
    tileCheck angular (evenTileL 148) (evenTileW 148)
      (evenGroup (evenTileRow 148)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 148)))
      evenTile148 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `149` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile149 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 149) (evenTileD 149) (evenTileW 149) evenNodeRowE
    (evenGroup (evenTileRow 149))
    (tileInput angular evenGroup (evenTileRow 149) (evenTileL 149) (evenTileIdx 149)))

/-- Tile `149` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile149_cert : evenTile149 =
    tileCert gNode (evenTileS 149) (evenTileD 149) (evenTileW 149) evenNodeRowE
    (evenGroup (evenTileRow 149))
    (tileInput angular evenGroup (evenTileRow 149) (evenTileL 149) (evenTileIdx 149)) ∧
    tileCheck angular (evenTileL 149) (evenTileW 149)
      (evenGroup (evenTileRow 149)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 149)))
      evenTile149 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `150` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile150 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 150) (evenTileD 150) (evenTileW 150) evenNodeRowE
    (evenGroup (evenTileRow 150))
    (tileInput angular evenGroup (evenTileRow 150) (evenTileL 150) (evenTileIdx 150)))

/-- Tile `150` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile150_cert : evenTile150 =
    tileCert gNode (evenTileS 150) (evenTileD 150) (evenTileW 150) evenNodeRowE
    (evenGroup (evenTileRow 150))
    (tileInput angular evenGroup (evenTileRow 150) (evenTileL 150) (evenTileIdx 150)) ∧
    tileCheck angular (evenTileL 150) (evenTileW 150)
      (evenGroup (evenTileRow 150)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 150)))
      evenTile150 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `151` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile151 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 151) (evenTileD 151) (evenTileW 151) evenNodeRowE
    (evenGroup (evenTileRow 151))
    (tileInput angular evenGroup (evenTileRow 151) (evenTileL 151) (evenTileIdx 151)))

/-- Tile `151` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile151_cert : evenTile151 =
    tileCert gNode (evenTileS 151) (evenTileD 151) (evenTileW 151) evenNodeRowE
    (evenGroup (evenTileRow 151))
    (tileInput angular evenGroup (evenTileRow 151) (evenTileL 151) (evenTileIdx 151)) ∧
    tileCheck angular (evenTileL 151) (evenTileW 151)
      (evenGroup (evenTileRow 151)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 151)))
      evenTile151 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `152` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile152 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 152) (evenTileD 152) (evenTileW 152) evenNodeRowE
    (evenGroup (evenTileRow 152))
    (tileInput angular evenGroup (evenTileRow 152) (evenTileL 152) (evenTileIdx 152)))

/-- Tile `152` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile152_cert : evenTile152 =
    tileCert gNode (evenTileS 152) (evenTileD 152) (evenTileW 152) evenNodeRowE
    (evenGroup (evenTileRow 152))
    (tileInput angular evenGroup (evenTileRow 152) (evenTileL 152) (evenTileIdx 152)) ∧
    tileCheck angular (evenTileL 152) (evenTileW 152)
      (evenGroup (evenTileRow 152)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 152)))
      evenTile152 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
