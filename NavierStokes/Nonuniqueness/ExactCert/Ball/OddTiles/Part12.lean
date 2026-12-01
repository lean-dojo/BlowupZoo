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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part9
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 138 to 150 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile138_cert` to `oddTile150_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `138` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile138 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 138) (oddTileD 138) (oddTileW 138) oddNodeRowE
    (oddGroup (oddTileRow 138))
    (tileInput angular oddGroup (oddTileRow 138) (oddTileL 138) (oddTileIdx 138)))

/-- Tile `138` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile138_cert : oddTile138 =
    tileCert gNode (oddTileS 138) (oddTileD 138) (oddTileW 138) oddNodeRowE
    (oddGroup (oddTileRow 138))
    (tileInput angular oddGroup (oddTileRow 138) (oddTileL 138) (oddTileIdx 138)) ∧
    tileCheck angular (oddTileL 138) (oddTileW 138)
      (oddGroup (oddTileRow 138)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 138)))
      oddTile138 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `139` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile139 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 139) (oddTileD 139) (oddTileW 139) oddNodeRowE
    (oddGroup (oddTileRow 139))
    (tileInput angular oddGroup (oddTileRow 139) (oddTileL 139) (oddTileIdx 139)))

/-- Tile `139` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile139_cert : oddTile139 =
    tileCert gNode (oddTileS 139) (oddTileD 139) (oddTileW 139) oddNodeRowE
    (oddGroup (oddTileRow 139))
    (tileInput angular oddGroup (oddTileRow 139) (oddTileL 139) (oddTileIdx 139)) ∧
    tileCheck angular (oddTileL 139) (oddTileW 139)
      (oddGroup (oddTileRow 139)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 139)))
      oddTile139 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `140` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile140 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 140) (oddTileD 140) (oddTileW 140) oddNodeRowE
    (oddGroup (oddTileRow 140))
    (tileInput angular oddGroup (oddTileRow 140) (oddTileL 140) (oddTileIdx 140)))

/-- Tile `140` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile140_cert : oddTile140 =
    tileCert gNode (oddTileS 140) (oddTileD 140) (oddTileW 140) oddNodeRowE
    (oddGroup (oddTileRow 140))
    (tileInput angular oddGroup (oddTileRow 140) (oddTileL 140) (oddTileIdx 140)) ∧
    tileCheck angular (oddTileL 140) (oddTileW 140)
      (oddGroup (oddTileRow 140)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 140)))
      oddTile140 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `141` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile141 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 141) (oddTileD 141) (oddTileW 141) oddNodeRowE
    (oddGroup (oddTileRow 141))
    (tileInput angular oddGroup (oddTileRow 141) (oddTileL 141) (oddTileIdx 141)))

/-- Tile `141` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile141_cert : oddTile141 =
    tileCert gNode (oddTileS 141) (oddTileD 141) (oddTileW 141) oddNodeRowE
    (oddGroup (oddTileRow 141))
    (tileInput angular oddGroup (oddTileRow 141) (oddTileL 141) (oddTileIdx 141)) ∧
    tileCheck angular (oddTileL 141) (oddTileW 141)
      (oddGroup (oddTileRow 141)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 141)))
      oddTile141 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `142` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile142 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 142) (oddTileD 142) (oddTileW 142) oddNodeRowE
    (oddGroup (oddTileRow 142))
    (tileInput angular oddGroup (oddTileRow 142) (oddTileL 142) (oddTileIdx 142)))

/-- Tile `142` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile142_cert : oddTile142 =
    tileCert gNode (oddTileS 142) (oddTileD 142) (oddTileW 142) oddNodeRowE
    (oddGroup (oddTileRow 142))
    (tileInput angular oddGroup (oddTileRow 142) (oddTileL 142) (oddTileIdx 142)) ∧
    tileCheck angular (oddTileL 142) (oddTileW 142)
      (oddGroup (oddTileRow 142)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 142)))
      oddTile142 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `143` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile143 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 143) (oddTileD 143) (oddTileW 143) oddNodeRowE
    (oddGroup (oddTileRow 143))
    (tileInput angular oddGroup (oddTileRow 143) (oddTileL 143) (oddTileIdx 143)))

/-- Tile `143` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile143_cert : oddTile143 =
    tileCert gNode (oddTileS 143) (oddTileD 143) (oddTileW 143) oddNodeRowE
    (oddGroup (oddTileRow 143))
    (tileInput angular oddGroup (oddTileRow 143) (oddTileL 143) (oddTileIdx 143)) ∧
    tileCheck angular (oddTileL 143) (oddTileW 143)
      (oddGroup (oddTileRow 143)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 143)))
      oddTile143 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `144` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile144 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 144) (oddTileD 144) (oddTileW 144) oddNodeRowE
    (oddGroup (oddTileRow 144))
    (tileInput angular oddGroup (oddTileRow 144) (oddTileL 144) (oddTileIdx 144)))

/-- Tile `144` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile144_cert : oddTile144 =
    tileCert gNode (oddTileS 144) (oddTileD 144) (oddTileW 144) oddNodeRowE
    (oddGroup (oddTileRow 144))
    (tileInput angular oddGroup (oddTileRow 144) (oddTileL 144) (oddTileIdx 144)) ∧
    tileCheck angular (oddTileL 144) (oddTileW 144)
      (oddGroup (oddTileRow 144)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 144)))
      oddTile144 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `145` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile145 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 145) (oddTileD 145) (oddTileW 145) oddNodeRowE
    (oddGroup (oddTileRow 145))
    (tileInput angular oddGroup (oddTileRow 145) (oddTileL 145) (oddTileIdx 145)))

/-- Tile `145` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile145_cert : oddTile145 =
    tileCert gNode (oddTileS 145) (oddTileD 145) (oddTileW 145) oddNodeRowE
    (oddGroup (oddTileRow 145))
    (tileInput angular oddGroup (oddTileRow 145) (oddTileL 145) (oddTileIdx 145)) ∧
    tileCheck angular (oddTileL 145) (oddTileW 145)
      (oddGroup (oddTileRow 145)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 145)))
      oddTile145 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `146` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile146 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 146) (oddTileD 146) (oddTileW 146) oddNodeRowE
    (oddGroup (oddTileRow 146))
    (tileInput angular oddGroup (oddTileRow 146) (oddTileL 146) (oddTileIdx 146)))

/-- Tile `146` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile146_cert : oddTile146 =
    tileCert gNode (oddTileS 146) (oddTileD 146) (oddTileW 146) oddNodeRowE
    (oddGroup (oddTileRow 146))
    (tileInput angular oddGroup (oddTileRow 146) (oddTileL 146) (oddTileIdx 146)) ∧
    tileCheck angular (oddTileL 146) (oddTileW 146)
      (oddGroup (oddTileRow 146)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 146)))
      oddTile146 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `147` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile147 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 147) (oddTileD 147) (oddTileW 147) oddNodeRowE
    (oddGroup (oddTileRow 147))
    (tileInput angular oddGroup (oddTileRow 147) (oddTileL 147) (oddTileIdx 147)))

/-- Tile `147` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile147_cert : oddTile147 =
    tileCert gNode (oddTileS 147) (oddTileD 147) (oddTileW 147) oddNodeRowE
    (oddGroup (oddTileRow 147))
    (tileInput angular oddGroup (oddTileRow 147) (oddTileL 147) (oddTileIdx 147)) ∧
    tileCheck angular (oddTileL 147) (oddTileW 147)
      (oddGroup (oddTileRow 147)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 147)))
      oddTile147 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `148` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile148 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 148) (oddTileD 148) (oddTileW 148) oddNodeRowE
    (oddGroup (oddTileRow 148))
    (tileInput angular oddGroup (oddTileRow 148) (oddTileL 148) (oddTileIdx 148)))

/-- Tile `148` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile148_cert : oddTile148 =
    tileCert gNode (oddTileS 148) (oddTileD 148) (oddTileW 148) oddNodeRowE
    (oddGroup (oddTileRow 148))
    (tileInput angular oddGroup (oddTileRow 148) (oddTileL 148) (oddTileIdx 148)) ∧
    tileCheck angular (oddTileL 148) (oddTileW 148)
      (oddGroup (oddTileRow 148)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 148)))
      oddTile148 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `149` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile149 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 149) (oddTileD 149) (oddTileW 149) oddNodeRowE
    (oddGroup (oddTileRow 149))
    (tileInput angular oddGroup (oddTileRow 149) (oddTileL 149) (oddTileIdx 149)))

/-- Tile `149` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile149_cert : oddTile149 =
    tileCert gNode (oddTileS 149) (oddTileD 149) (oddTileW 149) oddNodeRowE
    (oddGroup (oddTileRow 149))
    (tileInput angular oddGroup (oddTileRow 149) (oddTileL 149) (oddTileIdx 149)) ∧
    tileCheck angular (oddTileL 149) (oddTileW 149)
      (oddGroup (oddTileRow 149)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 149)))
      oddTile149 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `150` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile150 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 150) (oddTileD 150) (oddTileW 150) oddNodeRowE
    (oddGroup (oddTileRow 150))
    (tileInput angular oddGroup (oddTileRow 150) (oddTileL 150) (oddTileIdx 150)))

/-- Tile `150` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile150_cert : oddTile150 =
    tileCert gNode (oddTileS 150) (oddTileD 150) (oddTileW 150) oddNodeRowE
    (oddGroup (oddTileRow 150))
    (tileInput angular oddGroup (oddTileRow 150) (oddTileL 150) (oddTileIdx 150)) ∧
    tileCheck angular (oddTileL 150) (oddTileW 150)
      (oddGroup (oddTileRow 150)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 150)))
      oddTile150 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
