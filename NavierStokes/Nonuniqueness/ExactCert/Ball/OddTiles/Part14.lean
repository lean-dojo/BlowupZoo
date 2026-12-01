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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part11
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 163 to 176 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile163_cert` to `oddTile176_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `163` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile163 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 163) (oddTileD 163) (oddTileW 163) oddNodeRowE
    (oddGroup (oddTileRow 163))
    (tileInput angular oddGroup (oddTileRow 163) (oddTileL 163) (oddTileIdx 163)))

/-- Tile `163` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile163_cert : oddTile163 =
    tileCert gNode (oddTileS 163) (oddTileD 163) (oddTileW 163) oddNodeRowE
    (oddGroup (oddTileRow 163))
    (tileInput angular oddGroup (oddTileRow 163) (oddTileL 163) (oddTileIdx 163)) ∧
    tileCheck angular (oddTileL 163) (oddTileW 163)
      (oddGroup (oddTileRow 163)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 163)))
      oddTile163 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `164` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile164 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 164) (oddTileD 164) (oddTileW 164) oddNodeRowE
    (oddGroup (oddTileRow 164))
    (tileInput angular oddGroup (oddTileRow 164) (oddTileL 164) (oddTileIdx 164)))

/-- Tile `164` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile164_cert : oddTile164 =
    tileCert gNode (oddTileS 164) (oddTileD 164) (oddTileW 164) oddNodeRowE
    (oddGroup (oddTileRow 164))
    (tileInput angular oddGroup (oddTileRow 164) (oddTileL 164) (oddTileIdx 164)) ∧
    tileCheck angular (oddTileL 164) (oddTileW 164)
      (oddGroup (oddTileRow 164)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 164)))
      oddTile164 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `165` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile165 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 165) (oddTileD 165) (oddTileW 165) oddNodeRowE
    (oddGroup (oddTileRow 165))
    (tileInput angular oddGroup (oddTileRow 165) (oddTileL 165) (oddTileIdx 165)))

/-- Tile `165` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile165_cert : oddTile165 =
    tileCert gNode (oddTileS 165) (oddTileD 165) (oddTileW 165) oddNodeRowE
    (oddGroup (oddTileRow 165))
    (tileInput angular oddGroup (oddTileRow 165) (oddTileL 165) (oddTileIdx 165)) ∧
    tileCheck angular (oddTileL 165) (oddTileW 165)
      (oddGroup (oddTileRow 165)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 165)))
      oddTile165 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `166` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile166 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 166) (oddTileD 166) (oddTileW 166) oddNodeRowE
    (oddGroup (oddTileRow 166))
    (tileInput angular oddGroup (oddTileRow 166) (oddTileL 166) (oddTileIdx 166)))

/-- Tile `166` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile166_cert : oddTile166 =
    tileCert gNode (oddTileS 166) (oddTileD 166) (oddTileW 166) oddNodeRowE
    (oddGroup (oddTileRow 166))
    (tileInput angular oddGroup (oddTileRow 166) (oddTileL 166) (oddTileIdx 166)) ∧
    tileCheck angular (oddTileL 166) (oddTileW 166)
      (oddGroup (oddTileRow 166)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 166)))
      oddTile166 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `167` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile167 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 167) (oddTileD 167) (oddTileW 167) oddNodeRowE
    (oddGroup (oddTileRow 167))
    (tileInput angular oddGroup (oddTileRow 167) (oddTileL 167) (oddTileIdx 167)))

/-- Tile `167` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile167_cert : oddTile167 =
    tileCert gNode (oddTileS 167) (oddTileD 167) (oddTileW 167) oddNodeRowE
    (oddGroup (oddTileRow 167))
    (tileInput angular oddGroup (oddTileRow 167) (oddTileL 167) (oddTileIdx 167)) ∧
    tileCheck angular (oddTileL 167) (oddTileW 167)
      (oddGroup (oddTileRow 167)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 167)))
      oddTile167 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `168` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile168 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 168) (oddTileD 168) (oddTileW 168) oddNodeRowE
    (oddGroup (oddTileRow 168))
    (tileInput angular oddGroup (oddTileRow 168) (oddTileL 168) (oddTileIdx 168)))

/-- Tile `168` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile168_cert : oddTile168 =
    tileCert gNode (oddTileS 168) (oddTileD 168) (oddTileW 168) oddNodeRowE
    (oddGroup (oddTileRow 168))
    (tileInput angular oddGroup (oddTileRow 168) (oddTileL 168) (oddTileIdx 168)) ∧
    tileCheck angular (oddTileL 168) (oddTileW 168)
      (oddGroup (oddTileRow 168)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 168)))
      oddTile168 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `169` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile169 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 169) (oddTileD 169) (oddTileW 169) oddNodeRowE
    (oddGroup (oddTileRow 169))
    (tileInput angular oddGroup (oddTileRow 169) (oddTileL 169) (oddTileIdx 169)))

/-- Tile `169` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile169_cert : oddTile169 =
    tileCert gNode (oddTileS 169) (oddTileD 169) (oddTileW 169) oddNodeRowE
    (oddGroup (oddTileRow 169))
    (tileInput angular oddGroup (oddTileRow 169) (oddTileL 169) (oddTileIdx 169)) ∧
    tileCheck angular (oddTileL 169) (oddTileW 169)
      (oddGroup (oddTileRow 169)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 169)))
      oddTile169 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `170` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile170 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 170) (oddTileD 170) (oddTileW 170) oddNodeRowE
    (oddGroup (oddTileRow 170))
    (tileInput angular oddGroup (oddTileRow 170) (oddTileL 170) (oddTileIdx 170)))

/-- Tile `170` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile170_cert : oddTile170 =
    tileCert gNode (oddTileS 170) (oddTileD 170) (oddTileW 170) oddNodeRowE
    (oddGroup (oddTileRow 170))
    (tileInput angular oddGroup (oddTileRow 170) (oddTileL 170) (oddTileIdx 170)) ∧
    tileCheck angular (oddTileL 170) (oddTileW 170)
      (oddGroup (oddTileRow 170)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 170)))
      oddTile170 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `171` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile171 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 171) (oddTileD 171) (oddTileW 171) oddNodeRowE
    (oddGroup (oddTileRow 171))
    (tileInput angular oddGroup (oddTileRow 171) (oddTileL 171) (oddTileIdx 171)))

/-- Tile `171` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile171_cert : oddTile171 =
    tileCert gNode (oddTileS 171) (oddTileD 171) (oddTileW 171) oddNodeRowE
    (oddGroup (oddTileRow 171))
    (tileInput angular oddGroup (oddTileRow 171) (oddTileL 171) (oddTileIdx 171)) ∧
    tileCheck angular (oddTileL 171) (oddTileW 171)
      (oddGroup (oddTileRow 171)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 171)))
      oddTile171 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `172` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile172 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 172) (oddTileD 172) (oddTileW 172) oddNodeRowE
    (oddGroup (oddTileRow 172))
    (tileInput angular oddGroup (oddTileRow 172) (oddTileL 172) (oddTileIdx 172)))

/-- Tile `172` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile172_cert : oddTile172 =
    tileCert gNode (oddTileS 172) (oddTileD 172) (oddTileW 172) oddNodeRowE
    (oddGroup (oddTileRow 172))
    (tileInput angular oddGroup (oddTileRow 172) (oddTileL 172) (oddTileIdx 172)) ∧
    tileCheck angular (oddTileL 172) (oddTileW 172)
      (oddGroup (oddTileRow 172)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 172)))
      oddTile172 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `173` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile173 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 173) (oddTileD 173) (oddTileW 173) oddNodeRowE
    (oddGroup (oddTileRow 173))
    (tileInput angular oddGroup (oddTileRow 173) (oddTileL 173) (oddTileIdx 173)))

/-- Tile `173` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile173_cert : oddTile173 =
    tileCert gNode (oddTileS 173) (oddTileD 173) (oddTileW 173) oddNodeRowE
    (oddGroup (oddTileRow 173))
    (tileInput angular oddGroup (oddTileRow 173) (oddTileL 173) (oddTileIdx 173)) ∧
    tileCheck angular (oddTileL 173) (oddTileW 173)
      (oddGroup (oddTileRow 173)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 173)))
      oddTile173 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `174` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile174 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 174) (oddTileD 174) (oddTileW 174) oddNodeRowE
    (oddGroup (oddTileRow 174))
    (tileInput angular oddGroup (oddTileRow 174) (oddTileL 174) (oddTileIdx 174)))

/-- Tile `174` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile174_cert : oddTile174 =
    tileCert gNode (oddTileS 174) (oddTileD 174) (oddTileW 174) oddNodeRowE
    (oddGroup (oddTileRow 174))
    (tileInput angular oddGroup (oddTileRow 174) (oddTileL 174) (oddTileIdx 174)) ∧
    tileCheck angular (oddTileL 174) (oddTileW 174)
      (oddGroup (oddTileRow 174)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 174)))
      oddTile174 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `175` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile175 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 175) (oddTileD 175) (oddTileW 175) oddNodeRowE
    (oddGroup (oddTileRow 175))
    (tileInput angular oddGroup (oddTileRow 175) (oddTileL 175) (oddTileIdx 175)))

/-- Tile `175` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile175_cert : oddTile175 =
    tileCert gNode (oddTileS 175) (oddTileD 175) (oddTileW 175) oddNodeRowE
    (oddGroup (oddTileRow 175))
    (tileInput angular oddGroup (oddTileRow 175) (oddTileL 175) (oddTileIdx 175)) ∧
    tileCheck angular (oddTileL 175) (oddTileW 175)
      (oddGroup (oddTileRow 175)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 175)))
      oddTile175 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `176` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile176 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 176) (oddTileD 176) (oddTileW 176) oddNodeRowE
    (oddGroup (oddTileRow 176))
    (tileInput angular oddGroup (oddTileRow 176) (oddTileL 176) (oddTileIdx 176)))

/-- Tile `176` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile176_cert : oddTile176 =
    tileCert gNode (oddTileS 176) (oddTileD 176) (oddTileW 176) oddNodeRowE
    (oddGroup (oddTileRow 176))
    (tileInput angular oddGroup (oddTileRow 176) (oddTileL 176) (oddTileIdx 176)) ∧
    tileCheck angular (oddTileL 176) (oddTileW 176)
      (oddGroup (oddTileRow 176)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 176)))
      oddTile176 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
