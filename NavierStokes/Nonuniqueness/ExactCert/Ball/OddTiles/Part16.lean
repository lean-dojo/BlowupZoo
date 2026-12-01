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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part13
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 192 to 211 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile192_cert` to `oddTile211_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `192` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile192 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 192) (oddTileD 192) (oddTileW 192) oddNodeRowE
    (oddGroup (oddTileRow 192))
    (tileInput angular oddGroup (oddTileRow 192) (oddTileL 192) (oddTileIdx 192)))

/-- Tile `192` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile192_cert : oddTile192 =
    tileCert gNode (oddTileS 192) (oddTileD 192) (oddTileW 192) oddNodeRowE
    (oddGroup (oddTileRow 192))
    (tileInput angular oddGroup (oddTileRow 192) (oddTileL 192) (oddTileIdx 192)) ∧
    tileCheck angular (oddTileL 192) (oddTileW 192)
      (oddGroup (oddTileRow 192)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 192)))
      oddTile192 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `193` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile193 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 193) (oddTileD 193) (oddTileW 193) oddNodeRowE
    (oddGroup (oddTileRow 193))
    (tileInput angular oddGroup (oddTileRow 193) (oddTileL 193) (oddTileIdx 193)))

/-- Tile `193` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile193_cert : oddTile193 =
    tileCert gNode (oddTileS 193) (oddTileD 193) (oddTileW 193) oddNodeRowE
    (oddGroup (oddTileRow 193))
    (tileInput angular oddGroup (oddTileRow 193) (oddTileL 193) (oddTileIdx 193)) ∧
    tileCheck angular (oddTileL 193) (oddTileW 193)
      (oddGroup (oddTileRow 193)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 193)))
      oddTile193 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `194` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile194 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 194) (oddTileD 194) (oddTileW 194) oddNodeRowE
    (oddGroup (oddTileRow 194))
    (tileInput angular oddGroup (oddTileRow 194) (oddTileL 194) (oddTileIdx 194)))

/-- Tile `194` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile194_cert : oddTile194 =
    tileCert gNode (oddTileS 194) (oddTileD 194) (oddTileW 194) oddNodeRowE
    (oddGroup (oddTileRow 194))
    (tileInput angular oddGroup (oddTileRow 194) (oddTileL 194) (oddTileIdx 194)) ∧
    tileCheck angular (oddTileL 194) (oddTileW 194)
      (oddGroup (oddTileRow 194)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 194)))
      oddTile194 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `195` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile195 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 195) (oddTileD 195) (oddTileW 195) oddNodeRowE
    (oddGroup (oddTileRow 195))
    (tileInput angular oddGroup (oddTileRow 195) (oddTileL 195) (oddTileIdx 195)))

/-- Tile `195` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile195_cert : oddTile195 =
    tileCert gNode (oddTileS 195) (oddTileD 195) (oddTileW 195) oddNodeRowE
    (oddGroup (oddTileRow 195))
    (tileInput angular oddGroup (oddTileRow 195) (oddTileL 195) (oddTileIdx 195)) ∧
    tileCheck angular (oddTileL 195) (oddTileW 195)
      (oddGroup (oddTileRow 195)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 195)))
      oddTile195 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `196` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile196 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 196) (oddTileD 196) (oddTileW 196) oddNodeRowE
    (oddGroup (oddTileRow 196))
    (tileInput angular oddGroup (oddTileRow 196) (oddTileL 196) (oddTileIdx 196)))

/-- Tile `196` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile196_cert : oddTile196 =
    tileCert gNode (oddTileS 196) (oddTileD 196) (oddTileW 196) oddNodeRowE
    (oddGroup (oddTileRow 196))
    (tileInput angular oddGroup (oddTileRow 196) (oddTileL 196) (oddTileIdx 196)) ∧
    tileCheck angular (oddTileL 196) (oddTileW 196)
      (oddGroup (oddTileRow 196)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 196)))
      oddTile196 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `197` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile197 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 197) (oddTileD 197) (oddTileW 197) oddNodeRowE
    (oddGroup (oddTileRow 197))
    (tileInput angular oddGroup (oddTileRow 197) (oddTileL 197) (oddTileIdx 197)))

/-- Tile `197` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile197_cert : oddTile197 =
    tileCert gNode (oddTileS 197) (oddTileD 197) (oddTileW 197) oddNodeRowE
    (oddGroup (oddTileRow 197))
    (tileInput angular oddGroup (oddTileRow 197) (oddTileL 197) (oddTileIdx 197)) ∧
    tileCheck angular (oddTileL 197) (oddTileW 197)
      (oddGroup (oddTileRow 197)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 197)))
      oddTile197 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `198` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile198 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 198) (oddTileD 198) (oddTileW 198) oddNodeRowE
    (oddGroup (oddTileRow 198))
    (tileInput angular oddGroup (oddTileRow 198) (oddTileL 198) (oddTileIdx 198)))

/-- Tile `198` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile198_cert : oddTile198 =
    tileCert gNode (oddTileS 198) (oddTileD 198) (oddTileW 198) oddNodeRowE
    (oddGroup (oddTileRow 198))
    (tileInput angular oddGroup (oddTileRow 198) (oddTileL 198) (oddTileIdx 198)) ∧
    tileCheck angular (oddTileL 198) (oddTileW 198)
      (oddGroup (oddTileRow 198)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 198)))
      oddTile198 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `199` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile199 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 199) (oddTileD 199) (oddTileW 199) oddNodeRowE
    (oddGroup (oddTileRow 199))
    (tileInput angular oddGroup (oddTileRow 199) (oddTileL 199) (oddTileIdx 199)))

/-- Tile `199` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile199_cert : oddTile199 =
    tileCert gNode (oddTileS 199) (oddTileD 199) (oddTileW 199) oddNodeRowE
    (oddGroup (oddTileRow 199))
    (tileInput angular oddGroup (oddTileRow 199) (oddTileL 199) (oddTileIdx 199)) ∧
    tileCheck angular (oddTileL 199) (oddTileW 199)
      (oddGroup (oddTileRow 199)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 199)))
      oddTile199 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `200` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile200 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 200) (oddTileD 200) (oddTileW 200) oddNodeRowE
    (oddGroup (oddTileRow 200))
    (tileInput angular oddGroup (oddTileRow 200) (oddTileL 200) (oddTileIdx 200)))

/-- Tile `200` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile200_cert : oddTile200 =
    tileCert gNode (oddTileS 200) (oddTileD 200) (oddTileW 200) oddNodeRowE
    (oddGroup (oddTileRow 200))
    (tileInput angular oddGroup (oddTileRow 200) (oddTileL 200) (oddTileIdx 200)) ∧
    tileCheck angular (oddTileL 200) (oddTileW 200)
      (oddGroup (oddTileRow 200)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 200)))
      oddTile200 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `201` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile201 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 201) (oddTileD 201) (oddTileW 201) oddNodeRowE
    (oddGroup (oddTileRow 201))
    (tileInput angular oddGroup (oddTileRow 201) (oddTileL 201) (oddTileIdx 201)))

/-- Tile `201` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile201_cert : oddTile201 =
    tileCert gNode (oddTileS 201) (oddTileD 201) (oddTileW 201) oddNodeRowE
    (oddGroup (oddTileRow 201))
    (tileInput angular oddGroup (oddTileRow 201) (oddTileL 201) (oddTileIdx 201)) ∧
    tileCheck angular (oddTileL 201) (oddTileW 201)
      (oddGroup (oddTileRow 201)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 201)))
      oddTile201 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `202` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile202 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 202) (oddTileD 202) (oddTileW 202) oddNodeRowE
    (oddGroup (oddTileRow 202))
    (tileInput angular oddGroup (oddTileRow 202) (oddTileL 202) (oddTileIdx 202)))

/-- Tile `202` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile202_cert : oddTile202 =
    tileCert gNode (oddTileS 202) (oddTileD 202) (oddTileW 202) oddNodeRowE
    (oddGroup (oddTileRow 202))
    (tileInput angular oddGroup (oddTileRow 202) (oddTileL 202) (oddTileIdx 202)) ∧
    tileCheck angular (oddTileL 202) (oddTileW 202)
      (oddGroup (oddTileRow 202)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 202)))
      oddTile202 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `203` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile203 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 203) (oddTileD 203) (oddTileW 203) oddNodeRowE
    (oddGroup (oddTileRow 203))
    (tileInput angular oddGroup (oddTileRow 203) (oddTileL 203) (oddTileIdx 203)))

/-- Tile `203` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile203_cert : oddTile203 =
    tileCert gNode (oddTileS 203) (oddTileD 203) (oddTileW 203) oddNodeRowE
    (oddGroup (oddTileRow 203))
    (tileInput angular oddGroup (oddTileRow 203) (oddTileL 203) (oddTileIdx 203)) ∧
    tileCheck angular (oddTileL 203) (oddTileW 203)
      (oddGroup (oddTileRow 203)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 203)))
      oddTile203 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `204` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile204 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 204) (oddTileD 204) (oddTileW 204) oddNodeRowE
    (oddGroup (oddTileRow 204))
    (tileInput angular oddGroup (oddTileRow 204) (oddTileL 204) (oddTileIdx 204)))

/-- Tile `204` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile204_cert : oddTile204 =
    tileCert gNode (oddTileS 204) (oddTileD 204) (oddTileW 204) oddNodeRowE
    (oddGroup (oddTileRow 204))
    (tileInput angular oddGroup (oddTileRow 204) (oddTileL 204) (oddTileIdx 204)) ∧
    tileCheck angular (oddTileL 204) (oddTileW 204)
      (oddGroup (oddTileRow 204)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 204)))
      oddTile204 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `205` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile205 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 205) (oddTileD 205) (oddTileW 205) oddNodeRowE
    (oddGroup (oddTileRow 205))
    (tileInput angular oddGroup (oddTileRow 205) (oddTileL 205) (oddTileIdx 205)))

/-- Tile `205` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile205_cert : oddTile205 =
    tileCert gNode (oddTileS 205) (oddTileD 205) (oddTileW 205) oddNodeRowE
    (oddGroup (oddTileRow 205))
    (tileInput angular oddGroup (oddTileRow 205) (oddTileL 205) (oddTileIdx 205)) ∧
    tileCheck angular (oddTileL 205) (oddTileW 205)
      (oddGroup (oddTileRow 205)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 205)))
      oddTile205 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `206` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile206 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 206) (oddTileD 206) (oddTileW 206) oddNodeRowE
    (oddGroup (oddTileRow 206))
    (tileInput angular oddGroup (oddTileRow 206) (oddTileL 206) (oddTileIdx 206)))

/-- Tile `206` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile206_cert : oddTile206 =
    tileCert gNode (oddTileS 206) (oddTileD 206) (oddTileW 206) oddNodeRowE
    (oddGroup (oddTileRow 206))
    (tileInput angular oddGroup (oddTileRow 206) (oddTileL 206) (oddTileIdx 206)) ∧
    tileCheck angular (oddTileL 206) (oddTileW 206)
      (oddGroup (oddTileRow 206)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 206)))
      oddTile206 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `207` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile207 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 207) (oddTileD 207) (oddTileW 207) oddNodeRowE
    (oddGroup (oddTileRow 207))
    (tileInput angular oddGroup (oddTileRow 207) (oddTileL 207) (oddTileIdx 207)))

/-- Tile `207` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile207_cert : oddTile207 =
    tileCert gNode (oddTileS 207) (oddTileD 207) (oddTileW 207) oddNodeRowE
    (oddGroup (oddTileRow 207))
    (tileInput angular oddGroup (oddTileRow 207) (oddTileL 207) (oddTileIdx 207)) ∧
    tileCheck angular (oddTileL 207) (oddTileW 207)
      (oddGroup (oddTileRow 207)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 207)))
      oddTile207 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `208` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile208 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 208) (oddTileD 208) (oddTileW 208) oddNodeRowE
    (oddGroup (oddTileRow 208))
    (tileInput angular oddGroup (oddTileRow 208) (oddTileL 208) (oddTileIdx 208)))

/-- Tile `208` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile208_cert : oddTile208 =
    tileCert gNode (oddTileS 208) (oddTileD 208) (oddTileW 208) oddNodeRowE
    (oddGroup (oddTileRow 208))
    (tileInput angular oddGroup (oddTileRow 208) (oddTileL 208) (oddTileIdx 208)) ∧
    tileCheck angular (oddTileL 208) (oddTileW 208)
      (oddGroup (oddTileRow 208)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 208)))
      oddTile208 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `209` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile209 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 209) (oddTileD 209) (oddTileW 209) oddNodeRowE
    (oddGroup (oddTileRow 209))
    (tileInput angular oddGroup (oddTileRow 209) (oddTileL 209) (oddTileIdx 209)))

/-- Tile `209` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile209_cert : oddTile209 =
    tileCert gNode (oddTileS 209) (oddTileD 209) (oddTileW 209) oddNodeRowE
    (oddGroup (oddTileRow 209))
    (tileInput angular oddGroup (oddTileRow 209) (oddTileL 209) (oddTileIdx 209)) ∧
    tileCheck angular (oddTileL 209) (oddTileW 209)
      (oddGroup (oddTileRow 209)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 209)))
      oddTile209 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `210` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile210 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 210) (oddTileD 210) (oddTileW 210) oddNodeRowE
    (oddGroup (oddTileRow 210))
    (tileInput angular oddGroup (oddTileRow 210) (oddTileL 210) (oddTileIdx 210)))

/-- Tile `210` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile210_cert : oddTile210 =
    tileCert gNode (oddTileS 210) (oddTileD 210) (oddTileW 210) oddNodeRowE
    (oddGroup (oddTileRow 210))
    (tileInput angular oddGroup (oddTileRow 210) (oddTileL 210) (oddTileIdx 210)) ∧
    tileCheck angular (oddTileL 210) (oddTileW 210)
      (oddGroup (oddTileRow 210)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 210)))
      oddTile210 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `211` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile211 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 211) (oddTileD 211) (oddTileW 211) oddNodeRowE
    (oddGroup (oddTileRow 211))
    (tileInput angular oddGroup (oddTileRow 211) (oddTileL 211) (oddTileIdx 211)))

/-- Tile `211` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile211_cert : oddTile211 =
    tileCert gNode (oddTileS 211) (oddTileD 211) (oddTileW 211) oddNodeRowE
    (oddGroup (oddTileRow 211))
    (tileInput angular oddGroup (oddTileRow 211) (oddTileL 211) (oddTileIdx 211)) ∧
    tileCheck angular (oddTileL 211) (oddTileW 211)
      (oddGroup (oddTileRow 211)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 211)))
      oddTile211 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
