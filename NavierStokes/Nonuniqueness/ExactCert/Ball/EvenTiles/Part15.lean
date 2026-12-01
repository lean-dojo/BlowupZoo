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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part12
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 181 to 196 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile181_cert` to `evenTile196_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `181` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile181 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 181) (evenTileD 181) (evenTileW 181) evenNodeRowE
    (evenGroup (evenTileRow 181))
    (tileInput angular evenGroup (evenTileRow 181) (evenTileL 181) (evenTileIdx 181)))

/-- Tile `181` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile181_cert : evenTile181 =
    tileCert gNode (evenTileS 181) (evenTileD 181) (evenTileW 181) evenNodeRowE
    (evenGroup (evenTileRow 181))
    (tileInput angular evenGroup (evenTileRow 181) (evenTileL 181) (evenTileIdx 181)) ∧
    tileCheck angular (evenTileL 181) (evenTileW 181)
      (evenGroup (evenTileRow 181)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 181)))
      evenTile181 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `182` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile182 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 182) (evenTileD 182) (evenTileW 182) evenNodeRowE
    (evenGroup (evenTileRow 182))
    (tileInput angular evenGroup (evenTileRow 182) (evenTileL 182) (evenTileIdx 182)))

/-- Tile `182` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile182_cert : evenTile182 =
    tileCert gNode (evenTileS 182) (evenTileD 182) (evenTileW 182) evenNodeRowE
    (evenGroup (evenTileRow 182))
    (tileInput angular evenGroup (evenTileRow 182) (evenTileL 182) (evenTileIdx 182)) ∧
    tileCheck angular (evenTileL 182) (evenTileW 182)
      (evenGroup (evenTileRow 182)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 182)))
      evenTile182 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `183` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile183 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 183) (evenTileD 183) (evenTileW 183) evenNodeRowE
    (evenGroup (evenTileRow 183))
    (tileInput angular evenGroup (evenTileRow 183) (evenTileL 183) (evenTileIdx 183)))

/-- Tile `183` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile183_cert : evenTile183 =
    tileCert gNode (evenTileS 183) (evenTileD 183) (evenTileW 183) evenNodeRowE
    (evenGroup (evenTileRow 183))
    (tileInput angular evenGroup (evenTileRow 183) (evenTileL 183) (evenTileIdx 183)) ∧
    tileCheck angular (evenTileL 183) (evenTileW 183)
      (evenGroup (evenTileRow 183)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 183)))
      evenTile183 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `184` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile184 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 184) (evenTileD 184) (evenTileW 184) evenNodeRowE
    (evenGroup (evenTileRow 184))
    (tileInput angular evenGroup (evenTileRow 184) (evenTileL 184) (evenTileIdx 184)))

/-- Tile `184` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile184_cert : evenTile184 =
    tileCert gNode (evenTileS 184) (evenTileD 184) (evenTileW 184) evenNodeRowE
    (evenGroup (evenTileRow 184))
    (tileInput angular evenGroup (evenTileRow 184) (evenTileL 184) (evenTileIdx 184)) ∧
    tileCheck angular (evenTileL 184) (evenTileW 184)
      (evenGroup (evenTileRow 184)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 184)))
      evenTile184 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `185` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile185 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 185) (evenTileD 185) (evenTileW 185) evenNodeRowE
    (evenGroup (evenTileRow 185))
    (tileInput angular evenGroup (evenTileRow 185) (evenTileL 185) (evenTileIdx 185)))

/-- Tile `185` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile185_cert : evenTile185 =
    tileCert gNode (evenTileS 185) (evenTileD 185) (evenTileW 185) evenNodeRowE
    (evenGroup (evenTileRow 185))
    (tileInput angular evenGroup (evenTileRow 185) (evenTileL 185) (evenTileIdx 185)) ∧
    tileCheck angular (evenTileL 185) (evenTileW 185)
      (evenGroup (evenTileRow 185)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 185)))
      evenTile185 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `186` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile186 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 186) (evenTileD 186) (evenTileW 186) evenNodeRowE
    (evenGroup (evenTileRow 186))
    (tileInput angular evenGroup (evenTileRow 186) (evenTileL 186) (evenTileIdx 186)))

/-- Tile `186` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile186_cert : evenTile186 =
    tileCert gNode (evenTileS 186) (evenTileD 186) (evenTileW 186) evenNodeRowE
    (evenGroup (evenTileRow 186))
    (tileInput angular evenGroup (evenTileRow 186) (evenTileL 186) (evenTileIdx 186)) ∧
    tileCheck angular (evenTileL 186) (evenTileW 186)
      (evenGroup (evenTileRow 186)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 186)))
      evenTile186 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `187` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile187 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 187) (evenTileD 187) (evenTileW 187) evenNodeRowE
    (evenGroup (evenTileRow 187))
    (tileInput angular evenGroup (evenTileRow 187) (evenTileL 187) (evenTileIdx 187)))

/-- Tile `187` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile187_cert : evenTile187 =
    tileCert gNode (evenTileS 187) (evenTileD 187) (evenTileW 187) evenNodeRowE
    (evenGroup (evenTileRow 187))
    (tileInput angular evenGroup (evenTileRow 187) (evenTileL 187) (evenTileIdx 187)) ∧
    tileCheck angular (evenTileL 187) (evenTileW 187)
      (evenGroup (evenTileRow 187)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 187)))
      evenTile187 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `188` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile188 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 188) (evenTileD 188) (evenTileW 188) evenNodeRowE
    (evenGroup (evenTileRow 188))
    (tileInput angular evenGroup (evenTileRow 188) (evenTileL 188) (evenTileIdx 188)))

/-- Tile `188` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile188_cert : evenTile188 =
    tileCert gNode (evenTileS 188) (evenTileD 188) (evenTileW 188) evenNodeRowE
    (evenGroup (evenTileRow 188))
    (tileInput angular evenGroup (evenTileRow 188) (evenTileL 188) (evenTileIdx 188)) ∧
    tileCheck angular (evenTileL 188) (evenTileW 188)
      (evenGroup (evenTileRow 188)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 188)))
      evenTile188 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `189` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile189 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 189) (evenTileD 189) (evenTileW 189) evenNodeRowE
    (evenGroup (evenTileRow 189))
    (tileInput angular evenGroup (evenTileRow 189) (evenTileL 189) (evenTileIdx 189)))

/-- Tile `189` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile189_cert : evenTile189 =
    tileCert gNode (evenTileS 189) (evenTileD 189) (evenTileW 189) evenNodeRowE
    (evenGroup (evenTileRow 189))
    (tileInput angular evenGroup (evenTileRow 189) (evenTileL 189) (evenTileIdx 189)) ∧
    tileCheck angular (evenTileL 189) (evenTileW 189)
      (evenGroup (evenTileRow 189)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 189)))
      evenTile189 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `190` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile190 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 190) (evenTileD 190) (evenTileW 190) evenNodeRowE
    (evenGroup (evenTileRow 190))
    (tileInput angular evenGroup (evenTileRow 190) (evenTileL 190) (evenTileIdx 190)))

/-- Tile `190` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile190_cert : evenTile190 =
    tileCert gNode (evenTileS 190) (evenTileD 190) (evenTileW 190) evenNodeRowE
    (evenGroup (evenTileRow 190))
    (tileInput angular evenGroup (evenTileRow 190) (evenTileL 190) (evenTileIdx 190)) ∧
    tileCheck angular (evenTileL 190) (evenTileW 190)
      (evenGroup (evenTileRow 190)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 190)))
      evenTile190 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `191` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile191 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 191) (evenTileD 191) (evenTileW 191) evenNodeRowE
    (evenGroup (evenTileRow 191))
    (tileInput angular evenGroup (evenTileRow 191) (evenTileL 191) (evenTileIdx 191)))

/-- Tile `191` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile191_cert : evenTile191 =
    tileCert gNode (evenTileS 191) (evenTileD 191) (evenTileW 191) evenNodeRowE
    (evenGroup (evenTileRow 191))
    (tileInput angular evenGroup (evenTileRow 191) (evenTileL 191) (evenTileIdx 191)) ∧
    tileCheck angular (evenTileL 191) (evenTileW 191)
      (evenGroup (evenTileRow 191)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 191)))
      evenTile191 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `192` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile192 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 192) (evenTileD 192) (evenTileW 192) evenNodeRowE
    (evenGroup (evenTileRow 192))
    (tileInput angular evenGroup (evenTileRow 192) (evenTileL 192) (evenTileIdx 192)))

/-- Tile `192` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile192_cert : evenTile192 =
    tileCert gNode (evenTileS 192) (evenTileD 192) (evenTileW 192) evenNodeRowE
    (evenGroup (evenTileRow 192))
    (tileInput angular evenGroup (evenTileRow 192) (evenTileL 192) (evenTileIdx 192)) ∧
    tileCheck angular (evenTileL 192) (evenTileW 192)
      (evenGroup (evenTileRow 192)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 192)))
      evenTile192 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `193` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile193 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 193) (evenTileD 193) (evenTileW 193) evenNodeRowE
    (evenGroup (evenTileRow 193))
    (tileInput angular evenGroup (evenTileRow 193) (evenTileL 193) (evenTileIdx 193)))

/-- Tile `193` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile193_cert : evenTile193 =
    tileCert gNode (evenTileS 193) (evenTileD 193) (evenTileW 193) evenNodeRowE
    (evenGroup (evenTileRow 193))
    (tileInput angular evenGroup (evenTileRow 193) (evenTileL 193) (evenTileIdx 193)) ∧
    tileCheck angular (evenTileL 193) (evenTileW 193)
      (evenGroup (evenTileRow 193)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 193)))
      evenTile193 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `194` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile194 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 194) (evenTileD 194) (evenTileW 194) evenNodeRowE
    (evenGroup (evenTileRow 194))
    (tileInput angular evenGroup (evenTileRow 194) (evenTileL 194) (evenTileIdx 194)))

/-- Tile `194` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile194_cert : evenTile194 =
    tileCert gNode (evenTileS 194) (evenTileD 194) (evenTileW 194) evenNodeRowE
    (evenGroup (evenTileRow 194))
    (tileInput angular evenGroup (evenTileRow 194) (evenTileL 194) (evenTileIdx 194)) ∧
    tileCheck angular (evenTileL 194) (evenTileW 194)
      (evenGroup (evenTileRow 194)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 194)))
      evenTile194 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `195` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile195 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 195) (evenTileD 195) (evenTileW 195) evenNodeRowE
    (evenGroup (evenTileRow 195))
    (tileInput angular evenGroup (evenTileRow 195) (evenTileL 195) (evenTileIdx 195)))

/-- Tile `195` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile195_cert : evenTile195 =
    tileCert gNode (evenTileS 195) (evenTileD 195) (evenTileW 195) evenNodeRowE
    (evenGroup (evenTileRow 195))
    (tileInput angular evenGroup (evenTileRow 195) (evenTileL 195) (evenTileIdx 195)) ∧
    tileCheck angular (evenTileL 195) (evenTileW 195)
      (evenGroup (evenTileRow 195)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 195)))
      evenTile195 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `196` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile196 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 196) (evenTileD 196) (evenTileW 196) evenNodeRowE
    (evenGroup (evenTileRow 196))
    (tileInput angular evenGroup (evenTileRow 196) (evenTileL 196) (evenTileIdx 196)))

/-- Tile `196` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile196_cert : evenTile196 =
    tileCert gNode (evenTileS 196) (evenTileD 196) (evenTileW 196) evenNodeRowE
    (evenGroup (evenTileRow 196))
    (tileInput angular evenGroup (evenTileRow 196) (evenTileL 196) (evenTileIdx 196)) ∧
    tileCheck angular (evenTileL 196) (evenTileW 196)
      (evenGroup (evenTileRow 196)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 196)))
      evenTile196 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
