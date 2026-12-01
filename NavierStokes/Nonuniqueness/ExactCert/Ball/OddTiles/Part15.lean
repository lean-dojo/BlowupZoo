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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part12
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 177 to 191 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile177_cert` to `oddTile191_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `177` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile177 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 177) (oddTileD 177) (oddTileW 177) oddNodeRowE
    (oddGroup (oddTileRow 177))
    (tileInput angular oddGroup (oddTileRow 177) (oddTileL 177) (oddTileIdx 177)))

/-- Tile `177` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile177_cert : oddTile177 =
    tileCert gNode (oddTileS 177) (oddTileD 177) (oddTileW 177) oddNodeRowE
    (oddGroup (oddTileRow 177))
    (tileInput angular oddGroup (oddTileRow 177) (oddTileL 177) (oddTileIdx 177)) ∧
    tileCheck angular (oddTileL 177) (oddTileW 177)
      (oddGroup (oddTileRow 177)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 177)))
      oddTile177 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `178` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile178 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 178) (oddTileD 178) (oddTileW 178) oddNodeRowE
    (oddGroup (oddTileRow 178))
    (tileInput angular oddGroup (oddTileRow 178) (oddTileL 178) (oddTileIdx 178)))

/-- Tile `178` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile178_cert : oddTile178 =
    tileCert gNode (oddTileS 178) (oddTileD 178) (oddTileW 178) oddNodeRowE
    (oddGroup (oddTileRow 178))
    (tileInput angular oddGroup (oddTileRow 178) (oddTileL 178) (oddTileIdx 178)) ∧
    tileCheck angular (oddTileL 178) (oddTileW 178)
      (oddGroup (oddTileRow 178)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 178)))
      oddTile178 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `179` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile179 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 179) (oddTileD 179) (oddTileW 179) oddNodeRowE
    (oddGroup (oddTileRow 179))
    (tileInput angular oddGroup (oddTileRow 179) (oddTileL 179) (oddTileIdx 179)))

/-- Tile `179` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile179_cert : oddTile179 =
    tileCert gNode (oddTileS 179) (oddTileD 179) (oddTileW 179) oddNodeRowE
    (oddGroup (oddTileRow 179))
    (tileInput angular oddGroup (oddTileRow 179) (oddTileL 179) (oddTileIdx 179)) ∧
    tileCheck angular (oddTileL 179) (oddTileW 179)
      (oddGroup (oddTileRow 179)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 179)))
      oddTile179 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `180` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile180 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 180) (oddTileD 180) (oddTileW 180) oddNodeRowE
    (oddGroup (oddTileRow 180))
    (tileInput angular oddGroup (oddTileRow 180) (oddTileL 180) (oddTileIdx 180)))

/-- Tile `180` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile180_cert : oddTile180 =
    tileCert gNode (oddTileS 180) (oddTileD 180) (oddTileW 180) oddNodeRowE
    (oddGroup (oddTileRow 180))
    (tileInput angular oddGroup (oddTileRow 180) (oddTileL 180) (oddTileIdx 180)) ∧
    tileCheck angular (oddTileL 180) (oddTileW 180)
      (oddGroup (oddTileRow 180)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 180)))
      oddTile180 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `181` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile181 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 181) (oddTileD 181) (oddTileW 181) oddNodeRowE
    (oddGroup (oddTileRow 181))
    (tileInput angular oddGroup (oddTileRow 181) (oddTileL 181) (oddTileIdx 181)))

/-- Tile `181` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile181_cert : oddTile181 =
    tileCert gNode (oddTileS 181) (oddTileD 181) (oddTileW 181) oddNodeRowE
    (oddGroup (oddTileRow 181))
    (tileInput angular oddGroup (oddTileRow 181) (oddTileL 181) (oddTileIdx 181)) ∧
    tileCheck angular (oddTileL 181) (oddTileW 181)
      (oddGroup (oddTileRow 181)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 181)))
      oddTile181 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `182` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile182 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 182) (oddTileD 182) (oddTileW 182) oddNodeRowE
    (oddGroup (oddTileRow 182))
    (tileInput angular oddGroup (oddTileRow 182) (oddTileL 182) (oddTileIdx 182)))

/-- Tile `182` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile182_cert : oddTile182 =
    tileCert gNode (oddTileS 182) (oddTileD 182) (oddTileW 182) oddNodeRowE
    (oddGroup (oddTileRow 182))
    (tileInput angular oddGroup (oddTileRow 182) (oddTileL 182) (oddTileIdx 182)) ∧
    tileCheck angular (oddTileL 182) (oddTileW 182)
      (oddGroup (oddTileRow 182)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 182)))
      oddTile182 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `183` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile183 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 183) (oddTileD 183) (oddTileW 183) oddNodeRowE
    (oddGroup (oddTileRow 183))
    (tileInput angular oddGroup (oddTileRow 183) (oddTileL 183) (oddTileIdx 183)))

/-- Tile `183` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile183_cert : oddTile183 =
    tileCert gNode (oddTileS 183) (oddTileD 183) (oddTileW 183) oddNodeRowE
    (oddGroup (oddTileRow 183))
    (tileInput angular oddGroup (oddTileRow 183) (oddTileL 183) (oddTileIdx 183)) ∧
    tileCheck angular (oddTileL 183) (oddTileW 183)
      (oddGroup (oddTileRow 183)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 183)))
      oddTile183 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `184` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile184 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 184) (oddTileD 184) (oddTileW 184) oddNodeRowE
    (oddGroup (oddTileRow 184))
    (tileInput angular oddGroup (oddTileRow 184) (oddTileL 184) (oddTileIdx 184)))

/-- Tile `184` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile184_cert : oddTile184 =
    tileCert gNode (oddTileS 184) (oddTileD 184) (oddTileW 184) oddNodeRowE
    (oddGroup (oddTileRow 184))
    (tileInput angular oddGroup (oddTileRow 184) (oddTileL 184) (oddTileIdx 184)) ∧
    tileCheck angular (oddTileL 184) (oddTileW 184)
      (oddGroup (oddTileRow 184)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 184)))
      oddTile184 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `185` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile185 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 185) (oddTileD 185) (oddTileW 185) oddNodeRowE
    (oddGroup (oddTileRow 185))
    (tileInput angular oddGroup (oddTileRow 185) (oddTileL 185) (oddTileIdx 185)))

/-- Tile `185` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile185_cert : oddTile185 =
    tileCert gNode (oddTileS 185) (oddTileD 185) (oddTileW 185) oddNodeRowE
    (oddGroup (oddTileRow 185))
    (tileInput angular oddGroup (oddTileRow 185) (oddTileL 185) (oddTileIdx 185)) ∧
    tileCheck angular (oddTileL 185) (oddTileW 185)
      (oddGroup (oddTileRow 185)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 185)))
      oddTile185 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `186` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile186 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 186) (oddTileD 186) (oddTileW 186) oddNodeRowE
    (oddGroup (oddTileRow 186))
    (tileInput angular oddGroup (oddTileRow 186) (oddTileL 186) (oddTileIdx 186)))

/-- Tile `186` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile186_cert : oddTile186 =
    tileCert gNode (oddTileS 186) (oddTileD 186) (oddTileW 186) oddNodeRowE
    (oddGroup (oddTileRow 186))
    (tileInput angular oddGroup (oddTileRow 186) (oddTileL 186) (oddTileIdx 186)) ∧
    tileCheck angular (oddTileL 186) (oddTileW 186)
      (oddGroup (oddTileRow 186)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 186)))
      oddTile186 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `187` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile187 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 187) (oddTileD 187) (oddTileW 187) oddNodeRowE
    (oddGroup (oddTileRow 187))
    (tileInput angular oddGroup (oddTileRow 187) (oddTileL 187) (oddTileIdx 187)))

/-- Tile `187` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile187_cert : oddTile187 =
    tileCert gNode (oddTileS 187) (oddTileD 187) (oddTileW 187) oddNodeRowE
    (oddGroup (oddTileRow 187))
    (tileInput angular oddGroup (oddTileRow 187) (oddTileL 187) (oddTileIdx 187)) ∧
    tileCheck angular (oddTileL 187) (oddTileW 187)
      (oddGroup (oddTileRow 187)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 187)))
      oddTile187 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `188` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile188 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 188) (oddTileD 188) (oddTileW 188) oddNodeRowE
    (oddGroup (oddTileRow 188))
    (tileInput angular oddGroup (oddTileRow 188) (oddTileL 188) (oddTileIdx 188)))

/-- Tile `188` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile188_cert : oddTile188 =
    tileCert gNode (oddTileS 188) (oddTileD 188) (oddTileW 188) oddNodeRowE
    (oddGroup (oddTileRow 188))
    (tileInput angular oddGroup (oddTileRow 188) (oddTileL 188) (oddTileIdx 188)) ∧
    tileCheck angular (oddTileL 188) (oddTileW 188)
      (oddGroup (oddTileRow 188)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 188)))
      oddTile188 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `189` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile189 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 189) (oddTileD 189) (oddTileW 189) oddNodeRowE
    (oddGroup (oddTileRow 189))
    (tileInput angular oddGroup (oddTileRow 189) (oddTileL 189) (oddTileIdx 189)))

/-- Tile `189` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile189_cert : oddTile189 =
    tileCert gNode (oddTileS 189) (oddTileD 189) (oddTileW 189) oddNodeRowE
    (oddGroup (oddTileRow 189))
    (tileInput angular oddGroup (oddTileRow 189) (oddTileL 189) (oddTileIdx 189)) ∧
    tileCheck angular (oddTileL 189) (oddTileW 189)
      (oddGroup (oddTileRow 189)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 189)))
      oddTile189 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `190` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile190 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 190) (oddTileD 190) (oddTileW 190) oddNodeRowE
    (oddGroup (oddTileRow 190))
    (tileInput angular oddGroup (oddTileRow 190) (oddTileL 190) (oddTileIdx 190)))

/-- Tile `190` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile190_cert : oddTile190 =
    tileCert gNode (oddTileS 190) (oddTileD 190) (oddTileW 190) oddNodeRowE
    (oddGroup (oddTileRow 190))
    (tileInput angular oddGroup (oddTileRow 190) (oddTileL 190) (oddTileIdx 190)) ∧
    tileCheck angular (oddTileL 190) (oddTileW 190)
      (oddGroup (oddTileRow 190)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 190)))
      oddTile190 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `191` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile191 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 191) (oddTileD 191) (oddTileW 191) oddNodeRowE
    (oddGroup (oddTileRow 191))
    (tileInput angular oddGroup (oddTileRow 191) (oddTileL 191) (oddTileIdx 191)))

/-- Tile `191` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile191_cert : oddTile191 =
    tileCert gNode (oddTileS 191) (oddTileD 191) (oddTileW 191) oddNodeRowE
    (oddGroup (oddTileRow 191))
    (tileInput angular oddGroup (oddTileRow 191) (oddTileL 191) (oddTileIdx 191)) ∧
    tileCheck angular (oddTileL 191) (oddTileW 191)
      (oddGroup (oddTileRow 191)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 191)))
      oddTile191 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
