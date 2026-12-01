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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddTiles.Part16
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles

/-!
# Tiles 226 to 233 of the odd sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `oddTile226_cert` to `oddTile233_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `226` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile226 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 226) (oddTileD 226) (oddTileW 226) oddNodeRowE
    (oddGroup (oddTileRow 226))
    (tileInput angular oddGroup (oddTileRow 226) (oddTileL 226) (oddTileIdx 226)))

/-- Tile `226` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile226_cert : oddTile226 =
    tileCert gNode (oddTileS 226) (oddTileD 226) (oddTileW 226) oddNodeRowE
    (oddGroup (oddTileRow 226))
    (tileInput angular oddGroup (oddTileRow 226) (oddTileL 226) (oddTileIdx 226)) ∧
    tileCheck angular (oddTileL 226) (oddTileW 226)
      (oddGroup (oddTileRow 226)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 226)))
      oddTile226 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `227` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile227 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 227) (oddTileD 227) (oddTileW 227) oddNodeRowE
    (oddGroup (oddTileRow 227))
    (tileInput angular oddGroup (oddTileRow 227) (oddTileL 227) (oddTileIdx 227)))

/-- Tile `227` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile227_cert : oddTile227 =
    tileCert gNode (oddTileS 227) (oddTileD 227) (oddTileW 227) oddNodeRowE
    (oddGroup (oddTileRow 227))
    (tileInput angular oddGroup (oddTileRow 227) (oddTileL 227) (oddTileIdx 227)) ∧
    tileCheck angular (oddTileL 227) (oddTileW 227)
      (oddGroup (oddTileRow 227)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 227)))
      oddTile227 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `228` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile228 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 228) (oddTileD 228) (oddTileW 228) oddNodeRowE
    (oddGroup (oddTileRow 228))
    (tileInput angular oddGroup (oddTileRow 228) (oddTileL 228) (oddTileIdx 228)))

/-- Tile `228` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile228_cert : oddTile228 =
    tileCert gNode (oddTileS 228) (oddTileD 228) (oddTileW 228) oddNodeRowE
    (oddGroup (oddTileRow 228))
    (tileInput angular oddGroup (oddTileRow 228) (oddTileL 228) (oddTileIdx 228)) ∧
    tileCheck angular (oddTileL 228) (oddTileW 228)
      (oddGroup (oddTileRow 228)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 228)))
      oddTile228 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `229` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile229 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 229) (oddTileD 229) (oddTileW 229) oddNodeRowE
    (oddGroup (oddTileRow 229))
    (tileInput angular oddGroup (oddTileRow 229) (oddTileL 229) (oddTileIdx 229)))

/-- Tile `229` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile229_cert : oddTile229 =
    tileCert gNode (oddTileS 229) (oddTileD 229) (oddTileW 229) oddNodeRowE
    (oddGroup (oddTileRow 229))
    (tileInput angular oddGroup (oddTileRow 229) (oddTileL 229) (oddTileIdx 229)) ∧
    tileCheck angular (oddTileL 229) (oddTileW 229)
      (oddGroup (oddTileRow 229)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 229)))
      oddTile229 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `230` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile230 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 230) (oddTileD 230) (oddTileW 230) oddNodeRowE
    (oddGroup (oddTileRow 230))
    (tileInput angular oddGroup (oddTileRow 230) (oddTileL 230) (oddTileIdx 230)))

/-- Tile `230` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile230_cert : oddTile230 =
    tileCert gNode (oddTileS 230) (oddTileD 230) (oddTileW 230) oddNodeRowE
    (oddGroup (oddTileRow 230))
    (tileInput angular oddGroup (oddTileRow 230) (oddTileL 230) (oddTileIdx 230)) ∧
    tileCheck angular (oddTileL 230) (oddTileW 230)
      (oddGroup (oddTileRow 230)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 230)))
      oddTile230 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `231` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile231 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 231) (oddTileD 231) (oddTileW 231) oddNodeRowE
    (oddGroup (oddTileRow 231))
    (tileInput angular oddGroup (oddTileRow 231) (oddTileL 231) (oddTileIdx 231)))

/-- Tile `231` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile231_cert : oddTile231 =
    tileCert gNode (oddTileS 231) (oddTileD 231) (oddTileW 231) oddNodeRowE
    (oddGroup (oddTileRow 231))
    (tileInput angular oddGroup (oddTileRow 231) (oddTileL 231) (oddTileIdx 231)) ∧
    tileCheck angular (oddTileL 231) (oddTileW 231)
      (oddGroup (oddTileRow 231)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 231)))
      oddTile231 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `232` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile232 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 232) (oddTileD 232) (oddTileW 232) oddNodeRowE
    (oddGroup (oddTileRow 232))
    (tileInput angular oddGroup (oddTileRow 232) (oddTileL 232) (oddTileIdx 232)))

/-- Tile `232` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile232_cert : oddTile232 =
    tileCert gNode (oddTileS 232) (oddTileD 232) (oddTileW 232) oddNodeRowE
    (oddGroup (oddTileRow 232))
    (tileInput angular oddGroup (oddTileRow 232) (oddTileL 232) (oddTileIdx 232)) ∧
    tileCheck angular (oddTileL 232) (oddTileW 232)
      (oddGroup (oddTileRow 232)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 232)))
      oddTile232 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `233` of the odd sector for the November `Q`,
computed during elaboration. -/
def oddTile233 : ℕ :=
  computed_nat% (tileCert gNode (oddTileS 233) (oddTileD 233) (oddTileW 233) oddNodeRowE
    (oddGroup (oddTileRow 233))
    (tileInput angular oddGroup (oddTileRow 233) (oddTileL 233) (oddTileIdx 233)))

/-- Tile `233` is the tile program on the November tables, and its blocks pass their test. -/
theorem oddTile233_cert : oddTile233 =
    tileCert gNode (oddTileS 233) (oddTileD 233) (oddTileW 233) oddNodeRowE
    (oddGroup (oddTileRow 233))
    (tileInput angular oddGroup (oddTileRow 233) (oddTileL 233) (oddTileIdx 233)) ∧
    tileCheck angular (oddTileL 233) (oddTileW 233)
      (oddGroup (oddTileRow 233)) (fun j ↦ oddGroup (slot 7 j (oddTileIdx 233)))
      oddTile233 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
