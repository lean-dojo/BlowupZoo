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
public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenTiles.Part16
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Nodes
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Families
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles

/-!
# Tiles 225 to 233 of the even sector for the November compensation matrix

## Motivation

What are the entries of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 63) for the pairs of modes of the blocks of these tiles?

## The idea

Each tile is level 8's tile of the same number: a row group of modes against a list of column
groups, with the same stride, depth and width. The tile program runs on the table `gNode` of
the radial combinations of the November `Q` and on its angular families, once by compiled code
when this module is elaborated and once in the kernel.

## Main results

* `evenTile225_cert` to `evenTile233_cert` (one example each, the November `Q`): the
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

/-- The certified block outputs of tile `225` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile225 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 225) (evenTileD 225) (evenTileW 225) evenNodeRowE
    (evenGroup (evenTileRow 225))
    (tileInput angular evenGroup (evenTileRow 225) (evenTileL 225) (evenTileIdx 225)))

/-- Tile `225` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile225_cert : evenTile225 =
    tileCert gNode (evenTileS 225) (evenTileD 225) (evenTileW 225) evenNodeRowE
    (evenGroup (evenTileRow 225))
    (tileInput angular evenGroup (evenTileRow 225) (evenTileL 225) (evenTileIdx 225)) ∧
    tileCheck angular (evenTileL 225) (evenTileW 225)
      (evenGroup (evenTileRow 225)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 225)))
      evenTile225 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `226` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile226 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 226) (evenTileD 226) (evenTileW 226) evenNodeRowE
    (evenGroup (evenTileRow 226))
    (tileInput angular evenGroup (evenTileRow 226) (evenTileL 226) (evenTileIdx 226)))

/-- Tile `226` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile226_cert : evenTile226 =
    tileCert gNode (evenTileS 226) (evenTileD 226) (evenTileW 226) evenNodeRowE
    (evenGroup (evenTileRow 226))
    (tileInput angular evenGroup (evenTileRow 226) (evenTileL 226) (evenTileIdx 226)) ∧
    tileCheck angular (evenTileL 226) (evenTileW 226)
      (evenGroup (evenTileRow 226)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 226)))
      evenTile226 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `227` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile227 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 227) (evenTileD 227) (evenTileW 227) evenNodeRowE
    (evenGroup (evenTileRow 227))
    (tileInput angular evenGroup (evenTileRow 227) (evenTileL 227) (evenTileIdx 227)))

/-- Tile `227` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile227_cert : evenTile227 =
    tileCert gNode (evenTileS 227) (evenTileD 227) (evenTileW 227) evenNodeRowE
    (evenGroup (evenTileRow 227))
    (tileInput angular evenGroup (evenTileRow 227) (evenTileL 227) (evenTileIdx 227)) ∧
    tileCheck angular (evenTileL 227) (evenTileW 227)
      (evenGroup (evenTileRow 227)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 227)))
      evenTile227 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `228` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile228 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 228) (evenTileD 228) (evenTileW 228) evenNodeRowE
    (evenGroup (evenTileRow 228))
    (tileInput angular evenGroup (evenTileRow 228) (evenTileL 228) (evenTileIdx 228)))

/-- Tile `228` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile228_cert : evenTile228 =
    tileCert gNode (evenTileS 228) (evenTileD 228) (evenTileW 228) evenNodeRowE
    (evenGroup (evenTileRow 228))
    (tileInput angular evenGroup (evenTileRow 228) (evenTileL 228) (evenTileIdx 228)) ∧
    tileCheck angular (evenTileL 228) (evenTileW 228)
      (evenGroup (evenTileRow 228)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 228)))
      evenTile228 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `229` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile229 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 229) (evenTileD 229) (evenTileW 229) evenNodeRowE
    (evenGroup (evenTileRow 229))
    (tileInput angular evenGroup (evenTileRow 229) (evenTileL 229) (evenTileIdx 229)))

/-- Tile `229` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile229_cert : evenTile229 =
    tileCert gNode (evenTileS 229) (evenTileD 229) (evenTileW 229) evenNodeRowE
    (evenGroup (evenTileRow 229))
    (tileInput angular evenGroup (evenTileRow 229) (evenTileL 229) (evenTileIdx 229)) ∧
    tileCheck angular (evenTileL 229) (evenTileW 229)
      (evenGroup (evenTileRow 229)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 229)))
      evenTile229 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `230` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile230 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 230) (evenTileD 230) (evenTileW 230) evenNodeRowE
    (evenGroup (evenTileRow 230))
    (tileInput angular evenGroup (evenTileRow 230) (evenTileL 230) (evenTileIdx 230)))

/-- Tile `230` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile230_cert : evenTile230 =
    tileCert gNode (evenTileS 230) (evenTileD 230) (evenTileW 230) evenNodeRowE
    (evenGroup (evenTileRow 230))
    (tileInput angular evenGroup (evenTileRow 230) (evenTileL 230) (evenTileIdx 230)) ∧
    tileCheck angular (evenTileL 230) (evenTileW 230)
      (evenGroup (evenTileRow 230)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 230)))
      evenTile230 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `231` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile231 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 231) (evenTileD 231) (evenTileW 231) evenNodeRowE
    (evenGroup (evenTileRow 231))
    (tileInput angular evenGroup (evenTileRow 231) (evenTileL 231) (evenTileIdx 231)))

/-- Tile `231` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile231_cert : evenTile231 =
    tileCert gNode (evenTileS 231) (evenTileD 231) (evenTileW 231) evenNodeRowE
    (evenGroup (evenTileRow 231))
    (tileInput angular evenGroup (evenTileRow 231) (evenTileL 231) (evenTileIdx 231)) ∧
    tileCheck angular (evenTileL 231) (evenTileW 231)
      (evenGroup (evenTileRow 231)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 231)))
      evenTile231 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `232` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile232 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 232) (evenTileD 232) (evenTileW 232) evenNodeRowE
    (evenGroup (evenTileRow 232))
    (tileInput angular evenGroup (evenTileRow 232) (evenTileL 232) (evenTileIdx 232)))

/-- Tile `232` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile232_cert : evenTile232 =
    tileCert gNode (evenTileS 232) (evenTileD 232) (evenTileW 232) evenNodeRowE
    (evenGroup (evenTileRow 232))
    (tileInput angular evenGroup (evenTileRow 232) (evenTileL 232) (evenTileIdx 232)) ∧
    tileCheck angular (evenTileL 232) (evenTileW 232)
      (evenGroup (evenTileRow 232)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 232)))
      evenTile232 = true := by
  constructor <;> cega [fast]

/-- The certified block outputs of tile `233` of the even sector for the November `Q`,
computed during elaboration. -/
def evenTile233 : ℕ :=
  computed_nat% (tileCert gNode (evenTileS 233) (evenTileD 233) (evenTileW 233) evenNodeRowE
    (evenGroup (evenTileRow 233))
    (tileInput angular evenGroup (evenTileRow 233) (evenTileL 233) (evenTileIdx 233)))

/-- Tile `233` is the tile program on the November tables, and its blocks pass their test. -/
theorem evenTile233_cert : evenTile233 =
    tileCert gNode (evenTileS 233) (evenTileD 233) (evenTileW 233) evenNodeRowE
    (evenGroup (evenTileRow 233))
    (tileInput angular evenGroup (evenTileRow 233) (evenTileL 233) (evenTileIdx 233)) ∧
    tileCheck angular (evenTileL 233) (evenTileW 233)
      (evenGroup (evenTileRow 233)) (fun j ↦ evenGroup (slot 7 j (evenTileIdx 233)))
      evenTile233 = true := by
  constructor <;> cega [fast]

end NavierStokes.Nonuniqueness.Exact.November
