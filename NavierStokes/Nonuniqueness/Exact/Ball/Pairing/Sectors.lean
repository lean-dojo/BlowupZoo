/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Sector
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Even
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Odd
public import NavierStokes.Nonuniqueness.Ball.RootBasisParameters

/-!
# The even and the odd sector of the ball as sectors of the pairing certificate

## Motivation

The entries of the matrix (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) are certified
for a sector of ball modes described by its node table and its tile layout. Are the `1257` even
and the `1260` odd modes of the ball of radius `32`, with the tables that level 8 has checked in
the kernel, such sectors?

## The idea

Nothing new is computed. Every field of the two sectors is a definition of level 8, and every
fact of `Sector.Valid` is a theorem of level 8 about its modes, its node rows and its tile
layout. None of them mentions the compensation matrix, which is why the same tables serve the
March matrix of level 8 and the November matrix of the paper.

## Main results

* `evenModes`, `evenModes_valid`: the even sector (one example, `1257` modes, `96` groups,
  `319` tiles).
* `oddModes`, `oddModes_valid`: the odd sector (one example, `1260` modes, `95` groups, `319`
  tiles).

## Relations

The facts are level 8's `evenGroupOf_spec`, `evenGroup_degree`, `evenLoc_spec`,
`evenTileIdxTable_spec`, `evenTile_shape`, `evenNode_le`, `abs_evenNodeRowE_sub_le`,
`evenNodeRowE_slot_lt`, `basisParameters_evenRoot`, `evenAmp_le`, `evenRate_le`,
`evenKappa_nonneg` and their odd twins (`NavierStokes/Nonuniqueness/Ball/`). The modes are the
modes of the November spectral basis: `Exact/Ball/SpectralBasis.lean` uses the same `evenMode`,
`evenRoot`, `oddMode`, `oddRoot`. `Sector.Certificate.mem` applies to both.

## What stays open

Nothing here.
-/

@[expose] public section

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- **The even sector**: the `1257` even modes of the ball of radius `32` below the cut `100`,
with level 8's node rows, groups and tile layout. -/
noncomputable def evenModes : Sector 1257 where
  kind a := (evenMode a).kind
  degree a := (evenMode a).degree
  column a := (evenMode a).column
  root := evenRoot
  nodeRow := evenNodeRowE
  nodeMag := evenNodeMag
  amp := evenQAmp
  groups := 96
  group := evenGroup
  groupOf := evenGroupOf
  tiles := 319
  tileS := evenTileS
  tileD := evenTileD
  tileW := evenTileW
  tileRow := evenTileRow
  tileL := evenTileL
  tileIdx := evenTileIdx
  locTile := evenLocTile
  locPos := evenLocPos
  locSwap := evenLocSwap

/-- **The even sector is valid**: level 8's facts about its modes, node rows and tiles. -/
theorem evenModes_valid : evenModes.Valid where
  groupOf_spec := evenGroupOf_spec
  group_degree g hg := evenGroup_degree ⟨g, hg⟩
  loc_spec gA hA gB hB := by
    obtain ⟨hn, hj, h0, h1⟩ := evenLoc_spec ⟨gA, hA⟩ ⟨gB, hB⟩
    have hidx := evenTileIdxTable_spec ⟨_, hn⟩
    simp only at hn hj h0 h1 hidx
    rw [hidx] at h0 h1
    exact ⟨hn, hj, h0, h1⟩
  tile_shape n hn := by
    obtain ⟨hS, hshape⟩ := evenTile_shape ⟨n, hn⟩
    rw [natAll_eq_true] at hshape
    refine ⟨hS, fun j hj ↦ ?_⟩
    have := hshape j hj
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact this
  node_le a _ _ hp i := evenNode_le a hp i
  nodeRow_mag _ _ _ _ hc hp hi ha := abs_evenNodeRowE_sub_le hc hp hi ha
  nodeRow_slot_lt := evenNodeRowE_slot_lt
  basisParameters := basisParameters_evenRoot
  amp_le := evenAmp_le
  rate_le := evenRate_le
  kappa_nonneg := evenKappa_nonneg

/-- **The odd sector**: the `1260` odd modes of the ball of radius `32` below the cut `100`,
the first of them the constant field `e_z`, with level 8's node rows, groups and tile layout. -/
noncomputable def oddModes : Sector 1260 where
  kind a := (oddMode a).kind
  degree a := (oddMode a).degree
  column a := (oddMode a).column
  root := oddRoot
  nodeRow := oddNodeRowE
  nodeMag := oddNodeMag
  amp := oddQAmp
  groups := 95
  group := oddGroup
  groupOf := oddGroupOf
  tiles := 319
  tileS := oddTileS
  tileD := oddTileD
  tileW := oddTileW
  tileRow := oddTileRow
  tileL := oddTileL
  tileIdx := oddTileIdx
  locTile := oddLocTile
  locPos := oddLocPos
  locSwap := oddLocSwap

/-- **The odd sector is valid**: level 8's facts about its modes, node rows and tiles. -/
theorem oddModes_valid : oddModes.Valid where
  groupOf_spec := oddGroupOf_spec
  group_degree g hg := oddGroup_degree ⟨g, hg⟩
  loc_spec gA hA gB hB := by
    obtain ⟨hn, hj, h0, h1⟩ := oddLoc_spec ⟨gA, hA⟩ ⟨gB, hB⟩
    have hidx := oddTileIdxTable_spec ⟨_, hn⟩
    simp only at hn hj h0 h1 hidx
    rw [hidx] at h0 h1
    exact ⟨hn, hj, h0, h1⟩
  tile_shape n hn := by
    obtain ⟨hS, hshape⟩ := oddTile_shape ⟨n, hn⟩
    rw [natAll_eq_true] at hshape
    refine ⟨hS, fun j hj ↦ ?_⟩
    have := hshape j hj
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact this
  node_le a _ _ hp i := oddNode_le a hp i
  nodeRow_mag _ _ _ _ hc hp hi ha := abs_oddNodeRowE_sub_le hc hp hi ha
  nodeRow_slot_lt := oddNodeRowE_slot_lt
  basisParameters := basisParameters_oddRoot
  amp_le := oddAmp_le
  rate_le := oddRate_le
  kappa_nonneg := oddKappa_nonneg

end NavierStokes.Nonuniqueness.Exact.Ball.Pairing
