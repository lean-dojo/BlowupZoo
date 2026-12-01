/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenLits
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups
public import CAS.Numerics.CenterBlockChecks
public import CAS.Numerics.CompactRows
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.EvenLits
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups
public meta import CAS.Numerics.CenterBlockChecks

/-!
# The centre of the scaled even pairing matrix

## Motivation

The test (4.74) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is a matrix inequality for the
`1257` even modes. The certificate works with rational numbers. Which rational matrix stands for
the pairing matrix `P_ab = ∫_{B(0,32)} ⟪ψ_a, Q ψ_b⟫` of the November `Q`?

## The idea

The certified entry is `ρ_a ρ_b E_ab / 2³⁵` with an integer `E_ab` of the tile literals. With
level 8's scalings `σ_a = 2 ^ (3 - p_a)` and its rational frame scales, the entry `σ_a σ_b ρ̂_a
ρ̂_b E_ab / 2³⁵` is `m_a m_b E_ab / 2 ^ 187` for integer multipliers `m`. Lean computes its
rounding to the grid `2⁻⁴⁰` for all pairs when this module is elaborated. The block checks of the
modules `Block*` compare every stored entry with the tile literals.

## Main results

All for one example, the even sector and the November `Q`.

* `evenCenterRows`, `evenCenterBlock`: the centre rows and the check of a block (definitions).
* `evenCenterRows_guard`: every entry is at most `slotBias 43` in absolute value.

## Relations

`centerRowSlots`, `centerBlockCheck` (SymLean, `CAS/Numerics/CenterBlockChecks.lean`);
`evenTileLit` (`ExactCert/Ball/EvenLits.lean`); level 8's tables `evenCapMTab`, `evenLocTile`,
`evenGroup`. Level 8's centre for its March matrix is `evenCapA`; it adds a diagonal mass shift,
which is absent here.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The rows of the centre of `σ P σ` on the grid `2 ^ (-40)`, in slots of `104` bits, computed
during elaboration from the tile literals of the November matrix (`centerRowSlots`) with level
8's multipliers `evenCapMTab`; there is no diagonal term. -/
def evenCenterRows : Binary64WordTree 1257 :=
  computed_rows% 104 1257 (fun b ↦
    centerRowSlots evenLocTile evenLocPos evenLocSwap evenTileW evenTileS evenTileLit
      (fun g ↦ (evenGroup g).start) (fun g ↦ (evenGroup g).size) 96
      (fun b ↦ if h : b < 1257 then evenGroupOf ⟨b, h⟩ else 0) 82 evenCapMTab 1 0
      147 104 b)

/-- The block check of the groups `(gA, gB)`: every centre entry rounds
`m_a m_b E_ab / 2 ^ 147`, with `E_ab` the certified integer of the tile literals. -/
def evenCenterBlock (gA gB : ℕ) : Bool :=
  centerBlockCheck evenLocTile evenLocPos evenLocSwap evenTileW evenTileS evenTileLit
    (fun g ↦ (evenGroup g).start) (fun g ↦ (evenGroup g).size) 82 evenCapMTab 104
    evenCenterRows.getNat 1 0 (2 ^ 147) (2 ^ 146) (slotBias 104 * 2 ^ 147) gA gB

/-- Each of the `1257` centre rows has `1257` slots of `104` bits and passes the signed guard of
`43` bits, so every entry is at most `slotBias 43` in absolute value. -/
theorem evenCenterRows_guard :
    ∀ i : Fin 1257, signedGuardCheck 104 43 1257 (evenCenterRows.getNat i.val) = true := by
  cega [fast, batch := 64]

end NavierStokes.Nonuniqueness.Exact.November
