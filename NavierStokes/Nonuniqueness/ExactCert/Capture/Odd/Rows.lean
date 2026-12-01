/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Ball.OddLits
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups
public import CAS.Numerics.CenterBlockChecks
public import CAS.Numerics.CompactRows
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.OddLits
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups
public meta import CAS.Numerics.CenterBlockChecks

/-!
# The centre of the scaled odd pairing matrix

## Motivation

The test (4.75) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is a matrix inequality for the
`1260` odd modes. The certificate works with rational numbers. Which rational matrix stands for
the pairing matrix `P_ab = ∫_{B(0,32)} ⟪ψ_a, Q ψ_b⟫` of the November `Q`?

## The idea

The certified entry is `ρ_a ρ_b E_ab / 2³⁵` with an integer `E_ab` of the tile literals. With
level 8's scalings `σ_a = 2 ^ (0 - p_a)` and its rational frame scales, the entry `σ_a σ_b ρ̂_a
ρ̂_b E_ab / 2³⁵` is `m_a m_b E_ab / 2 ^ 189` for integer multipliers `m`. Lean computes its
rounding to the grid `2⁻⁴⁰` for all pairs when this module is elaborated. The block checks of the
modules `Block*` compare every stored entry with the tile literals.

## Main results

All for one example, the odd sector and the November `Q`.

* `oddCenterRows`, `oddCenterBlock`: the centre rows and the check of a block (definitions).
* `oddCenterRows_guard`: every entry is at most `slotBias 46` in absolute value.

## Relations

`centerRowSlots`, `centerBlockCheck` (SymLean, `CAS/Numerics/CenterBlockChecks.lean`);
`oddTileLit` (`ExactCert/Ball/OddLits.lean`); level 8's tables `oddCapMTab`, `oddLocTile`,
`oddGroup`. Level 8's centre for its March matrix is `oddCapA`; it adds a diagonal mass shift,
which is absent here.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball

/-- The rows of the centre of `σ P σ` on the grid `2 ^ (-40)`, in slots of `107` bits, computed
during elaboration from the tile literals of the November matrix (`centerRowSlots`) with level
8's multipliers `oddCapMTab`; there is no diagonal term. -/
def oddCenterRows : Binary64WordTree 1260 :=
  computed_rows% 107 1260 (fun b ↦
    centerRowSlots oddLocTile oddLocPos oddLocSwap oddTileW oddTileS oddTileLit
      (fun g ↦ (oddGroup g).start) (fun g ↦ (oddGroup g).size) 95
      (fun b ↦ if h : b < 1260 then oddGroupOf ⟨b, h⟩ else 0) 79 oddCapMTab 1 0
      149 107 b)

/-- The block check of the groups `(gA, gB)`: every centre entry rounds
`m_a m_b E_ab / 2 ^ 149`, with `E_ab` the certified integer of the tile literals. -/
def oddCenterBlock (gA gB : ℕ) : Bool :=
  centerBlockCheck oddLocTile oddLocPos oddLocSwap oddTileW oddTileS oddTileLit
    (fun g ↦ (oddGroup g).start) (fun g ↦ (oddGroup g).size) 79 oddCapMTab 107
    oddCenterRows.getNat 1 0 (2 ^ 149) (2 ^ 148) (slotBias 107 * 2 ^ 149) gA gB

/-- Each of the `1260` centre rows has `1260` slots of `107` bits and passes the signed guard of
`46` bits, so every entry is at most `slotBias 46` in absolute value. -/
theorem oddCenterRows_guard :
    ∀ i : Fin 1260, signedGuardCheck 107 46 1260 (oddCenterRows.getNat i.val) = true := by
  cega [fast, batch := 64]

end NavierStokes.Nonuniqueness.Exact.November
