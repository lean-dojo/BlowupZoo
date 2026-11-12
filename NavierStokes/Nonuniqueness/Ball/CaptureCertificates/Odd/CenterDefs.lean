/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.A
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles
public import CAS.Numerics.CenterBlockChecks

/-!
# The block checks of the odd center
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The block check of the groups `(gA, gB)`: the center entries round
`m_a m_b E_ab / 2 ^ 149` plus the diagonal mass shift. -/
def oddCapBlock (gA gB : ℕ) : Bool :=
  centerBlockCheck oddLocTile oddLocPos oddLocSwap oddTileW oddTileS oddTileLit
    (fun g ↦ (oddGroup g).start) (fun g ↦ (oddGroup g).size) 79 oddCapMTab 109 oddCapA.getNat
    36 oddCapDgTab (2 ^ 149) (2 ^ 148) (slotBias 109 * 2 ^ 149) gA gB

end NavierStokes.Nonuniqueness.Ball
