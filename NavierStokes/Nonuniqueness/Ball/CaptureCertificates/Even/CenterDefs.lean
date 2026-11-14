/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.A
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles
public import CAS.Numerics.CenterBlockChecks

/-!
# The block checks of the even center
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The block check of the groups `(gA, gB)`: the center entries round
`m_a m_b E_ab / 2 ^ 147` plus the diagonal mass shift. -/
def evenCapBlock (gA gB : ℕ) : Bool :=
  centerBlockCheck evenLocTile evenLocPos evenLocSwap evenTileW evenTileS evenTileLit
    (fun g ↦ (evenGroup g).start) (fun g ↦ (evenGroup g).size) 82 evenCapMTab 106 evenCapA.getNat
    36 evenCapDgTab (2 ^ 147) (2 ^ 146) (slotBias 106 * 2 ^ 147) gA gB

end NavierStokes.Nonuniqueness.Ball
