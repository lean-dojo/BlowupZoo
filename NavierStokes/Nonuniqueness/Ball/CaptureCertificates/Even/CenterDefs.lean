/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.A
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles
public import CAS.Numerics.CenterBlockChecks

/-!
# The block checks of the even center

The center rows of the even capture certificates are computed during elaboration from certified
pairing entries `E_ab`, so every entry has to be checked afterwards. `evenCapBlock` is the Boolean
check for two groups `gA` and `gB` of modes: each stored center entry is the rounding of
`m_a m_b E_ab / 2 ^ 147`, plus the mass shift on the diagonal. The 44 shards `Center00` to
`Center43` evaluate it in the kernel, and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.CenterAll` joins them.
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
