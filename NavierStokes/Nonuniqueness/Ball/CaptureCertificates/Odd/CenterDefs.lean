/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.A
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles
public import CAS.Numerics.CenterBlockChecks

/-!
# The block checks of the odd center

The center rows of the odd capture certificates are computed during elaboration from certified
pairing entries `E_ab`, so every entry has to be checked afterwards. `oddCapBlock` is the Boolean
check for two groups `gA` and `gB` of modes: each stored center entry is the rounding of
`m_a m_b E_ab / 2 ^ 149`, plus the mass shift on the diagonal. The 43 shards `Center00` to
`Center42` evaluate it in the kernel, and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.CenterAll` joins them.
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
