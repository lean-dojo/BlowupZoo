/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups
public import CAS.Numerics.CenterBlockChecks
public import CAS.Numerics.CompactRows
public import PDE.Analysis.Matrix.CenterCertificates
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddTiles
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups
public meta import CAS.Numerics.CenterBlockChecks

/-!
# The center of the odd capture certificates

The center rows `oddCapA`, computed from the
certified pairing entries during elaboration, the center `oddCapCenter` and the scaling
`oddCapSigma`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The rows of the center of `σ A_δ σ` on the grid `2 ^ (-40)`, in slots of `109` bits,
computed during elaboration from the tile literals (`centerRowSlots`); the shards
`Center*` check every entry against the certified entries. -/
def oddCapA : Binary64WordTree 1260 :=
  computed_rows% 109 1260 (fun b ↦
    centerRowSlots oddLocTile oddLocPos oddLocSwap oddTileW oddTileS oddTileLit
      (fun g ↦ (oddGroup g).start) (fun g ↦ (oddGroup g).size) 95
      (fun b ↦ if h : b < 1260 then oddGroupOf ⟨b, h⟩ else 0) 79 oddCapMTab 36 oddCapDgTab
      149 109 b)

/-- The center `c_kl` of the scaled shifted compensation matrix. -/
noncomputable def oddCapCenter (k l : Fin 1260) : ℝ :=
  (signedSlot 109 k.val (oddCapA.getNat l.val) : ℝ) / 2 ^ 40

/-- The scaling `σ_k = 2 ^ (0 - p_k)`. -/
noncomputable def oddCapSigma (k : Fin 1260) : ℝ := (2 : ℝ) ^ 0 * ((2 : ℝ) ^ oddCapP k)⁻¹

end NavierStokes.Nonuniqueness.Ball
