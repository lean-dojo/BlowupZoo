/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups
public import CAS.Numerics.CenterBlockChecks
public import CAS.Numerics.CompactRows
public import PDE.Analysis.Matrix.CenterCertificates
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenTiles
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups
public meta import CAS.Numerics.CenterBlockChecks

/-!
# The center of the even capture certificates

The center rows `evenCapA`, computed from the
certified pairing entries during elaboration, the center `evenCapCenter` and the scaling
`evenCapSigma`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The rows of the center of `σ A_δ σ` on the grid `2 ^ (-40)`, in slots of `106` bits,
computed during elaboration from the tile literals (`centerRowSlots`); the shards
`Center*` check every entry against the certified entries. -/
def evenCapA : Binary64WordTree 1257 :=
  computed_rows% 106 1257 (fun b ↦
    centerRowSlots evenLocTile evenLocPos evenLocSwap evenTileW evenTileS evenTileLit
      (fun g ↦ (evenGroup g).start) (fun g ↦ (evenGroup g).size) 96
      (fun b ↦ if h : b < 1257 then evenGroupOf ⟨b, h⟩ else 0) 82 evenCapMTab 36 evenCapDgTab
      147 106 b)

/-- The center `c_kl` of the scaled shifted compensation matrix. -/
noncomputable def evenCapCenter (k l : Fin 1257) : ℝ :=
  (signedSlot 106 k.val (evenCapA.getNat l.val) : ℝ) / 2 ^ 40

/-- The scaling `σ_k = 2 ^ (3 - p_k)`. -/
noncomputable def evenCapSigma (k : Fin 1257) : ℝ := (2 : ℝ) ^ 3 * ((2 : ℝ) ^ evenCapP k)⁻¹

end NavierStokes.Nonuniqueness.Ball
