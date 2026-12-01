/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.OldStrain
import AffineCore.Skeleton.Framework.StageAux.OldStrainErrorsCore

/-!
# Lemma 4.13 (b), the error terms, on the kick family

We prove `OldStrainErrorsStatement` from part (a). The window facts, the positivity of the letters
and their dominations are read off the standing hypotheses and passed with part (a) to
`OldStrainErrorsCore.main`, which bounds the error terms `E1`, `E2`, `E3`, the strain sums `Σ_j`,
the old gradient and `Fblend`.
-/

public section

namespace AffineCore.StageAnalysis

open Set
open AffineCore.Skeleton.StageAux


/-- Given part (a) of Lemma 4.13 on the kick family, part (b) holds there as well: along every
family readout of a stage `m ≥ 2` the error terms, the strain sums, the feedback of the flat layer
below, the old gradient and `Fblend` obey the bounds of `OldStrainErrors`. -/
theorem OldStrainErrorsStatement.proof (ha : OldStrainAnglesStatement) :
    OldStrainErrorsStatement := by
  intro W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF m hND lam hlam t'
  have hε4 : ε ≤ 1 / 4 := (hε'.trans (min_le_left _ _)).trans (min_le_left _ _)
  exact OldStrainErrorsCore.main W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t'
    hW.cW_pos (by linarith only [hW.CW_gt, hW.vbar_gt]) hW.cvth_pos
    (by linarith only [hW.Cvth_gt]) (by linarith only [hC.CWall_gt, hP.cLam_pos])
    hε4 hεs hSm.epss_le_half hP.sStar_pos hC.sStar_le (by linarith only [hP.one_le_A0])
    (OldStrainErrorsCore.eta_mem P.eta hP.eta_mono hP.eta_zero hP.eta_one)
    hL.kE23_pos.le hL.kE1_pos.le hL.kSigmaSum_pos.le hD.kE23_dom hD.kE1_dom hD.kSigmaSum_dom
    hD.kSigmaEps_dom hD.kOldGrad_dom hD.kF_dom (fun _ _ ↦ rfl) hSF
    (ha W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF m hND lam hlam t')

end AffineCore.StageAnalysis
