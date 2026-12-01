/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts

public import AffineCore.Skeleton.Leaves.StepFacts

/-!
# The steer data of Step B

We prove `blendData_of_recovered`, the steer-data part of Step B: at the end `t_1` of the blend the
state is close to the steer model. The length `χ_1` is within `kChi1 εs` of one, `|W|` is at most
`kW0 εs`, `v` is within `kV0 εs` of one, `κ(t_1) > 0`, and `ζ_{m,0}(t_1) = κ(t_1)(1 + e4)` with
`|e4| ≤ kE4 εs`. Used by `AffineCore.Construction.StageAnalysis.BlendStanding`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Construction.StageAnalysis.BlendData

open AffineCore AffineCore.StageAnalysis AffineCore.Protocol AffineCore.Leaves
open AffineCore.Leaves.StepFacts
open AffineCore.Skeleton AffineCore.Skeleton.StageAux

/-- Steer data at `t_1` for the member with kick `λ`: if the stage has no default, the member agrees
with the pre-steer trajectory at `t_1`, growth ends recovered, the blend ends in its recovered
boxes, `σ_{j-1} u* / N_{j+1}` is within relative `Kus εs` of one, and the letters satisfy
`(1 + k_logcoef)(1 + k_eigen)(1 + Kus)(1 + 2 k_χ1) ≤ 1 + k_V0`, then `BlendData` holds for the
family readout. -/
theorem blendData_of_recovered (d : LeafData) (hst : GenStanding d)
    (hND : (Readout.stageSetup d.pd d.j).NoDefault d.pd.pr d.pd.th)
    {lam : ℝ} (hl : lam ∈ Icc 0 (Readout.stageSetup d.pd d.j).inp.lamMax)
    (hfam1 : (Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) =
      (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th))
    (hsol : ODE.SolvesOn ((Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th lam)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
      ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).family d.pd.pr d.pd.th lam))
    (hUa : BoxesGeneric.blendStart d.pd d.j ∈ (Readout.stageSetup d.pd d.j).U d.pd.th)
    (hrecG : (StageSetup.Boxes.ofList (BoxesGrowth.growthList d.cG d.pd d.j)
        (BoxesGrowth.growthC d.cG d.pd d.j)).InRecovered (BoxesGeneric.blendStart d.pd d.j))
    (htarget : 0 < (Readout.stageSetup d.pd d.j).inp.target)
    (hrecB : (BoxesGeneric.blendBoxes d.cB d.pd d.j).InRecovered
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)))
    {Kus : ℝ} (hKus : 0 ≤ Kus)
    (hus : (Window.relTol (Kus * d.epsS)).Mem
      (Readout.sigma d.pd (d.j - 1) * BoxesGeneric.ustarAt d.pd d.j / N d.P d.N1 (d.j + 1)))
    (hdomV :
      (1 + d.L.kLogCoef) * (1 + d.L.kEigen) * (1 + Kus) * (1 + 2 * d.L.kChi1) ≤ 1 + d.L.kV0) :
    BlendData d.W d.L d.P d.eps d.epsS d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam)
      (d.j + 1) := by
  intro hm hBJ hH _ _
  set R := familyReadout d.W d.P d.N1 d.k (d.j + 1) lam
  have hlmax : lam ≤ R.lamMax d.P d.N1 d.k (d.j + 1) := by
    have h := hl.2
    change lam ≤ (Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1)
    rw [Skeleton.ReadoutDict.readout_lamMax_succ]; exact h
  have hF := SteerClosedFacts.facts_sched_of_closed (n := d.j) hst.hW hst.hP hst.hsmall hst.hschedF
    hND (by omega) hH le_rfl hBJ.2.1 hl.1 hlmax
  have hwin1 : Readout.tIn d.pd d.j ≤ Readout.tOne d.pd d.j ∧ Readout.tOne d.pd d.j ≤
      Readout.tB d.pd d.j :=
    ⟨hF.tA_chain.1.trans hF.tA_chain.2.1, hF.tA_chain.2.2⟩
  have hU1 : (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) ∈
      (Readout.stageSetup d.pd d.j).U d.pd.th := by
    rw [← hfam1]
    have hpd : protocolData d.W.CS d.P d.N1 d.k = d.pd := rfl
    have h := hF.tA_chain
    rw [hpd, (Skeleton.StageAux.Bridge.stage_times_eq d.pd d.j).1,
      (Skeleton.StageAux.Bridge.stage_times_eq d.pd d.j).2.2.1,
      (Skeleton.StageAux.Bridge.stage_times_eq d.pd d.j).2.2.2.1] at h
    exact hsol.mem _ ⟨h.1.trans h.2.1, h.2.2⟩
  have hχ1 := chiOne_window_of_recovered d hst hfam1 hwin1 hU1 hUa hrecG hrecB
  have hW0 := W0_of_recovered d hst hfam1 hwin1 hrecB
  have hv0 := v0_of_recovered d hst hfam1 hwin1 htarget hrecB hχ1 hKus hus hdomV
  have hκ1 : 0 < kappa R (d.j + 1) (R.tOne (d.j + 1)) := by
    rw [hF.tOne_eq]
    exact (kappa_family d hst hsol hwin1).2
  have hs1 : BoxesGeneric.tiltScaleAt d.pd d.j ≤ 1 / 2 := by
    have h := hF.sTilt_le
    change (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) d.j).sAngle ≤ 1 / 2
    rw [← Skeleton.ReadoutDict.readout_sTilt_succ d.W d.P d.N1 d.k d.j]
    exact h
  have he4 := e4_bound_of_recovered d hst hfam1 hwin1 hU1 hrecB hs1
  refine ⟨hχ1, hW0, hv0, hκ1, ?_, he4⟩
  unfold e4
  field_simp
  ring

end AffineCore.Construction.StageAnalysis.BlendData
