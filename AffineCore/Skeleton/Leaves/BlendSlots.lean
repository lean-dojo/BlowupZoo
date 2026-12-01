/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.BlendTrackLetters

/-!
# Slots for the blend step

Three leaves for the blend step of a generic stage: the tracking letters of the readback
(`BlendTrackLettersRec`), the sharp rate (`BlendRateSharpRec`) and the gain of the blend along the
pre-steer path (`BlendGainRec`).
-/

public section

noncomputable section

open Set
open AffineCore.Protocol AffineCore.Skeleton.StageAux

namespace AffineCore.Leaves

open AffineCore.Protocol AffineCore.Skeleton.StageAux

/-- Every datum in generic standing satisfies the tracking letters `BlendTrackReadback.Letters`. -/
@[expose] def BlendTrackLettersRec : Prop :=
  ∀ d : LeafData, GenStanding d → BlendTrackReadback.Letters d

/-- Every datum in generic standing satisfies the sharp rate bound `BlendTrackReadback.RateSharp`.
-/
@[expose] def BlendRateSharpRec : Prop :=
  ∀ d : LeafData, GenStanding d → BlendTrackReadback.RateSharp d

/-- For a datum in generic standing, the pre-steer path from the blend start that solves the
pre-steer field over the blend has the blend gain. -/
@[expose] def BlendGainRec : Prop :=
  ∀ d : LeafData, GenStanding d →
    ODE.SolvesOn ((BoxesGeneric.setupAt d.pd d.j).preField d.pd.pr d.pd.th)
        ((BoxesGeneric.setupAt d.pd d.j).U d.pd.th)
        ((BoxesGeneric.setupAt d.pd d.j).ta d.pd.pr d.pd.th)
          ((BoxesGeneric.setupAt d.pd d.j).t1 d.pd.pr d.pd.th)
        ((BoxesGeneric.setupAt d.pd d.j).preSteer d.pd.pr d.pd.th) →
    (BoxesGeneric.setupAt d.pd d.j).preSteer d.pd.pr d.pd.th
      ((BoxesGeneric.setupAt d.pd d.j).ta d.pd.pr d.pd.th) =
        BoxesGeneric.blendStart d.pd d.j →
    (∀ t ∈ Icc ((BoxesGeneric.setupAt d.pd d.j).ta d.pd.pr d.pd.th)
      ((BoxesGeneric.setupAt d.pd d.j).t1 d.pd.pr d.pd.th),
        (BoxesGeneric.blendBoxes d.cB d.pd d.j).InRecovered
          ((BoxesGeneric.setupAt d.pd d.j).preSteer d.pd.pr d.pd.th t)) →
    (BoxesGrowth.growthBoxes d.cG.box (BoxesGeneric.setupAt d.pd d.j).P
        (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j)).InRecovered
          (BoxesGeneric.blendStart d.pd d.j) →
    Readings.Pamp (BoxesGeneric.blendStart d.pd d.j) (Fin.last d.j) =
      (BoxesGeneric.setupAt d.pd d.j).inp.target →
    Readings.slope (BoxesGeneric.blendStart d.pd d.j) (Fin.last d.j) /
        Readings.ustar d.pd.pr.eta (BoxesGeneric.setupAt d.pd d.j).P
          ((BoxesGeneric.setupAt d.pd d.j).ta d.pd.pr d.pd.th)
          (BoxesGeneric.blendStart d.pd d.j) (Fin.last d.j) ∈
      Icc (1 - d.L.kLogCoef * d.epsS) (1 + d.L.kLogCoef * d.epsS) →
    TrackLetters d.P d.cG d.cB d.L d.epsS d.pd d.j →
    BlendTrackReadback.Letters d →
    Real.log (Readings.Pamp ((BoxesGeneric.setupAt d.pd d.j).preSteer d.pd.pr d.pd.th
          ((BoxesGeneric.setupAt d.pd d.j).t1 d.pd.pr d.pd.th)) (Fin.last d.j) /
        Readings.Pamp (BoxesGeneric.blendStart d.pd d.j) (Fin.last d.j)) ∈
      Icc (1 - d.L.kBlendGain * d.epsS) (1 + d.L.kBlendGain * d.epsS)

end AffineCore.Leaves

end
