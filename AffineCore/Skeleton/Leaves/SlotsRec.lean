/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Leaves.TrackLetters

/-!
# Slots for the tracking letters

Two leaves for a datum in generic standing: the tracking letters hold (`TrackLettersRec`), and
the slope of the newest layer at the start of the blend lies in its band (`SlopeBandTaRec`).
-/

public section

open Set
open AffineCore.Protocol AffineCore.Skeleton.StageAux

namespace AffineCore
namespace Leaves

/-- Every datum in generic standing satisfies `TrackLetters` at its stage. -/
@[expose] def TrackLettersRec : Prop :=
  ∀ d : LeafData, GenStanding d → TrackLetters d.P d.cG d.cB d.L d.epsS d.pd d.j

/-- For a datum in generic standing whose growth path is recovered and solves the growth field, the
slope of the newest layer at the blend start, relative to `ustar`, lies in the band of the blend. -/
@[expose] def SlopeBandTaRec : Prop :=
  ∀ d : LeafData, GenStanding d →
    let pd := d.pd
    let Sset := Readout.stageSetup pd d.j
    (∀ t ∈ Icc Sset.tin Sset.thor,
      ((recordOf d).gBoxes pd d.j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Readings.slope (BoxesGeneric.blendStart pd d.j) (Fin.last d.j) /
        Readings.ustar pd.pr.eta (BoxesGeneric.setupAt pd d.j).P
          ((BoxesGeneric.setupAt pd d.j).ta pd.pr pd.th) (BoxesGeneric.blendStart pd d.j)
            (Fin.last d.j) ∈
      Icc (1 - d.L.kLogCoef * d.epsS) (1 + d.L.kLogCoef * d.epsS)

end Leaves
end AffineCore
