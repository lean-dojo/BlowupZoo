/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Statement.StageAnalysis.Induction
public import AffineCore.Skeleton.Statement.StageAnalysis.Accumulation
public import AffineCore.Skeleton.Framework.StageAux.CloseStep

/-!
# The export leaves of Lemma S

After a generic stage has run, its conclusions are exported as the facts of Lemma S up to the end
`tB` of the next stage. `CloseStatements` collects the closed statements of the steps of Lemma S
that the export and close leaves assume: the identities of Lemma 4.1, the growth, blend, steer and
`H` steps, Lemmas 4.13 and 4.14, and the facts about roots, landing values and the clock. Each
export leaf `LemSGenExport*` is `GenExport` with one part `LemS*UpTo` of `ReadoutFactsUpTo` as
its conclusion, and `upTo_of_exports` assembles them into the facts up to `tB (j + 1)` from the
facts up to `tIn (j + 1)`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves

open Protocol Protocol.StageSetup

/-- The closed statements of the steps of Lemma S that the export and close leaves assume. -/
structure CloseStatements : Prop where
  /-- The closed form of the identities of Lemma 4.1. -/
  identities : StageAnalysis.LayerIdentitiesStatement
  /-- The closed form of the step `GrowthStep`. -/
  stepG : StageAnalysis.GrowthStepStatement
  /-- The closed form of the step `GrowthExact`. -/
  growthExact : StageAnalysis.GrowthExactStatement
  /-- The closed form of the step `GrowthReach`. -/
  growthReach : StageAnalysis.GrowthReachStatement
  /-- The closed form of the step `GrowthTight`. -/
  growthTight : StageAnalysis.GrowthTightStatement
  /-- The closed form of the step `GrowthTopPair`. -/
  growthTopPair : StageAnalysis.GrowthTopPairStatement
  /-- The closed form of the step `GrowthBox`. -/
  growthBox : StageAnalysis.GrowthBoxStatement
  /-- The closed form of the step `GrowthHitBox`. -/
  growthHitBox : StageAnalysis.GrowthHitBoxStatement
  /-- The closed form of the step `BlendStep`. -/
  stepB : StageAnalysis.BlendStepStatement
  /-- The closed form of the step `BlendBox`. -/
  blendBox : StageAnalysis.BlendBoxStatement
  /-- The closed form of the step `BlendGain`. -/
  blendGain : StageAnalysis.BlendGainStatement
  /-- The closed form of the step `BlendTopPair`. -/
  blendTopPair : StageAnalysis.BlendTopPairStatement
  /-- The closed form of the step `SteerPrescription`. -/
  stepS : StageAnalysis.SteerPrescriptionStatement
  /-- The closed form of the reduction of Lemma 4.14. -/
  reduction : StageAnalysis.SteerReductionStatement
  /-- The closed form of the steering model of Lemma 4.14. -/
  model : StageAnalysis.SteerReductionModelStatement
  /-- The closed form of the landing signs of Lemma 4.14. -/
  signs : StageAnalysis.SteerReductionSignsStatement
  /-- The closed form of part (a) of Lemma 4.13 on the strain of the older layers. -/
  oldStrain_a : StageAnalysis.OldStrainAnglesStatement
  /-- The closed form of part (b) of Lemma 4.13. -/
  oldStrain_b : StageAnalysis.OldStrainErrorsStatement
  /-- The closed form of part (c) of Lemma 4.13. -/
  oldStrain_c : StageAnalysis.OldStrainCoeffsStatement
  /-- The closed form of part (d) of Lemma 4.13. -/
  oldStrain_d : StageAnalysis.OldStrainDriftStatement
  /-- The closed form of the step `Closure`. -/
  closure : StageAnalysis.ClosureClosed
  /-- The closed form of the step `Root`. -/
  root : StageAnalysis.RootClosed
  /-- The closed form of the step `LandingValues`. -/
  landingValues : StageAnalysis.LandingValuesClosed
  /-- The closed form of the step `PsidotCeiling`. -/
  psidotCeiling : StageAnalysis.PsidotCeilingClosed
  /-- The closed form of the step `SteerMasses`. -/
  steerMasses : StageAnalysis.SteerMassesClosed
  /-- The closed form of the step `Witness`. -/
  witness : StageAnalysis.WitnessClosed
  /-- The closed form of the step `ClockStep`. -/
  clockStep : StageAnalysis.ClockStepClosed
  /-- The closed form of the step `HoldAfterLanding`. -/
  holdAfterLanding : StageAnalysis.HoldAfterLandingStatement
  /-- The closed form of the step `HoldOlderLayers`. -/
  holdOlderLayers : StageAnalysis.HoldOlderLayersStatement
  /-- The closed form of the step `HoldLayerBelow`. -/
  holdLayerBelow : StageAnalysis.HoldLayerBelowStatement
  /-- The closed form of the step `HoldTimeline`. -/
  holdTimeline : StageAnalysis.HoldTimelineStatement
  /-- The closed form of the step `HoldAngles`. -/
  holdAngles : StageAnalysis.HoldAnglesStatement
  /-- The closed form of the step `HoldLengths`. -/
  holdLengths : StageAnalysis.HoldLengthsStatement
  /-- The closed form of the step `HoldTails`. -/
  holdTails : StageAnalysis.HoldTailsStatement
  /-- The closed form of the step `HoldStrainMass`. -/
  holdStrainMass : StageAnalysis.HoldStrainMassStatement
  /-- The closed form of the step `HoldFlowMaps`. -/
  holdFlowMaps : StageAnalysis.HoldFlowMapsStatement
  /-- The closed form of the step `HoldFrames`. -/
  holdFrames : StageAnalysis.HoldFramesStatement
  /-- The closed form of the step `Accumulation`. -/
  accumulation : StageAnalysis.AccumulationClosed
  /-- The closed form of the frame bound `KframeBound`. -/
  Kframe : StageAnalysis.KframeBoundClosed
  /-- The closed form of the step `Causality`. -/
  causality : StageAnalysis.CausalityClosed

/-- The form of an export leaf with conclusion `Q`: for a datum in generic standing whose stage
has its conclusions, times and schedule facts and whose next stage starts at the right index, the
facts of Lemma S up to `tIn (j + 1)` give `Q d`. -/
@[expose] def GenExport (R : LeafData → StageBoxLists) (Q : LeafData → Prop) : Prop :=
  ∀ d : LeafData, GenStanding d → CloseStatements →
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) →
    Skeleton.StageAux.CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1) →
    SchedFacts d.P d.N1 d.k d.S (d.j + 1) →
    Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1 →
    StageAnalysis.ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)) →
    Q d

/-- Export leaf for part (a) of the facts of Lemma S: for a datum in generic standing whose stage
has its conclusions, times and schedule facts and whose next stage starts at the right index, the
facts up to `tIn (j + 1)` give `StirringAngleSmoothUpTo` up to `tB (j + 1)`. -/
@[expose] def GenExportStirringAngleSmooth (R : LeafData → StageBoxLists) : Prop :=
  GenExport R fun d ↦ StageAnalysis.StirringAngleSmoothUpTo d.S (d.S.tB (d.j + 1))

/-- Export leaf for part (c) of the facts of Lemma S: for a datum in generic standing whose stage
has its conclusions, times and schedule facts and whose next stage starts at the right index, the
facts up to `tIn (j + 1)` give `CovectorAmplitudeBoundsUpTo` up to `tB (j + 1)`. -/
@[expose] def GenExportCovectorAmplitudeBounds (R : LeafData → StageBoxLists) : Prop :=
  GenExport R fun d ↦ StageAnalysis.CovectorAmplitudeBoundsUpTo d.W d.P d.eps d.N1 d.k d.S
      (d.S.tB (d.j + 1))

/-- Export leaf for part (d) of the facts of Lemma S: for a datum in generic standing whose stage
has its conclusions, times and schedule facts and whose next stage starts at the right index, the
facts up to `tIn (j + 1)` give `VorticityScaleBoundsUpTo` up to `tB (j + 1)`. -/
@[expose] def GenExportVorticityScaleBounds (R : LeafData → StageBoxLists) : Prop :=
  GenExport R fun d ↦ StageAnalysis.VorticityScaleBoundsUpTo d.W d.P d.eps d.N1 d.S
      (d.S.tB (d.j + 1))

/-- Export leaf for part (e) of the facts of Lemma S: for a datum in generic standing whose stage
has its conclusions, times and schedule facts and whose next stage starts at the right index, the
facts up to `tIn (j + 1)` give `AngleBoundsUpTo` up to `tB (j + 1)`. -/
@[expose] def GenExportAngleBounds (R : LeafData → StageBoxLists) : Prop :=
  GenExport R fun d ↦ StageAnalysis.AngleBoundsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for part (f) of the facts of Lemma S: for a datum in generic standing whose stage
has its conclusions, times and schedule facts and whose next stage starts at the right index, the
facts up to `tIn (j + 1)` give `FlowMapBoundsUpTo` up to `tB (j + 1)`. -/
@[expose] def GenExportFlowMapBounds (R : LeafData → StageBoxLists) : Prop :=
  GenExport R fun d ↦ StageAnalysis.FlowMapBoundsUpTo d.W d.P d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for the landing clauses (+) of the facts of Lemma S: for a datum in generic standing
whose stage has its conclusions, times and schedule facts and whose next stage starts at the right
index, the facts up to `tIn (j + 1)` give `LandingBoundsUpTo` up to `tB (j + 1)`. -/
@[expose] def GenExportLandingBounds (R : LeafData → StageBoxLists) : Prop :=
  GenExport R fun d ↦ StageAnalysis.LandingBoundsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for the junction regularity of the facts of Lemma S: for a datum in generic standing
whose stage has its conclusions, times and schedule facts and whose next stage starts at the right
index, the facts up to `tIn (j + 1)` given part (c) give `JunctionRegularityUpTo` up to
`tB (j + 1)`. -/
@[expose] def GenExportJunctionRegularity (R : LeafData → StageBoxLists) : Prop :=
  GenExport R fun d ↦ StageAnalysis.CovectorAmplitudeBoundsUpTo d.W d.P d.eps d.N1 d.k d.S
      (d.S.tB (d.j + 1)) →
    StageAnalysis.JunctionRegularityUpTo d.P d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for the coefficient bounds (H4) of the facts of Lemma S: for a datum in generic
standing whose stage has its conclusions, times and schedule facts and whose next stage starts at
the right index, the facts up to `tIn (j + 1)` give `CoefficientBoundsUpTo` up to `tB (j + 1)`. -/
@[expose] def GenExportCoefficientBounds (R : LeafData → StageBoxLists) : Prop :=
  GenExport R fun d ↦ StageAnalysis.CoefficientBoundsUpTo d.W d.P d.eps d.N1 d.k d.S
      (d.S.tB (d.j + 1))

/-- Export leaf for the part of the facts of Lemma S that bounds the core vorticity at the landings:
for a datum in generic standing whose stage has its conclusions, times and schedule facts and whose
next stage starts at the right index, the facts up to `tIn (j + 1)` give
`CoreVorticityLowerBoundUpTo` up to `tB (j + 1)`. -/
@[expose] def GenExportCoreVorticityLowerBound (R : LeafData → StageBoxLists) : Prop :=
  GenExport R fun d ↦ StageAnalysis.CoreVorticityLowerBoundUpTo d.W d.P d.eps d.N1 d.k d.S
      (d.S.tB (d.j + 1))

/-- Export leaf for the ramp-up bounds of the facts of Lemma S: for a datum in generic standing
whose stage has its conclusions, times and schedule facts and whose next stage starts at the right
index, the facts up to `tIn (j + 1)` give `RampUpBoundsUpTo` up to `tB (j + 1)`. -/
@[expose] def GenExportRampUpBounds (R : LeafData → StageBoxLists) : Prop :=
  GenExport R fun d ↦ StageAnalysis.RampUpBoundsUpTo d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for part (b) of the facts of Lemma S: for a datum in generic standing whose stage
has its conclusions, times and schedule facts and whose next stage starts at the right index, the
facts up to `tIn (j + 1)` give `TimelineUpTo` up to `tB (j + 1)`. -/
@[expose] def GenExportTimeline (R : LeafData → StageBoxLists) : Prop :=
  GenExport R fun d ↦ StageAnalysis.TimelineUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for the no default part of the facts of Lemma S: for a datum in generic standing
whose stage has its conclusions, times and schedule facts and whose next stage starts at the right
index, the facts up to `tIn (j + 1)` give `HitsBeforeHorizonUpTo` up to `tB (j + 1)`. -/
@[expose] def GenExportHitsBeforeHorizon (R : LeafData → StageBoxLists) : Prop :=
  GenExport R fun d ↦ StageAnalysis.HitsBeforeHorizonUpTo d.W d.P d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for the loop equations of the facts of Lemma S: for a datum in generic standing
whose stage has its conclusions, times and schedule facts and whose next stage starts at the right
index, the facts up to `tIn (j + 1)` give `LoopEquationsUpTo` up to `tB (j + 1)`. -/
@[expose] def GenExportLoopEquations (R : LeafData → StageBoxLists) : Prop :=
  GenExport R fun d ↦ StageAnalysis.LoopEquationsUpTo d.P d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- The thirteen export leaves of a box record. -/
structure ExportHeads (R : LeafData → StageBoxLists) : Prop where
  /-- The export leaf `GenExportStirringAngleSmooth`. -/
  a : GenExportStirringAngleSmooth R
  /-- The export leaf `GenExportCovectorAmplitudeBounds`. -/
  c : GenExportCovectorAmplitudeBounds R
  /-- The export leaf `GenExportVorticityScaleBounds`. -/
  d : GenExportVorticityScaleBounds R
  /-- The export leaf `GenExportAngleBounds`. -/
  e : GenExportAngleBounds R
  /-- The export leaf `GenExportFlowMapBounds`. -/
  f : GenExportFlowMapBounds R
  /-- The export leaf `GenExportLandingBounds`. -/
  plus : GenExportLandingBounds R
  /-- The export leaf `GenExportJunctionRegularity`. -/
  J : GenExportJunctionRegularity R
  /-- The export leaf `GenExportCoefficientBounds`. -/
  H4 : GenExportCoefficientBounds R
  /-- The export leaf `GenExportCoreVorticityLowerBound`. -/
  W : GenExportCoreVorticityLowerBound R
  /-- The export leaf `GenExportRampUpBounds`. -/
  ramp : GenExportRampUpBounds R
  /-- The export leaf `GenExportTimeline`. -/
  b : GenExportTimeline R
  /-- The export leaf `GenExportHitsBeforeHorizon`. -/
  nodefault : GenExportHitsBeforeHorizon R
  /-- The export leaf `GenExportLoopEquations`. -/
  loop : GenExportLoopEquations R

/-- The export leaves give the facts of Lemma S up to the end `tB (j + 1)` of the next stage, from
those up to its start, for a datum in generic standing. -/
theorem upTo_of_exports (R : LeafData → StageBoxLists) (hE : ExportHeads R) (hS : CloseStatements)
    (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j))
    (hT : Skeleton.StageAux.CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1))
    (hSch : SchedFacts d.P d.N1 d.k d.S (d.j + 1))
    (hidxB : Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hF : StageAnalysis.ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1))) :
    StageAnalysis.ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1)) :=
  have hc := hE.c d hst hS hC hT hSch hidxB hF
  { a := hE.a d hst hS hC hT hSch hidxB hF
    c := hc
    d := hE.d d hst hS hC hT hSch hidxB hF
    e := hE.e d hst hS hC hT hSch hidxB hF
    f := hE.f d hst hS hC hT hSch hidxB hF
    plus := hE.plus d hst hS hC hT hSch hidxB hF
    junctions := hE.J d hst hS hC hT hSch hidxB hF hc
    H4 := hE.H4 d hst hS hC hT hSch hidxB hF
    witness := hE.W d hst hS hC hT hSch hidxB hF
    ramp := hE.ramp d hst hS hC hT hSch hidxB hF
    b := hE.b d hst hS hC hT hSch hidxB hF
    nodefault := hE.nodefault d hst hS hC hT hSch hidxB hF
    loop := hE.loop d hst hS hC hT hSch hidxB hF }

end Leaves
end AffineCore
