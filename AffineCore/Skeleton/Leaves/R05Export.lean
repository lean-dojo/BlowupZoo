/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Statement.LemmaS.Induction
public import AffineCore.Skeleton.Statement.LemmaS.Accumulation
public import AffineCore.Skeleton.Framework.StageAux.CloseStep

/-!
# The export leaves of Lemma S

After a generic stage has run, its conclusions are exported as the facts of Lemma S up to the end
`tB` of the next stage. `CloseStatements` collects the closed statements of the steps of Lemma S
that the export and close leaves assume: the identities of Lemma 4.1, the growth, blend, steer and
`H` steps, Lemmas 4.13 and 4.14, and the facts about roots, landing values and the clock. Each
export leaf `LemSGenExport*` is `LemSGenExport` with one part `LemS*UpTo` of `LemmaSFactsUpTo` as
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
  identities : LemmaS.LayerIdentitiesStatement
  /-- The closed form of the step `StepG`. -/
  stepG : LemmaS.StepGClosed
  /-- The closed form of the step `StepGExact`. -/
  growthExact : LemmaS.StepGExactClosed
  /-- The closed form of the step `StepGReach`. -/
  growthReach : LemmaS.StepGReachClosed
  /-- The closed form of the step `StepGTight`. -/
  growthTight : LemmaS.StepGTightClosed
  /-- The closed form of the step `StepGTop`. -/
  growthTopPair : LemmaS.StepGTopClosed
  /-- The closed form of the step `StepGBox`. -/
  growthBox : LemmaS.StepGBoxClosed
  /-- The closed form of the step `StepGHitBox`. -/
  growthHitBox : LemmaS.StepGHitBoxClosed
  /-- The closed form of the step `StepB`. -/
  stepB : LemmaS.StepBClosed
  /-- The closed form of the step `StepBBox`. -/
  blendBox : LemmaS.StepBBoxClosed
  /-- The closed form of the step `StepBGain`. -/
  blendGain : LemmaS.StepBGainClosed
  /-- The closed form of the step `StepBTopPair`. -/
  blendTopPair : LemmaS.StepBTopPairClosed
  /-- The closed form of the step `StepS`. -/
  stepS : LemmaS.StepSClosed
  /-- The closed form of the reduction of Lemma 4.14. -/
  reduction : LemmaS.SteerReductionStatement
  /-- The closed form of the steering model of Lemma 4.14. -/
  model : LemmaS.SteerReductionModelStatement
  /-- The closed form of the landing signs of Lemma 4.14. -/
  signs : LemmaS.SteerReductionSignsStatement
  /-- The closed form of part (a) of Lemma 4.13 on the strain of the older layers. -/
  oldStrain_a : LemmaS.OldStrainAnglesStatement
  /-- The closed form of part (b) of Lemma 4.13. -/
  oldStrain_b : LemmaS.OldStrainErrorsStatement
  /-- The closed form of part (c) of Lemma 4.13. -/
  oldStrain_c : LemmaS.OldStrainCoeffsStatement
  /-- The closed form of part (d) of Lemma 4.13. -/
  oldStrain_d : LemmaS.OldStrainDriftStatement
  /-- The closed form of the step `Closure`. -/
  closure : LemmaS.ClosureClosed
  /-- The closed form of the step `Root`. -/
  root : LemmaS.RootClosed
  /-- The closed form of the step `LandingValues`. -/
  landingValues : LemmaS.LandingValuesClosed
  /-- The closed form of the step `PsidotCeiling`. -/
  psidotCeiling : LemmaS.PsidotCeilingClosed
  /-- The closed form of the step `SteerMasses`. -/
  steerMasses : LemmaS.SteerMassesClosed
  /-- The closed form of the step `Witness`. -/
  witness : LemmaS.WitnessClosed
  /-- The closed form of the step `ClockStep`. -/
  clockStep : LemmaS.ClockStepClosed
  /-- The closed form of the step `StepHI`. -/
  holdAfterLanding : LemmaS.HoldAfterLandingStatement
  /-- The closed form of the step `StepHIi`. -/
  holdOlderLayers : LemmaS.HoldOlderLayersStatement
  /-- The closed form of the step `StepHIii`. -/
  holdLayerBelow : LemmaS.HoldLayerBelowStatement
  /-- The closed form of the step `StepHIv`. -/
  holdTimeline : LemmaS.HoldTimelineStatement
  /-- The closed form of the step `StepHV`. -/
  holdAngles : LemmaS.HoldAnglesStatement
  /-- The closed form of the step `StepHVi`. -/
  holdLengths : LemmaS.HoldLengthsStatement
  /-- The closed form of the step `StepHVii`. -/
  holdTails : LemmaS.HoldTailsStatement
  /-- The closed form of the step `HoldStrainMass`. -/
  holdStrainMass : LemmaS.HoldStrainMassStatement
  /-- The closed form of the step `HoldFlowMaps`. -/
  holdFlowMaps : LemmaS.HoldFlowMapsStatement
  /-- The closed form of the step `StepHViii`. -/
  holdFrames : LemmaS.HoldFramesStatement
  /-- The closed form of the step `Accumulation`. -/
  accumulation : LemmaS.AccumulationClosed
  /-- The closed form of the frame bound `KframeBound`. -/
  Kframe : LemmaS.KframeBoundClosed
  /-- The closed form of the step `Causality`. -/
  causality : LemmaS.CausalityClosed

/-- The form of an export leaf with conclusion `Q`: for a datum in generic standing whose stage
has its conclusions, times and schedule facts and whose next stage starts at the right index, the
facts of Lemma S up to `tIn (j + 1)` give `Q d`. -/
@[expose] def LemSGenExport (R : LeafData → StageBoxLists) (Q : LeafData → Prop) : Prop :=
  ∀ d : LeafData, GenStanding d → CloseStatements →
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) →
    Skeleton.StageAux.CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1) →
    SchedFacts d.P d.N1 d.k d.S (d.j + 1) →
    Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1 →
    LemmaS.LemmaSFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)) →
    Q d

/-- Export leaf for part (a) of the facts of Lemma S: for a datum in generic standing whose stage
has its conclusions, times and schedule facts and whose next stage starts at the right index, the
facts up to `tIn (j + 1)` give `LemSAUpTo` up to `tB (j + 1)`. -/
@[expose] def LemSGenExportA (R : LeafData → StageBoxLists) : Prop :=
  LemSGenExport R fun d ↦ LemmaS.LemSAUpTo d.S (d.S.tB (d.j + 1))

/-- Export leaf for part (c) of the facts of Lemma S: for a datum in generic standing whose stage
has its conclusions, times and schedule facts and whose next stage starts at the right index, the
facts up to `tIn (j + 1)` give `LemSCUpTo` up to `tB (j + 1)`. -/
@[expose] def LemSGenExportC (R : LeafData → StageBoxLists) : Prop :=
  LemSGenExport R fun d ↦ LemmaS.LemSCUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for part (d) of the facts of Lemma S: for a datum in generic standing whose stage
has its conclusions, times and schedule facts and whose next stage starts at the right index, the
facts up to `tIn (j + 1)` give `LemSDUpTo` up to `tB (j + 1)`. -/
@[expose] def LemSGenExportD (R : LeafData → StageBoxLists) : Prop :=
  LemSGenExport R fun d ↦ LemmaS.LemSDUpTo d.W d.P d.eps d.N1 d.S (d.S.tB (d.j + 1))

/-- Export leaf for part (e) of the facts of Lemma S: for a datum in generic standing whose stage
has its conclusions, times and schedule facts and whose next stage starts at the right index, the
facts up to `tIn (j + 1)` give `LemSEUpTo` up to `tB (j + 1)`. -/
@[expose] def LemSGenExportE (R : LeafData → StageBoxLists) : Prop :=
  LemSGenExport R fun d ↦ LemmaS.LemSEUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for part (f) of the facts of Lemma S: for a datum in generic standing whose stage
has its conclusions, times and schedule facts and whose next stage starts at the right index, the
facts up to `tIn (j + 1)` give `LemSFUpTo` up to `tB (j + 1)`. -/
@[expose] def LemSGenExportF (R : LeafData → StageBoxLists) : Prop :=
  LemSGenExport R fun d ↦ LemmaS.LemSFUpTo d.W d.P d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for the landing clauses (+) of the facts of Lemma S: for a datum in generic standing
whose stage has its conclusions, times and schedule facts and whose next stage starts at the right
index, the facts up to `tIn (j + 1)` give `LemSPlusUpTo` up to `tB (j + 1)`. -/
@[expose] def LemSGenExportPlus (R : LeafData → StageBoxLists) : Prop :=
  LemSGenExport R fun d ↦ LemmaS.LemSPlusUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for the junction regularity of the facts of Lemma S: for a datum in generic standing
whose stage has its conclusions, times and schedule facts and whose next stage starts at the right
index, the facts up to `tIn (j + 1)` given part (c) give `LemSJUpTo` up to `tB (j + 1)`. -/
@[expose] def LemSGenExportJ (R : LeafData → StageBoxLists) : Prop :=
  LemSGenExport R fun d ↦ LemmaS.LemSCUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1)) →
    LemmaS.LemSJUpTo d.P d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for the coefficient bounds (H4) of the facts of Lemma S: for a datum in generic
standing whose stage has its conclusions, times and schedule facts and whose next stage starts at
the right index, the facts up to `tIn (j + 1)` give `LemSH4UpTo` up to `tB (j + 1)`. -/
@[expose] def LemSGenExportH4 (R : LeafData → StageBoxLists) : Prop :=
  LemSGenExport R fun d ↦ LemmaS.LemSH4UpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for the part of the facts of Lemma S that bounds the core vorticity at the landings:
for a datum in generic standing whose stage has its conclusions, times and schedule facts and whose
next stage starts at the right index, the facts up to `tIn (j + 1)` give `LemSWUpTo` up to
`tB (j + 1)`. -/
@[expose] def LemSGenExportW (R : LeafData → StageBoxLists) : Prop :=
  LemSGenExport R fun d ↦ LemmaS.LemSWUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for the ramp-up bounds of the facts of Lemma S: for a datum in generic standing
whose stage has its conclusions, times and schedule facts and whose next stage starts at the right
index, the facts up to `tIn (j + 1)` give `LemSRampUpTo` up to `tB (j + 1)`. -/
@[expose] def LemSGenExportRamp (R : LeafData → StageBoxLists) : Prop :=
  LemSGenExport R fun d ↦ LemmaS.LemSRampUpTo d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for part (b) of the facts of Lemma S: for a datum in generic standing whose stage
has its conclusions, times and schedule facts and whose next stage starts at the right index, the
facts up to `tIn (j + 1)` give `LemSBUpTo` up to `tB (j + 1)`. -/
@[expose] def LemSGenExportB (R : LeafData → StageBoxLists) : Prop :=
  LemSGenExport R fun d ↦ LemmaS.LemSBUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for the no default part of the facts of Lemma S: for a datum in generic standing
whose stage has its conclusions, times and schedule facts and whose next stage starts at the right
index, the facts up to `tIn (j + 1)` give `LemSNodefaultUpTo` up to `tB (j + 1)`. -/
@[expose] def LemSGenExportNodefault (R : LeafData → StageBoxLists) : Prop :=
  LemSGenExport R fun d ↦ LemmaS.LemSNodefaultUpTo d.W d.P d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- Export leaf for the loop equations of the facts of Lemma S: for a datum in generic standing
whose stage has its conclusions, times and schedule facts and whose next stage starts at the right
index, the facts up to `tIn (j + 1)` give `LemSLoopUpTo` up to `tB (j + 1)`. -/
@[expose] def LemSGenExportLoop (R : LeafData → StageBoxLists) : Prop :=
  LemSGenExport R fun d ↦ LemmaS.LemSLoopUpTo d.P d.N1 d.k d.S (d.S.tB (d.j + 1))

/-- The thirteen export leaves of a box record. -/
structure ExportHeads (R : LeafData → StageBoxLists) : Prop where
  /-- The export leaf `LemSGenExportA`. -/
  a : LemSGenExportA R
  /-- The export leaf `LemSGenExportC`. -/
  c : LemSGenExportC R
  /-- The export leaf `LemSGenExportD`. -/
  d : LemSGenExportD R
  /-- The export leaf `LemSGenExportE`. -/
  e : LemSGenExportE R
  /-- The export leaf `LemSGenExportF`. -/
  f : LemSGenExportF R
  /-- The export leaf `LemSGenExportPlus`. -/
  plus : LemSGenExportPlus R
  /-- The export leaf `LemSGenExportJ`. -/
  J : LemSGenExportJ R
  /-- The export leaf `LemSGenExportH4`. -/
  H4 : LemSGenExportH4 R
  /-- The export leaf `LemSGenExportW`. -/
  W : LemSGenExportW R
  /-- The export leaf `LemSGenExportRamp`. -/
  ramp : LemSGenExportRamp R
  /-- The export leaf `LemSGenExportB`. -/
  b : LemSGenExportB R
  /-- The export leaf `LemSGenExportNodefault`. -/
  nodefault : LemSGenExportNodefault R
  /-- The export leaf `LemSGenExportLoop`. -/
  loop : LemSGenExportLoop R

/-- The export leaves give the facts of Lemma S up to the end `tB (j + 1)` of the next stage, from
those up to its start, for a datum in generic standing. -/
theorem upTo_of_exports (R : LeafData → StageBoxLists) (hE : ExportHeads R) (hS : CloseStatements)
    (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j))
    (hT : Skeleton.StageAux.CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1))
    (hSch : SchedFacts d.P d.N1 d.k d.S (d.j + 1))
    (hidxB : Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hF : LemmaS.LemmaSFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1))) :
    LemmaS.LemmaSFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tB (d.j + 1)) :=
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
