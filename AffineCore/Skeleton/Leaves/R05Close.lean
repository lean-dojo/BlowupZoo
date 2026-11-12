/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.Step

/-!
# The close leaves of Lemma S

A close leaf passes from a generic stage `j`, with its conclusions and the facts of Lemma S up to
the start of stage `j + 1`, to the standing facts of the next stage: the order of the planting times
(`LemSGenCloseTinLe`, `LemSGenCloseNextLen`), the time and clock facts, the schedule facts of
stage `j + 1`, the landing facts, the carried bounds and the extra hypothesis `HypHExtra` at stage
`j + 2`. `CloseHeads` collects them, and `closeFactsA_of_heads` and `closeFactsB_of_heads` package
them for the induction step of `Skeleton.Step`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves

open Protocol Protocol.StageSetup

/-- Close leaf: for a datum in generic standing, under the closed statements, with the facts of
Lemma S up to `tIn (j + 1)` and the conclusions of stage `j`, the planting time of the protocol
datum is at most `tIn (j + 1)`. -/
@[expose] def LemSGenCloseTinLe (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → CloseStatements →
    LemmaS.LemmaSFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)) →
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) →
    d.pd.H0.tin ≤ Readout.tIn d.pd (d.j + 1)

/-- Close leaf: for a datum in generic standing, under the closed statements, with the facts of
Lemma S up to `tIn (j + 1)` and the conclusions of stage `j`, the time facts `TimesFacts` of stage
`j + 1`. -/
@[expose] def LemSGenCloseTimes (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → CloseStatements →
    LemmaS.LemmaSFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)) →
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) →
    Skeleton.StageAux.CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1)

/-- Close leaf: for a datum in generic standing, under the closed statements, with the facts of
Lemma S up to `tIn (j + 1)` and the conclusions of stage `j`, the clock of the step is positive
(`ClockPos`). -/
@[expose] def LemSGenCloseClockPos (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → CloseStatements →
    LemmaS.LemmaSFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)) →
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) →
    Skeleton.Step.ClockPos d

/-- Close leaf: for a datum in generic standing, under the closed statements, with the facts of
Lemma S up to `tIn (j + 1)` and the conclusions of stage `j`, given the positive clock, the schedule
facts of stage `j + 1`. -/
@[expose] def LemSGenCloseSchedNext (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → CloseStatements →
    LemmaS.LemmaSFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)) →
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) →
    Skeleton.Step.ClockPos d →
    SchedFacts d.P d.N1 d.k d.S (d.j + 1)

/-- Close leaf: for a datum in generic standing, under the closed statements, with the facts of
Lemma S up to `tIn (j + 1)` and the conclusions of stage `j`, given those schedule facts,
`tIn (j + 1) < tIn (j + 2)`. -/
@[expose] def LemSGenCloseNextLen (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → CloseStatements →
    LemmaS.LemmaSFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)) →
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) →
    SchedFacts d.P d.N1 d.k d.S (d.j + 1) →
    Readout.tIn d.pd (d.j + 1) < Readout.tIn d.pd (d.j + 1 + 1)

/-- Close leaf: for a datum in generic standing, under the closed statements, with the facts of
Lemma S up to `tIn (j + 1)` and the conclusions of stage `j`, given the time and schedule facts and
the stage index, the landing facts of the stage trajectory at `tb`. -/
@[expose] def LemSGenCloseLanding (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → CloseStatements →
    LemmaS.LemmaSFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)) →
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) →
    Skeleton.StageAux.CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1) →
    SchedFacts d.P d.N1 d.k d.S (d.j + 1) →
    Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1 →
    Skeleton.StageAux.CloseLanding.LandingFacts d.C d.P d.N1 d.k d.S (Readout.stageSetup d.pd d.j).P
      ((Readout.stageSetup d.pd d.j).traj d.pd.pr d.pd.th
        ((Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th))

/-- Close leaf: for a datum in generic standing, under the closed statements, with the facts of
Lemma S up to `tIn (j + 1)` and the conclusions of stage `j`, given the time and schedule facts and
the stage index, the carried facts `CarryFacts` of stage `j + 1`. -/
@[expose] def LemSGenCloseCarry (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → CloseStatements →
    LemmaS.LemmaSFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)) →
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) →
    Skeleton.StageAux.CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1) →
    SchedFacts d.P d.N1 d.k d.S (d.j + 1) →
    Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1 →
    Skeleton.StageAux.CloseStep.CarryFacts d.C d.P d.N1 d.k d.S (d.j + 1)

/-- Close leaf: for a datum in generic standing, under the closed statements, with the facts of
Lemma S up to `tIn (j + 1)` and the conclusions of stage `j`, given the time and schedule facts and
the stage index, the extra hypothesis `HypHExtra` at stage `j + 2`. -/
@[expose] def LemSGenCloseExtra (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → CloseStatements →
    LemmaS.LemmaSFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)) →
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) →
    Skeleton.StageAux.CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1) →
    SchedFacts d.P d.N1 d.k d.S (d.j + 1) →
    Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1 →
    LemmaS.HypHExtra d.L d.P d.eps d.N1 d.k d.S (d.j + 1 + 1)

/-- The eight close leaves of a box record. -/
structure CloseHeads (R : LeafData → StageBoxLists) : Prop where
  /-- The close leaf `LemSGenCloseTinLe`. -/
  tin_le : LemSGenCloseTinLe R
  /-- The close leaf `LemSGenCloseTimes`. -/
  times : LemSGenCloseTimes R
  /-- The close leaf `LemSGenCloseClockPos`. -/
  clockPos : LemSGenCloseClockPos R
  /-- The close leaf `LemSGenCloseSchedNext`. -/
  schedNext : LemSGenCloseSchedNext R
  /-- The close leaf `LemSGenCloseNextLen`. -/
  nextLen : LemSGenCloseNextLen R
  /-- The close leaf `LemSGenCloseLanding`. -/
  landing : LemSGenCloseLanding R
  /-- The close leaf `LemSGenCloseCarry`. -/
  carry : LemSGenCloseCarry R
  /-- The close leaf `LemSGenCloseExtra`. -/
  extra : LemSGenCloseExtra R

/-- The close leaves give the first group of close facts `CloseFactsA` of the step at a datum in
generic standing. -/
theorem closeFactsA_of_heads (R : LeafData → StageBoxLists) (h : CloseHeads R)
    (hS : CloseStatements)
    (d : LeafData) (hst : GenStanding d)
    (hF : LemmaS.LemmaSFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)))
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j)) :
    Skeleton.Step.CloseFactsA R d :=
  have hcp := h.clockPos d hst hS hF hC
  have hSch := h.schedNext d hst hS hF hC hcp
  { tin_le := h.tin_le d hst hS hF hC
    times := h.times d hst hS hF hC
    clockPos := hcp
    schedNext := hSch
    nextLen := h.nextLen d hst hS hF hC hSch }

/-- The close leaves give the second group of close facts `CloseFactsB`, once the time and schedule
facts and the stage index are known. -/
theorem closeFactsB_of_heads (R : LeafData → StageBoxLists) (h : CloseHeads R)
    (hS : CloseStatements)
    (d : LeafData) (hst : GenStanding d)
    (hF : LemmaS.LemmaSFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1)))
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j))
    (hT : Skeleton.StageAux.CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1))
    (hSch : SchedFacts d.P d.N1 d.k d.S (d.j + 1))
    (hidxB : Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1) :
    Skeleton.Step.CloseFactsB R d :=
  { landing := h.landing d hst hS hF hC hT hSch hidxB
    carry := h.carry d hst hS hF hC hT hSch hidxB
    extra := h.extra d hst hS hF hC hT hSch hidxB }

end Leaves
end AffineCore
