/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Steps
public import AffineCore.Skeleton.Leaves.R05

/-!
# The goals of Step G for a leaf datum

We name, for a leaf datum `d` at stage `j + 1`, each part of Step G of Lemma S as a goal over the
whole kick family: `GoalExact`, `GoalDrift`, `GoalCoeff`, `GoalRates`, `GoalTrack`, `GoalTop`,
`GoalReach`, `GoalHit`, `GoalBox` and `GoalHitBox`. Each says that the part holds for the family
readout `famR d λ` at every `λ ∈ lamDom d` (and every time `t'` where the part has one). `Concl d`
is the hypothesis they are proved from, the stage conclusions of the datum.
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Construction.StageAnalysis.GrowthGoals

open AffineCore AffineCore.StageAnalysis AffineCore.Leaves AffineCore.Skeleton

/-- The family readout of the datum's stage at kick strength `λ`. -/
@[expose] def famR (d : LeafData) (lam : ℝ) : SkeletonReadout :=
  Protocol.familyReadout d.W d.P d.N1 d.k (d.j + 1) lam

/-- The kick range `[0, λ_max]` of the datum's stage. -/
@[expose] def lamDom (d : LeafData) : Set ℝ :=
  Icc 0 ((Protocol.readout d.W d.P d.N1 d.k).lamMax d.P d.N1 d.k (d.j + 1))

/-- The conclusions of the stage schema for the datum's stage. -/
@[expose] def Concl (d : LeafData) : Prop :=
  Protocol.StageSetup.StageConclusions d.pd.pr d.pd.th (Protocol.Readout.stageSetup d.pd d.j)
    ((recordOf d).runData d.pd d.j)

/-- Goal: the exact part of Step G along the whole kick family. -/
@[expose] def GoalExact (d : LeafData) : Prop :=
  ∀ lam ∈ lamDom d, ∀ t' : ℝ,
    GrowthExact d.W d.L d.P d.eps d.epsS d.N1 d.k (famR d lam) (d.j + 1) t'

/-- Goal: the drift part of Step G along the whole kick family. -/
@[expose] def GoalDrift (d : LeafData) : Prop :=
  ∀ lam ∈ lamDom d, ∀ t' : ℝ,
    GrowthDrift d.W d.L d.P d.eps d.epsS d.N1 d.k (famR d lam) (d.j + 1) t'

/-- Goal: the coefficient part of Step G along the whole kick family. -/
@[expose] def GoalCoeff (d : LeafData) : Prop :=
  ∀ lam ∈ lamDom d, ∀ t' : ℝ,
    GrowthCoeffs d.W d.L d.P d.eps d.epsS d.N1 d.k (famR d lam) (d.j + 1) t'

/-- Goal: the rate part of Step G along the whole kick family. -/
@[expose] def GoalRates (d : LeafData) : Prop :=
  ∀ lam ∈ lamDom d, ∀ t' : ℝ,
    GrowthRates d.W d.L d.P d.eps d.epsS d.N1 d.k (famR d lam) (d.j + 1) t'

/-- Goal: the tracking part of Step G along the whole kick family. -/
@[expose] def GoalTrack (d : LeafData) : Prop :=
  ∀ lam ∈ lamDom d, ∀ t' : ℝ,
    GrowthTrack d.W d.L d.P d.eps d.epsS d.N1 d.k (famR d lam) (d.j + 1) t'

/-- Goal: the top-pair part of Step G along the whole kick family. -/
@[expose] def GoalTop (d : LeafData) : Prop :=
  ∀ lam ∈ lamDom d, ∀ t' : ℝ, GrowthTopPair d.W d.L d.P d.eps d.epsS d.N1 d.k
      (famR d lam) (d.j + 1) t'

/-- Goal: the reach of Step G along the whole kick family. -/
@[expose] def GoalReach (d : LeafData) : Prop :=
  ∀ lam ∈ lamDom d, GrowthReach d.W d.L d.P d.eps d.epsS d.N1 d.k (famR d lam) (d.j + 1)

/-- Goal: the hit of Step G along the whole kick family. -/
@[expose] def GoalHit (d : LeafData) : Prop :=
  ∀ lam ∈ lamDom d, GrowthHit d.W d.L d.P d.eps d.epsS d.N1 d.k (famR d lam) (d.j + 1)

/-- Goal: Step G in box form along the whole kick family. -/
@[expose] def GoalBox (d : LeafData) : Prop :=
  ∀ lam ∈ lamDom d, ∀ t' : ℝ, GrowthBox d.W d.L d.P d.eps d.epsS d.N1 d.k (famR d lam) (d.j + 1) t'

/-- Goal: the hit of Step G in box form along the whole kick family. -/
@[expose] def GoalHitBox (d : LeafData) : Prop :=
  ∀ lam ∈ lamDom d, GrowthHitBox d.W d.L d.P d.eps d.epsS d.N1 d.k (famR d lam) (d.j + 1)

end AffineCore.Construction.StageAnalysis.GrowthGoals
