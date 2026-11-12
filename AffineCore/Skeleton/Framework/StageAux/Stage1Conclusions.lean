/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.StageAux.Stage1LeavesHeads
import AffineCore.Skeleton.Framework.StageAux.Stage1Standing
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init

/-!
# The stage schema applied to the first stage

`OneHeads` collects the leaf families of the first stage, the analogue of `GenHeads` for stage `0`.
They give the leaves `StageLeaves` of the first stage at a datum in `OneStanding`
(`stageLeaves_of_oneHeads`), the record `recordOf` has all of them (`oneHeads_recordOf`), and the
stage schema then gives the conclusions of the first stage (`stageConclusions_one`).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Conclusions

open Protocol Protocol.StageSetup Leaves

/-- The leaf families of the first stage about a box record: regular inputs, phase lengths, fit, and
for each phase the well-formedness, initial state and recoveries, the hit and the signs. -/
structure OneHeads (R : LeafData → StageBoxLists) : Prop where
  /-- The first-stage inputs have the regularity required by the evolution. -/
  regularInputs : LemSOneRegularInputs
  /-- The first-stage growth, blend and steering lengths are admissible. -/
  lengths : LemSOneLengths
  /-- The first-stage boxes fit the prescribed stage lists. -/
  fit : LemSOneFit R
  /-- The first growth boxes satisfy their well-formedness conditions. -/
  wfG : LemSOneWfG R
  /-- The first blend boxes satisfy their well-formedness conditions. -/
  wfB : LemSOneWfB R
  /-- The first steering boxes satisfy their well-formedness conditions. -/
  wfS : LemSOneWfS R
  /-- The first planted state lies in the growth boxes. -/
  initG : LemSOneInitG R
  /-- Each lower growth-box boundary satisfies the recovery estimate. -/
  recoverG_lower : ∀ n, LemSOneRecoverGLower R n
  /-- Each upper growth-box boundary satisfies the recovery estimate. -/
  recoverG_upper : ∀ n, LemSOneRecoverGUpper R n
  /-- The growth trajectory satisfies the compact-set recovery estimates. -/
  recoverG_compact : LemSOneRecoverGCompact R
  /-- The first growth trajectory reaches its target. -/
  hits : LemSOneHits R
  /-- The first growth endpoint lies in the blend boxes. -/
  initB : LemSOneInitB R
  /-- Each lower blend-box boundary satisfies the recovery estimate. -/
  recoverB_lower : ∀ n, LemSOneRecoverBLower R n
  /-- Each upper blend-box boundary satisfies the recovery estimate. -/
  recoverB_upper : ∀ n, LemSOneRecoverBUpper R n
  /-- The blend trajectory satisfies the compact-set recovery estimates. -/
  recoverB_compact : LemSOneRecoverBCompact R
  /-- The first blend endpoint lies in the steering boxes. -/
  initS : LemSOneInitS R
  /-- Each lower steering-box boundary satisfies the recovery estimate. -/
  recoverS_lower : ∀ n, LemSOneRecoverSLower R n
  /-- Each upper steering-box boundary satisfies the recovery estimate. -/
  recoverS_upper : ∀ n, LemSOneRecoverSUpper R n
  /-- The steering trajectory satisfies the compact-set recovery estimates. -/
  recoverS_compact : LemSOneRecoverSCompact R
  /-- The first-stage zero endpoint has the prescribed shooting sign. -/
  signs_zero : LemSOneSignsZero R
  /-- The first-stage maximal endpoint has the prescribed shooting sign. -/
  signs_max : LemSOneSignsMax R

/-- The heads of stage one give the leaves at stage `0` of every datum in standing. -/
private theorem OneHeads.atStage {R : LeafData → StageBoxLists} (hR : OneHeads R) {d : LeafData}
    (hst : OneStanding d) : StageHeads R d 0 :=
  ⟨hR.regularInputs d hst, hR.lengths d hst, hR.fit d hst, hR.wfG d hst, hR.wfB d hst,
    hR.wfS d hst, hR.initG d hst, fun n ↦ hR.recoverG_lower n d hst,
    fun n ↦ hR.recoverG_upper n d hst, hR.recoverG_compact d hst, hR.hits d hst, hR.initB d hst,
    fun n ↦ hR.recoverB_lower n d hst, fun n ↦ hR.recoverB_upper n d hst,
    hR.recoverB_compact d hst, hR.initS d hst, fun n ↦ hR.recoverS_lower n d hst,
    fun n ↦ hR.recoverS_upper n d hst, hR.recoverS_compact d hst, hR.signs_zero d hst,
    hR.signs_max d hst⟩

/-- A box record with all first-stage heads gives the leaves of the first stage at every datum in
`OneStanding`. -/
private theorem stageLeaves_of_oneHeads (R : LeafData → StageBoxLists) (hR : OneHeads R)
    (d : LeafData) (hst : OneStanding d) :
    StageLeaves d.pd.pr d.pd.th (Readout.stageSetup d.pd 0) ((R d).runData d.pd 0) :=
  (hR.atStage hst).stageLeaves

/-- The record `recordOf` has all first-stage heads. -/
private theorem oneHeads_recordOf : OneHeads recordOf where
  regularInputs := fun _ h ↦ Stage1LeavesHeads.firstStage_regularInputs h
  lengths := fun _ h ↦ Stage1LeavesHeads.firstStage_lengths h
  fit := fun _ h ↦ Stage1LeavesHeads.firstStage_fit h rfl
  wfG := fun _ h ↦ Stage1LeavesHeads.firstStage_growthWellFormed h rfl rfl
  wfB := fun _ h ↦ Stage1LeavesHeads.firstStage_blendWellFormed h rfl rfl
  wfS := Stage1Standing.firstStage_steerWellFormed recordOf Stage1Standing.isFirstStage_recordOf
    (fun _ h ↦ h.hk1)
  initG := fun _ h ↦ Stage1LeavesHeads.firstStage_initGrowth h rfl rfl
  recoverG_lower := fun n _ _ ↦ Stage1LeavesHeads.firstStage_recoverGrowthLower n rfl
  recoverG_upper := fun n _ _ ↦ Stage1LeavesHeads.firstStage_recoverGrowthUpper n rfl
  recoverG_compact := fun _ h ↦ Stage1LeavesHeads.firstStage_recoverGrowthCompact h rfl
  hits := fun _ h ↦ Stage1LeavesHeads.firstStage_hits h rfl
  initB := fun _ h ↦ Stage1LeavesHeads.firstStage_initBlend h rfl rfl rfl
  recoverB_lower := fun n _ _ ↦ Stage1LeavesHeads.firstStage_recoverBlendLower n rfl
  recoverB_upper := fun n _ _ ↦ Stage1LeavesHeads.firstStage_recoverBlendUpper n rfl
  recoverB_compact := fun _ h ↦ Stage1LeavesHeads.firstStage_recoverBlendCompact h rfl rfl
  initS := Stage1Standing.firstStage_initSteer recordOf Stage1Standing.isFirstStage_recordOf
    (fun _ h ↦ h.hk1)
  recoverS_lower := Stage1Standing.firstStage_recoverSteerLower recordOf
    Stage1Standing.isFirstStage_recordOf (fun _ h ↦ h.hk1)
  recoverS_upper := Stage1Standing.firstStage_recoverSteerUpper recordOf
    Stage1Standing.isFirstStage_recordOf (fun _ h ↦ h.hk1)
  recoverS_compact := Stage1Standing.firstStage_recoverSteerCompact recordOf
    Stage1Standing.isFirstStage_recordOf (fun _ h ↦ h.hk1)
  signs_zero := Stage1Standing.firstStage_signsZero recordOf Stage1Standing.isFirstStage_recordOf
    (fun _ h ↦ h.hk1)
  signs_max := Stage1Standing.firstStage_signsMax recordOf Stage1Standing.isFirstStage_recordOf
    (fun _ h ↦ h.hk1)

/-- At a datum in `OneStanding`, the first stage of `recordOf` has its leaves. -/
private theorem stageLeaves_one (d : LeafData) (hst : OneStanding d) :
    StageLeaves d.pd.pr d.pd.th (Readout.stageSetup d.pd 0) ((recordOf d).runData d.pd 0) :=
  stageLeaves_of_oneHeads recordOf oneHeads_recordOf d hst

/-- At a datum in `OneStanding`, the first stage has its stage conclusions. -/
theorem stageConclusions_one (d : LeafData) (hst : OneStanding d) :
    StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd 0) ((recordOf d).runData d.pd 0) :=
  (stageLeaves_one d hst).conclusions

end Stage1Conclusions
end StageAux
end Skeleton
end AffineCore
