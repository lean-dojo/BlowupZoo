/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.RunBoxes
import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Design.Statement.Protocol.Instance
import AffineCore.Skeleton.Statement.LemmaS.HypShape
public import AffineCore.Skeleton.Statement.LemmaS.Hypothesis
public import AffineCore.Skeleton.Statement.LemmaS.ModelLinks
public import AffineCore.Skeleton.Framework.StageAux.GrowthAdequate
public import AffineCore.Skeleton.Leaves.ConstsOfLetters
public import AffineCore.Skeleton.Framework.IndexFacts
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
public import AffineCore.Skeleton.Framework.StageAux.BoxesStage1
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
# The leaf statements of Lemma S

Lemma S, the analysis of one stage, is cut into leaves: propositions about a box record
`StageBoxLists` (the growth, blend and steer box lists of every stage, with their compact sets and
growth times) at a stage. `AtStage.X R d j` states leaf `X` for the record `R d` at stage `j`. The
generic leaf `LemSGenX` takes `j = d.j` under the standing assumptions `GenStanding d`, and the
stage one leaf `LemSOneX` takes `j = 0` under `OneStanding d`. `LeafData` bundles the letters, the
error sizes, `N1`, `k`, the box constants and the stage index, and `recordOf` is the box record of
the construction.

`StageHeads` and `GenHeads` collect the twenty-one leaf families, and `stageLeaves_of_genHeads`
turns them into the `StageLeaves` of the stage schema, from which every stage gets its conclusions.
The generic leaves for the record `recordOf` (`AffineCore.Skeleton.Leaves.R05Rec`) are proved in
`AffineCore/Proofs/Leaves`, each leaf `X` as `X.proof`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves

open Protocol Protocol.StageSetup

/-- A box record: for every protocol datum and stage, the growth, blend and steer box lists, their
compact sets and the largest growth time. -/
structure StageBoxLists where
  /-- The growth box list of stage `j`. -/
  growth : (pd : ProtocolData) → (j : ℕ) → List (Boxes.BoxSpec j)
  /-- The compact set of the growth boxes. -/
  growthC : (pd : ProtocolData) → (j : ℕ) → Set (StageState (j + 1))
  /-- The blend box list of stage `j`. -/
  blend : (pd : ProtocolData) → (j : ℕ) → List (Boxes.BoxSpec j)
  /-- The compact set of the blend boxes. -/
  blendC : (pd : ProtocolData) → (j : ℕ) → Set (StageState (j + 1))
  /-- The steer box list of stage `j`. -/
  steer : (pd : ProtocolData) → (j : ℕ) → List (Boxes.BoxSpec j)
  /-- The compact set of the steer boxes. -/
  steerC : (pd : ProtocolData) → (j : ℕ) → Set (StageState (j + 1))
  /-- The largest growth time `taMax` of stage `j`. -/
  taMax : (pd : ProtocolData) → (j : ℕ) → ℝ

namespace StageBoxLists

/-- The growth boxes of stage `j` of a record. -/
@[expose] def gBoxes (R : StageBoxLists) (pd : ProtocolData) (j : ℕ) : Boxes j :=
  Boxes.ofList (R.growth pd j) (R.growthC pd j)

/-- The blend boxes of stage `j` of a record. -/
@[expose] def bBoxes (R : StageBoxLists) (pd : ProtocolData) (j : ℕ) : Boxes j :=
  Boxes.ofList (R.blend pd j) (R.blendC pd j)

/-- The steer boxes of stage `j` of a record. -/
@[expose] def sBoxes (R : StageBoxLists) (pd : ProtocolData) (j : ℕ) : Boxes j :=
  Boxes.ofList (R.steer pd j) (R.steerC pd j)

/-- The run data of stage `j`, the three box families as one-sided constraints with the growth time.
-/
@[expose] def runData (R : StageBoxLists) (pd : ProtocolData) (j : ℕ) : StageRunData j :=
  ⟨(R.gBoxes pd j).toRunData, (R.bBoxes pd j).toRunData, (R.sBoxes pd j).toRunData, R.taMax pd j⟩

end StageBoxLists

/-- Positivity facts of the schedule at stage `j + 1`: log gain, tilt below `π / 2`, rates and
largest kick. -/
structure SchedFacts (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (j : ℕ) : Prop where
  /-- The log gain of stage `j + 1` is positive. -/
  logGain_pos : 0 < logGain P N1 k (j + 1)
  /-- The tilt of stage `j + 1` is positive. -/
  sTilt_pos : 0 < S.sTilt P N1 k (j + 1)
  /-- The tilt of stage `j + 1` is below `π / 2`. -/
  sTilt_lt : S.sTilt P N1 k (j + 1) < Real.pi / 2
  /-- The rate `Γ` of stage `j + 1` is positive. -/
  Gam_pos : 0 < S.Gam P N1 k (j + 1)
  /-- The steering rate `Λ` of stage `j + 1` is positive. -/
  Lam_pos : 0 < SkeletonReadout.Lam P N1 k (j + 1)
  /-- The largest kick of stage `j + 1` is positive. -/
  lamMax_pos : 0 < S.lamMax P N1 k (j + 1)

/-- Positivity and order facts of the hypothesis constants. -/
structure ConstsFacts (C : LemmaS.HypConsts) (W : LemmaSWindows) (P : DesignParams) : Prop where
  /-- The lower clock constant is positive. -/
  clockLo_pos : 0 < C.clockLo
  /-- The clock constants are ordered. -/
  clockLo_le : C.clockLo ≤ C.clockHi
  /-- The lower length constant is positive. -/
  lenLo_pos : 0 < C.lenLo
  /-- The length constants are ordered. -/
  lenLo_le : C.lenLo ≤ C.lenHi
  /-- The floor for `|ζ|²` is positive. -/
  zeta2Floor_pos : 0 < C.zeta2Floor
  /-- The constant `CK` is positive. -/
  CK_pos : 0 < C.CK

/-- The data of a leaf: windows, stage letters, design, error sizes, deviation, `N1`, orders,
hypothesis constants, box constants, stage one letters and the stage index `j`. -/
structure LeafData where
  /-- The Lemma S windows. -/
  W : LemmaSWindows
  /-- The stage letters. -/
  L : LemmaS.StageLetters
  /-- The design. -/
  P : DesignParams
  /-- The error size `ε` of Lemma S. -/
  eps : ℝ
  /-- The smaller error size `εs` of the box bands. -/
  epsS : ℝ
  /-- The deviation allowed for the steering model. -/
  dev : ℝ
  /-- The first frequency. -/
  N1 : ℝ
  /-- The orders `k_m` of the stages. -/
  k : ℕ → ℕ
  /-- The hypothesis constants built from the letters. -/
  C : LemmaS.HypConsts

  /-- The growth box constants. -/
  cG : Skeleton.StageAux.BoxesGrowth.GrowthBoxConsts

  /-- The blend box constants. -/
  cB : Skeleton.StageAux.BoxesGeneric.BlendBoxConsts

  /-- The steer box constants. -/
  cS : Skeleton.StageAux.BoxesGeneric.SteerBoxConsts

  /-- The core constants of the boxes. -/
  K : Skeleton.StageAux.BoxesGeneric.CoreConsts

  /-- The letters of stage one. -/
  k1 : Skeleton.StageAux.BoxesStage1.FirstStageLetters
  /-- The stage index. -/
  j : ℕ

namespace LeafData

/-- The protocol data of a leaf datum. -/
@[expose] def pd (d : LeafData) : ProtocolData := Protocol.protocolData d.W.CS d.P d.N1 d.k

/-- The skeleton readout of a leaf datum. -/
@[expose] def S (d : LeafData) : SkeletonReadout := Protocol.readout d.W d.P d.N1 d.k

end LeafData

/-- The landing signs of every steering model with deviation `δ`: at kick 0 the final vorticity is
positive and at kick `cLam` negative. -/
@[expose] def EndSignAt (P : DesignParams) (δ : ℝ) : Prop :=
  ∀ M : LemmaS.SteerSystem, M.ModelHyp ⟨P.eta, P.eta2⟩ P.cLam δ → M.tauEnd = M.steerEnd →
    (M.mu = 0 → 0 < M.v M.steerEnd) ∧ (M.mu = P.cLam → M.v M.steerEnd < 0)

/-- Facts needed once for all stages: the landing signs of the steering model. -/
structure OnceFacts (d : LeafData) : Prop where
  /-- The landing sign facts of the steering model at the end of the steer. -/
  endSign : EndSignAt d.P d.dev

/-- The box record of the construction: the stage one lists of `BoxesStage1` at stage 0 and the
generic lists of `BoxesGrowth` and `BoxesGeneric` at later stages. -/
@[expose] def recordOf (d : LeafData) : StageBoxLists where
  growth := fun pd j ↦ match j with
    | 0 => Skeleton.StageAux.BoxesStage1.growthList1 d.k1 pd
    | j + 1 => Skeleton.StageAux.BoxesGrowth.growthList d.cG pd (j + 1)
  growthC := fun pd j ↦ match j with
    | 0 => Skeleton.StageAux.BoxesStage1.CG1 d.k1 pd
    | j + 1 => Skeleton.StageAux.BoxesGrowth.growthC d.cG pd (j + 1)
  blend := fun pd j ↦ match j with
    | 0 => Skeleton.StageAux.BoxesStage1.blendList1 d.k1 pd
    | j + 1 => Skeleton.StageAux.BoxesGeneric.blendList d.cB pd (j + 1)
  blendC := fun pd j ↦ match j with
    | 0 => Skeleton.StageAux.BoxesStage1.CB1 d.k1 pd
    | j + 1 => Skeleton.StageAux.BoxesGeneric.blendC d.cB pd (j + 1)
  steer := fun pd j ↦ match j with
    | 0 => Skeleton.StageAux.BoxesStage1.steerList1 d.k1 pd
    | j + 1 => Skeleton.StageAux.BoxesGeneric.steerList d.cS pd (j + 1)
  steerC := fun pd j ↦ match j with
    | 0 => Skeleton.StageAux.BoxesStage1.CS1 d.k1 pd
    | j + 1 => Skeleton.StageAux.BoxesGeneric.steerC d.cS pd (j + 1)
  taMax := fun pd j ↦ match j with
    | 0 => Skeleton.StageAux.BoxesStage1.taMax1 pd
    | j + 1 => Skeleton.StageAux.BoxesGrowth.taMaxG d.cG pd (j + 1)

/-- The growth boxes of `recordOf` at a stage `j + 1` are the generic growth list. -/
theorem recordOf_gBoxes_succ (d : LeafData) (pd : ProtocolData) (j : ℕ) :
    (recordOf d).gBoxes pd (j + 1) =
      Boxes.ofList (Skeleton.StageAux.BoxesGrowth.growthList d.cG pd (j + 1))
      (Skeleton.StageAux.BoxesGrowth.growthC d.cG pd (j + 1)) := by rfl

/-- The blend boxes of `recordOf` at a stage `j + 1` are the generic blend list. -/
theorem recordOf_bBoxes_succ (d : LeafData) (pd : ProtocolData) (j : ℕ) :
    (recordOf d).bBoxes pd (j + 1) =
      Boxes.ofList (Skeleton.StageAux.BoxesGeneric.blendList d.cB pd (j + 1))
      (Skeleton.StageAux.BoxesGeneric.blendC d.cB pd (j + 1)) := by rfl

/-- The steer boxes of `recordOf` at a stage `j + 1` are the generic steer list. -/
theorem recordOf_sBoxes_succ (d : LeafData) (pd : ProtocolData) (j : ℕ) :
    (recordOf d).sBoxes pd (j + 1) =
      Boxes.ofList (Skeleton.StageAux.BoxesGeneric.steerList d.cS pd (j + 1))
      (Skeleton.StageAux.BoxesGeneric.steerC d.cS pd (j + 1)) := by rfl

end Leaves

namespace Skeleton.StageAux.GrowthPlanting

open Protocol Leaves

/-- The standing hypotheses of a generic stage before its growth and steering facts are known. -/
structure SubStanding (d : LeafData) : Prop where
  /-- The stage index is at least 1. -/
  one_le : 1 ≤ d.j
  /-- The windows are valid. -/
  hW : d.W.Valid
  /-- The stage letters are valid. -/
  hL : d.L.Valid
  /-- The stage letters dominate the windows and the design. -/
  hDom : d.L.Dominates d.W d.P
  /-- The design is admissible. -/
  hP : d.P.Admissible
  /-- The design and windows are compatible. -/
  hPW : d.P.Compatible d.W
  /-- `ε` is positive. -/
  hε : 0 < d.eps
  /-- `ε ≤ min(1/4, s*, Ctl)`. -/
  hεle : d.eps ≤ min (min (1 / 4) d.P.sStar) d.W.Ctl
  /-- `εs` is positive. -/
  hεs : 0 < d.epsS
  /-- `εs` is small enough for all conditions of `SmallEnough`. -/
  hsmall : LemmaS.SmallEnough d.W d.L d.P d.eps d.epsS
  /-- The model links of Lemma 4.15 hold. -/
  hML : LemmaS.ModelLinks d.W d.L d.P d.epsS
  /-- The deviation is positive. -/
  hdev : 0 < d.dev
  /-- The deviation is below 1. -/
  hdev_lt : d.dev < 1
  /-- `N1 > 1`. -/
  hN1 : 1 < d.N1
  /-- The log gain of stage one is at least 1. -/
  hL1 : 1 ≤ logGain d.P d.N1 d.k 1
  /-- The orders are admissible. -/
  hk : KAdmissible d.P d.k
  /-- The schedule facts hold. -/
  hschedF : ScheduleFacts d.W d.P d.epsS d.N1 d.k d.S.sigma
  /-- The hypothesis constants are those of the letters. -/
  hCdef : d.C = LemmaS.HypConsts.ofLetters d.W d.L d.P d.epsS
  /-- The hypothesis `HypH` holds at stage `j + 1`. -/
  hH : LemmaS.HypH d.C d.P d.N1 d.k d.S (d.j + 1)
  /-- The extra hypothesis `HypHExtra` holds at stage `j + 1`. -/
  hExtra : LemmaS.HypHExtra d.L d.P d.eps d.N1 d.k d.S (d.j + 1)
  /-- The hypothesis `hypH` holds at the stages from 2 to `j`. -/
  hHbelow : ∀ n : ℕ, 2 ≤ n → n ≤ d.j → LemmaS.hypH d.W d.L d.P d.eps d.epsS d.N1 d.k d.S n
  /-- The schedule facts of stage `j + 1`. -/
  sched : SchedFacts d.P d.N1 d.k d.S d.j
  /-- The schedule facts of the earlier stages. -/
  schedBelow : ∀ n : ℕ, n < d.j → SchedFacts d.P d.N1 d.k d.S n
  /-- The positivity facts of the hypothesis constants. -/
  cpos : ConstsFacts d.C d.W d.P
  /-- The landing sign facts. -/
  once : OnceFacts d
  /-- The index facts of the protocol below stage `j + 1`. -/
  idx : Protocol.IndexFactsBelow d.pd (d.j + 1)
  /-- No step of the earlier stages falls back to a default. -/
  noDefaultBelow : ∀ n : ℕ, n < d.j →
    Protocol.StageSetup.NoDefault d.pd.pr d.pd.th (Readout.stageSetup d.pd n)
  /-- The protocol thresholds are nonnegative. -/
  thNonneg : d.pd.th.Nonneg
  /-- The facts about the generic boxes at stage `j`. -/
  boxFacts : Skeleton.StageAux.BoxesGeneric.LeafFacts d.W d.P d.N1 d.k d.C d.cB d.cS d.K d.epsS d.j
  /-- The growth box constants are adequate. -/
  hcG : Skeleton.StageAux.GrowthAdequate.Adequate d.cG d.W d.C
  /-- The blend box constants are those of the letters. -/
  hcBeq : d.cB = Skeleton.StageAux.BoxesGeneric.BlendBoxConsts.ofLetters d.W d.L d.eps d.epsS
  /-- The steer box constants are those of the letters. -/
  hcSeq : d.cS = Skeleton.StageAux.BoxesGeneric.SteerBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS
  /-- The core constants are those of the letters. -/
  hKeq : d.K = Skeleton.StageAux.BoxesGeneric.CoreConsts.ofLetters d.W d.L
  /-- The growth box constants are those of the letters. -/
  hcGeq : d.cG = Skeleton.StageAux.BoxesGrowth.GrowthBoxConsts.ofLetters d.W d.L d.P d.eps d.epsS
  /-- The deviation is the combination of letters times `εs`. -/
  hdevEq : d.dev = (1 + d.L.kRed + d.L.kChi1 + d.L.kW0 + d.L.kV0) * d.epsS

end Skeleton.StageAux.GrowthPlanting

namespace Leaves

open Protocol Protocol.StageSetup

/-- The standing assumptions of a generic stage: `SubStanding` together with the growth, blending,
steering and control facts of the stage. -/
structure GenStanding (d : LeafData) :
    Prop extends Skeleton.StageAux.GrowthPlanting.SubStanding d where
  /-- The growth facts of the stage. -/
  growthFacts : Skeleton.StageAux.GrowthAdequate.GrowthFacts d.W d.P d.N1 d.k d.C d.cG d.j
  /-- The facts for the initial blend and steer bands. -/
  initBS : Skeleton.StageAux.GrowthAdequate.InitBSFacts d.W d.P d.N1 d.k d.cG d.cB d.cS d.j
  /-- The facts for the steering amplitudes. -/
  steerPamp : Skeleton.StageAux.GrowthAdequate.SteerPampFacts d.W d.P d.N1 d.k d.cB d.cS d.j d.dev
  /-- The gap facts for the growth hit. -/
  hitsGap : Skeleton.StageAux.GrowthAdequate.HitsGap d.L d.epsS d.W d.P d.N1 d.k d.cG d.j
  /-- The facts for the steering data. -/
  steerData : Skeleton.StageAux.GrowthAdequate.SteerDataFacts d.W d.P d.N1 d.k d.C d.cG d.cB d.cS
    d.j d.epsS d.dev
  /-- The facts for the control at the start of the steer. -/
  us0 : Skeleton.StageAux.GrowthAdequate.Us0Facts d.W d.P d.N1 d.k d.j (4 * d.L.kGyr * d.epsS)

namespace GenStanding

variable {d : LeafData}

/-- In standing, the gradient scales `σ_i` with `i ≤ j` are positive. -/
theorem sigma_pos (hst : GenStanding d) {i : ℕ} (hi : i ≤ d.j) : 0 < d.S.sigma i :=
  hst.hH.sigma_pos i (by omega)

/-- In standing, the gradient scales satisfy the clock law up to stage `j`: `σ₀ = √A₀`, and
`σ_i > 0` with `c_Σ N_i ^ β ≤ σ_i² ≤ C_Σ N_i ^ β` for `1 ≤ i ≤ j`. -/
theorem clockLaw (hst : GenStanding d) :
    SchedClockLaw d.W d.P d.N1 d.S.sigma (d.j + 1 - 1) := by
  have H := hst.hH
  rw [hst.hCdef] at H
  refine ⟨H.sigma_zero, fun i hi1 hi ↦ ⟨H.sigma_pos i (by omega), ?_, ?_⟩⟩
  · exact (H.clock_all i hi1 (by omega)).1
  · exact (H.clock_all i hi1 (by omega)).2

/-- In standing, the schedule fact `sched_S15` on the frequencies holds at stage `j + 1`. -/
theorem sched_S15_succ (hst : GenStanding d) : sched_S15 d.P d.epsS d.N1 (d.j + 1) :=
  (hst.hschedF (d.j + 1) hst.clockLaw).2.2.2.2.2.2.2.2.2.2.2.2.2.2

end GenStanding

/-- The standing assumptions of stage one: valid windows, admissible and compatible design,
`N1 > 1`, log gain at least 1, admissible orders and the stage one letters of the design. -/
structure OneStanding (d : LeafData) : Prop where
  /-- The windows are valid. -/
  hW : d.W.Valid
  /-- The design is admissible. -/
  hP : d.P.Admissible
  /-- The design and windows are compatible. -/
  hPW : d.P.Compatible d.W
  /-- `N1 > 1`. -/
  hN1 : 1 < d.N1
  /-- The log gain of stage one is at least 1. -/
  hL1 : 1 ≤ logGain d.P d.N1 d.k 1
  /-- The orders are admissible. -/
  hk : KAdmissible d.P d.k
  /-- The stage one letters are valid. -/
  hk1 : Skeleton.StageAux.BoxesStage1.FirstStageLetters.Valid d.k1 d.P
  /-- The stage one letters are those of the design. -/
  hk1eq : d.k1 = Skeleton.StageAux.BoxesStage1.FirstStageLetters.ofLetters d.P

/-- A path that solves the growth field of a generic stage from the stage start up to `c`, starts at
the initial state of the stage and stays in the assumed growth boxes. -/
structure GenGrowthRun (d : LeafData) (c : ℝ) (x : ℝ → StageState (d.j + 1)) : Prop where
  /-- The path solves the growth field up to `c`. -/
  sol : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
    ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin c x
  /-- The path starts at the initial state. -/
  init : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0
  /-- The path stays in the assumed growth bands. -/
  assumed : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
    ((recordOf d).gBoxes d.pd d.j).InAssumed (x t)

/-- The growth path of a generic stage recovers its boxes, and the pre-steer path solves its field
and recovers the blend boxes after the growth hit. -/
structure GenPreSteerPath (d : LeafData) : Prop where
  /-- The virtual growth path stays in the recovered growth bands up to `thor`. -/
  growth_rec : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor,
    ((recordOf d).gBoxes d.pd d.j).InRecovered
      ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t)
  /-- The virtual growth path solves the growth field up to `thor`. -/
  growth_sol : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
    ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
    (Readout.stageSetup d.pd d.j).thor ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th)
  /-- The pre-steer path is the virtual growth path up to the hit. -/
  pre_eq : EqOn ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th)
    ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th)
    (Icc (Readout.stageSetup d.pd d.j).tin ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th))
  /-- The pre-steer path solves its field up to `t1`. -/
  pre_sol : ODE.SolvesOn ((Readout.stageSetup d.pd d.j).preField d.pd.pr d.pd.th)
    ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin
    ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th)
  /-- The pre-steer path stays in the recovered blend bands between the hit and `t1`. -/
  blend_rec : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th)
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th),
    ((recordOf d).bBoxes d.pd d.j).InRecovered
      ((Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th t)

/-- A path that solves the steering field of a generic stage with kick `l` from the blend end up to
`c`, starts at the pre-steer state and stays in the assumed steer boxes. -/
structure GenSteerRun (d : LeafData) (l c : ℝ) (x : ℝ → StageState (d.j + 1)) : Prop where
  /-- The path solves the steering field with kick `l` up to `c`. -/
  sol : ODE.SolvesOn ((Readout.stageSetup d.pd d.j).fieldAt d.pd.pr d.pd.th l)
    ((Readout.stageSetup d.pd d.j).U d.pd.th) ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c x
  /-- The path starts at the pre-steer state at `t1`. -/
  init : x ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) =
    (Readout.stageSetup d.pd d.j).preSteer d.pd.pr d.pd.th
      ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th)
  /-- The path stays in the assumed steer bands. -/
  assumed : ∀ t ∈ Icc ((Readout.stageSetup d.pd d.j).t1 d.pd.pr d.pd.th) c,
    ((recordOf d).sBoxes d.pd d.j).InAssumed (x t)

section Generic

/-! ### The leaves at one stage

Each leaf of Lemma S is a statement about the box record `R d` at a stage `j`. The generic leaves
take `j = d.j` under `GenStanding d`, and the leaves of stage one take `j = 0` under
`OneStanding d`. -/

/-- Leaf `regularInputs` of Lemma S at stage `j`: the stage setup has regular inputs
(`RegularInputs`), from which its fields are smooth on the open set `U` and affine in the kick. -/
@[expose] def AtStage.RegularInputs (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  StageSetup.RegularInputs pd.pr pd.th (Readout.stageSetup pd j)

/-- Leaf `lengths` of Lemma S at stage `j`: the blend and steer lengths are nonnegative in clock
units and the largest kick `lamMax` is positive. -/
@[expose] def AtStage.Lengths (d : LeafData) (j : ℕ) : Prop :=
  let Sset := Readout.stageSetup d.pd j
  0 ≤ Sset.inp.blendLen / Sset.inp.Gam ∧ 0 ≤ Sset.inp.steerLen / Sset.inp.Gam ∧ 0 < Sset.inp.lamMax

/-- Leaf `fit` of Lemma S at stage `j`: the growth time `taMax` is positive and `taMax` plus the
blend and steer lengths fits in the horizon. -/
@[expose] def AtStage.Fit (R : LeafData → StageBoxLists) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  0 < (R d).taMax pd j ∧
    (R d).taMax pd j + Sset.inp.blendLen / Sset.inp.Gam + Sset.inp.steerLen / Sset.inp.Gam ≤
      Sset.inp.horizon

/-- Leaf `wfG` of Lemma S at stage `j`: the growth boxes are well formed on `U`. -/
@[expose] def AtStage.WfG (R : LeafData → StageBoxLists) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  ((R d).gBoxes pd j).WellFormed ((Readout.stageSetup pd j).U pd.th)

/-- Leaf `wfB` of Lemma S at stage `j`: the blend boxes are well formed on `U`. -/
@[expose] def AtStage.WfB (R : LeafData → StageBoxLists) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  ((R d).bBoxes pd j).WellFormed ((Readout.stageSetup pd j).U pd.th)

/-- Leaf `wfS` of Lemma S at stage `j`: the steer boxes are well formed on `U`. -/
@[expose] def AtStage.WfS (R : LeafData → StageBoxLists) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  ((R d).sBoxes pd j).WellFormed ((Readout.stageSetup pd j).U pd.th)

/-- Leaf `initG` of Lemma S at stage `j`: the initial state lies in the recovered growth bands. -/
@[expose] def AtStage.InitG (R : LeafData → StageBoxLists) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  ((R d).gBoxes pd j).InRecovered (Readout.stageSetup pd j).x0

/-- Leaf `recoverG_lower` of Lemma S at stage `j`: every solution of the growth field from the
initial state that stays in the assumed growth bands up to a time `c ≤ thor` stays above the
recovered lower edge of growth box `n`. -/
@[expose]
def AtStage.RecoverGLower (R : LeafData → StageBoxLists) (n : ℕ) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  ∀ hn : n < ((R d).growth pd j).length,
  ∀ c ∈ Icc Sset.tin Sset.thor, ∀ x : ℝ → StageState (j + 1),
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin c x →
    x Sset.tin = Sset.x0 →
    (∀ t ∈ Icc Sset.tin c, ((R d).gBoxes pd j).InAssumed (x t)) →
    ∀ t ∈ Icc Sset.tin c, (((R d).growth pd j).get ⟨n, hn⟩).lo' ≤
      (((R d).growth pd j).get ⟨n, hn⟩).f (x t)

/-- Leaf `recoverG_upper` of Lemma S at stage `j`: every solution of the growth field from the
initial state that stays in the assumed growth bands up to a time `c ≤ thor` stays below the
recovered upper edge of growth box `n`. -/
@[expose]
def AtStage.RecoverGUpper (R : LeafData → StageBoxLists) (n : ℕ) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  ∀ hn : n < ((R d).growth pd j).length,
  ∀ c ∈ Icc Sset.tin Sset.thor, ∀ x : ℝ → StageState (j + 1),
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin c x →
    x Sset.tin = Sset.x0 →
    (∀ t ∈ Icc Sset.tin c, ((R d).gBoxes pd j).InAssumed (x t)) →
    ∀ t ∈ Icc Sset.tin c, (((R d).growth pd j).get ⟨n, hn⟩).f (x t) ≤
      (((R d).growth pd j).get ⟨n, hn⟩).hi'

/-- Leaf `recoverG_compact` of Lemma S at stage `j`: such growth solutions stay in the compact set
of the growth boxes. -/
@[expose]
def AtStage.RecoverGCompact (R : LeafData → StageBoxLists) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  ((R d).gBoxes pd j).RecoverCompact (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin
    Sset.thor Sset.x0

/-- Leaf `hits` of Lemma S at stage `j`: if the virtual growth path stays recovered and solves the
growth field up to `thor`, its amplitude starts below the target, reaches it by `tin + taMax` and
increases strictly. -/
@[expose] def AtStage.Hits (R : LeafData → StageBoxLists) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  (∀ t ∈ Icc Sset.tin Sset.thor,
    ((R d).gBoxes pd j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
  ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
    (Sset.virtualGrowth pd.pr pd.th) →
  Sset.growthAmp pd.pr pd.th Sset.tin < Sset.inp.target ∧
    Sset.inp.target ≤ Sset.growthAmp pd.pr pd.th (Sset.tin + (R d).taMax pd j) ∧
    StrictMonoOn (Sset.growthAmp pd.pr pd.th) (Icc Sset.tin Sset.thor)

/-- Leaf `initB` of Lemma S at stage `j`: after the growth hit, the virtual growth path at the hit
time `ta` lies in the recovered blend bands. -/
@[expose] def AtStage.InitB (R : LeafData → StageBoxLists) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  (∀ t ∈ Icc Sset.tin Sset.thor,
    ((R d).gBoxes pd j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
  ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
    (Sset.virtualGrowth pd.pr pd.th) →
  Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
  ((R d).bBoxes pd j).InRecovered (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th))

/-- Leaf `recoverB_lower` of Lemma S at stage `j`: after the growth hit, every solution of the
pre-steer field from the hit state that stays in the assumed blend bands up to `c ≤ t1` stays above
the recovered lower edge of blend box `n`. -/
@[expose]
def AtStage.RecoverBLower (R : LeafData → StageBoxLists) (n : ℕ) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  ∀ hn : n < ((R d).blend pd j).length,
  (∀ t ∈ Icc Sset.tin Sset.thor,
    ((R d).gBoxes pd j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
  ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
    (Sset.virtualGrowth pd.pr pd.th) →
  Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
  ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (j + 1),
    ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
    x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
    (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, ((R d).bBoxes pd j).InAssumed (x t)) →
    ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, (((R d).blend pd j).get ⟨n, hn⟩).lo' ≤
      (((R d).blend pd j).get ⟨n, hn⟩).f (x t)

/-- Leaf `recoverB_upper` of Lemma S at stage `j`: after the growth hit, every solution of the
pre-steer field from the hit state that stays in the assumed blend bands up to `c ≤ t1` stays below
the recovered upper edge of blend box `n`. -/
@[expose]
def AtStage.RecoverBUpper (R : LeafData → StageBoxLists) (n : ℕ) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  ∀ hn : n < ((R d).blend pd j).length,
  (∀ t ∈ Icc Sset.tin Sset.thor,
    ((R d).gBoxes pd j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
  ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
    (Sset.virtualGrowth pd.pr pd.th) →
  Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
  ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (j + 1),
    ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
    x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
    (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, ((R d).bBoxes pd j).InAssumed (x t)) →
    ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, (((R d).blend pd j).get ⟨n, hn⟩).f (x t) ≤
      (((R d).blend pd j).get ⟨n, hn⟩).hi'

/-- Leaf `recoverB_compact` of Lemma S at stage `j`: after the growth hit, such blend solutions stay
in the compact set of the blend boxes. -/
@[expose]
def AtStage.RecoverBCompact (R : LeafData → StageBoxLists) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  (∀ t ∈ Icc Sset.tin Sset.thor,
    ((R d).gBoxes pd j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
  ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
    (Sset.virtualGrowth pd.pr pd.th) →
  Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
  ((R d).bBoxes pd j).RecoverCompact (Sset.preField pd.pr pd.th) (Sset.U pd.th)
    (Sset.ta pd.pr pd.th)
    (Sset.t1 pd.pr pd.th) (Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th))

/-- Leaf `initS` of Lemma S at stage `j`: after the growth and blend phases, the pre-steer path at
the blend end `t1` lies in the recovered steer bands. -/
@[expose] def AtStage.InitS (R : LeafData → StageBoxLists) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  (∀ t ∈ Icc Sset.tin Sset.thor,
    ((R d).gBoxes pd j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
  ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
    (Sset.virtualGrowth pd.pr pd.th) →
  Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
  EqOn (Sset.preSteer pd.pr pd.th) (Sset.virtualGrowth pd.pr pd.th)
    (Icc Sset.tin (Sset.ta pd.pr pd.th)) →
  ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) Sset.tin (Sset.t1 pd.pr pd.th)
    (Sset.preSteer pd.pr pd.th) →
  (∀ t ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th),
    ((R d).bBoxes pd j).InRecovered (Sset.preSteer pd.pr pd.th t)) →
  ((R d).sBoxes pd j).InRecovered (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th))

/-- Leaf `recoverS_lower` of Lemma S at stage `j`: after the growth and blend phases, for every kick
`l ∈ [0, lamMax]`, every solution of the steering field with kick `l` from the pre-steer state that
stays in the assumed steer bands up to `c ≤ tb` stays above the recovered lower edge of steer box
`n`. -/
@[expose]
def AtStage.RecoverSLower (R : LeafData → StageBoxLists) (n : ℕ) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  ∀ hn : n < ((R d).steer pd j).length,
  (∀ t ∈ Icc Sset.tin Sset.thor,
    ((R d).gBoxes pd j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
  ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
    (Sset.virtualGrowth pd.pr pd.th) →
  Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
  EqOn (Sset.preSteer pd.pr pd.th) (Sset.virtualGrowth pd.pr pd.th)
    (Icc Sset.tin (Sset.ta pd.pr pd.th)) →
  ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) Sset.tin (Sset.t1 pd.pr pd.th)
    (Sset.preSteer pd.pr pd.th) →
  (∀ t ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th),
    ((R d).bBoxes pd j).InRecovered (Sset.preSteer pd.pr pd.th t)) →
  ∀ l ∈ Icc 0 Sset.inp.lamMax,
  ∀ c ∈ Icc (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th), ∀ x : ℝ → StageState (j + 1),
    ODE.SolvesOn (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th) (Sset.t1 pd.pr pd.th) c x →
    x (Sset.t1 pd.pr pd.th) = Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th) →
    (∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c, ((R d).sBoxes pd j).InAssumed (x t)) →
    ∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c, (((R d).steer pd j).get ⟨n, hn⟩).lo' ≤
      (((R d).steer pd j).get ⟨n, hn⟩).f (x t)

/-- Leaf `recoverS_upper` of Lemma S at stage `j`: after the growth and blend phases, for every kick
`l ∈ [0, lamMax]`, every solution of the steering field with kick `l` from the pre-steer state that
stays in the assumed steer bands up to `c ≤ tb` stays below the recovered upper edge of steer box
`n`. -/
@[expose]
def AtStage.RecoverSUpper (R : LeafData → StageBoxLists) (n : ℕ) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  ∀ hn : n < ((R d).steer pd j).length,
  (∀ t ∈ Icc Sset.tin Sset.thor,
    ((R d).gBoxes pd j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
  ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
    (Sset.virtualGrowth pd.pr pd.th) →
  Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
  EqOn (Sset.preSteer pd.pr pd.th) (Sset.virtualGrowth pd.pr pd.th)
    (Icc Sset.tin (Sset.ta pd.pr pd.th)) →
  ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) Sset.tin (Sset.t1 pd.pr pd.th)
    (Sset.preSteer pd.pr pd.th) →
  (∀ t ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th),
    ((R d).bBoxes pd j).InRecovered (Sset.preSteer pd.pr pd.th t)) →
  ∀ l ∈ Icc 0 Sset.inp.lamMax,
  ∀ c ∈ Icc (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th), ∀ x : ℝ → StageState (j + 1),
    ODE.SolvesOn (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th) (Sset.t1 pd.pr pd.th) c x →
    x (Sset.t1 pd.pr pd.th) = Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th) →
    (∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c, ((R d).sBoxes pd j).InAssumed (x t)) →
    ∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c, (((R d).steer pd j).get ⟨n, hn⟩).f (x t) ≤
      (((R d).steer pd j).get ⟨n, hn⟩).hi'

/-- Leaf `recoverS_compact` of Lemma S at stage `j`: after the growth and blend phases, for every
kick in `[0, lamMax]`, such steer solutions stay in the compact set of the steer boxes. -/
@[expose]
def AtStage.RecoverSCompact (R : LeafData → StageBoxLists) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  (∀ t ∈ Icc Sset.tin Sset.thor,
    ((R d).gBoxes pd j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
  ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
    (Sset.virtualGrowth pd.pr pd.th) →
  Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
  EqOn (Sset.preSteer pd.pr pd.th) (Sset.virtualGrowth pd.pr pd.th)
    (Icc Sset.tin (Sset.ta pd.pr pd.th)) →
  ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) Sset.tin (Sset.t1 pd.pr pd.th)
    (Sset.preSteer pd.pr pd.th) →
  (∀ t ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th),
    ((R d).bBoxes pd j).InRecovered (Sset.preSteer pd.pr pd.th t)) →
  ∀ l ∈ Icc 0 Sset.inp.lamMax,
    ((R d).sBoxes pd j).RecoverCompact (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th)
      (Sset.t1 pd.pr pd.th)
      (Sset.tb pd.pr pd.th) (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th))

/-- Leaf `signs_zero` of Lemma S at stage `j`: once the three phases are recovered for every kick,
the landing function is negative at kick 0. -/
@[expose] def AtStage.SignsZero (R : LeafData → StageBoxLists) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  (∀ t ∈ Icc Sset.tin (Sset.ta pd.pr pd.th),
    ((R d).gBoxes pd j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
  ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
    (Sset.virtualGrowth pd.pr pd.th) →
  Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
  EqOn (Sset.preSteer pd.pr pd.th) (Sset.virtualGrowth pd.pr pd.th)
    (Icc Sset.tin (Sset.ta pd.pr pd.th)) →
  ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) Sset.tin (Sset.t1 pd.pr pd.th)
    (Sset.preSteer pd.pr pd.th) →
  (∀ t ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th),
    ((R d).bBoxes pd j).InRecovered (Sset.preSteer pd.pr pd.th t)) →
  (∀ l ∈ Icc 0 Sset.inp.lamMax,
      ODE.SolvesOn (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th) Sset.tin (Sset.tb pd.pr pd.th)
        (Sset.family pd.pr pd.th l) ∧
      EqOn (Sset.family pd.pr pd.th l) (Sset.preSteer pd.pr pd.th)
        (Icc Sset.tin (Sset.t1 pd.pr pd.th)) ∧
      ∀ t ∈ Icc (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th),
        ((R d).sBoxes pd j).InRecovered (Sset.family pd.pr pd.th l t)) →
  Sset.landing pd.pr pd.th 0 < 0

/-- Leaf `signs_max` of Lemma S at stage `j`: once the three phases are recovered for every kick,
the landing function is nonnegative at the largest kick `lamMax`. -/
@[expose] def AtStage.SignsMax (R : LeafData → StageBoxLists) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  (∀ t ∈ Icc Sset.tin (Sset.ta pd.pr pd.th),
    ((R d).gBoxes pd j).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
  ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
    (Sset.virtualGrowth pd.pr pd.th) →
  Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
  EqOn (Sset.preSteer pd.pr pd.th) (Sset.virtualGrowth pd.pr pd.th)
    (Icc Sset.tin (Sset.ta pd.pr pd.th)) →
  ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) Sset.tin (Sset.t1 pd.pr pd.th)
    (Sset.preSteer pd.pr pd.th) →
  (∀ t ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th),
    ((R d).bBoxes pd j).InRecovered (Sset.preSteer pd.pr pd.th t)) →
  (∀ l ∈ Icc 0 Sset.inp.lamMax,
      ODE.SolvesOn (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th) Sset.tin (Sset.tb pd.pr pd.th)
        (Sset.family pd.pr pd.th l) ∧
      EqOn (Sset.family pd.pr pd.th l) (Sset.preSteer pd.pr pd.th)
        (Icc Sset.tin (Sset.t1 pd.pr pd.th)) ∧
      ∀ t ∈ Icc (Sset.t1 pd.pr pd.th) (Sset.tb pd.pr pd.th),
        ((R d).sBoxes pd j).InRecovered (Sset.family pd.pr pd.th l t)) →
  0 ≤ Sset.landing pd.pr pd.th Sset.inp.lamMax

/-- The generic leaf of the regular inputs: `AtStage.RegularInputs` at stage `d.j` for every datum
in generic standing. -/
@[expose] def LemSGenRegularInputs : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.RegularInputs d d.j

/-- The generic leaf of the phase lengths: `AtStage.Lengths` at stage `d.j` for every datum in
generic standing. -/
@[expose] def LemSGenLengths : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.Lengths d d.j

/-- The generic leaf of the fit of the phases: `AtStage.Fit` at stage `d.j` for every datum in
generic standing. -/
@[expose] def LemSGenFit (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.Fit R d d.j

/-- The generic leaf of the well formed growth boxes: `AtStage.WfG` at stage `d.j` for every datum
in generic standing. -/
@[expose] def LemSGenWfG (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.WfG R d d.j

/-- The generic leaf of the well formed blend boxes: `AtStage.WfB` at stage `d.j` for every datum in
generic standing. -/
@[expose] def LemSGenWfB (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.WfB R d d.j

/-- The generic leaf of the well formed steer boxes: `AtStage.WfS` at stage `d.j` for every datum in
generic standing. -/
@[expose] def LemSGenWfS (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.WfS R d d.j

/-- The generic leaf of the initial growth bands: `AtStage.InitG` at stage `d.j` for every datum in
generic standing. -/
@[expose] def LemSGenInitG (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.InitG R d d.j

/-- The generic leaf of the lower recovery of growth box `n`: `AtStage.RecoverGLower` at stage
`d.j` for every datum in generic standing. -/
@[expose] def LemSGenRecoverGLower (R : LeafData → StageBoxLists) (n : ℕ) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.RecoverGLower R n d d.j

/-- The generic leaf of the upper recovery of growth box `n`: `AtStage.RecoverGUpper` at stage
`d.j` for every datum in generic standing. -/
@[expose] def LemSGenRecoverGUpper (R : LeafData → StageBoxLists) (n : ℕ) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.RecoverGUpper R n d d.j

/-- The generic leaf of the compact recovery of the growth boxes: `AtStage.RecoverGCompact` at
stage `d.j` for every datum in generic standing. -/
@[expose] def LemSGenRecoverGCompact (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.RecoverGCompact R d d.j

/-- The generic leaf of the growth hit: `AtStage.Hits` at stage `d.j` for every datum in generic
standing. -/
@[expose] def LemSGenHits (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.Hits R d d.j

/-- The generic leaf of the initial blend bands: `AtStage.InitB` at stage `d.j` for every datum in
generic standing. -/
@[expose] def LemSGenInitB (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.InitB R d d.j

/-- The generic leaf of the lower recovery of blend box `n`: `AtStage.RecoverBLower` at stage `d.j`
for every datum in generic standing. -/
@[expose] def LemSGenRecoverBLower (R : LeafData → StageBoxLists) (n : ℕ) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.RecoverBLower R n d d.j

/-- The generic leaf of the upper recovery of blend box `n`: `AtStage.RecoverBUpper` at stage `d.j`
for every datum in generic standing. -/
@[expose] def LemSGenRecoverBUpper (R : LeafData → StageBoxLists) (n : ℕ) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.RecoverBUpper R n d d.j

/-- The generic leaf of the compact recovery of the blend boxes: `AtStage.RecoverBCompact` at stage
`d.j` for every datum in generic standing. -/
@[expose] def LemSGenRecoverBCompact (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.RecoverBCompact R d d.j

/-- The generic leaf of the initial steer bands: `AtStage.InitS` at stage `d.j` for every datum in
generic standing. -/
@[expose] def LemSGenInitS (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.InitS R d d.j

/-- The generic leaf of the lower recovery of steer box `n`: `AtStage.RecoverSLower` at stage `d.j`
for every datum in generic standing. -/
@[expose] def LemSGenRecoverSLower (R : LeafData → StageBoxLists) (n : ℕ) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.RecoverSLower R n d d.j

/-- The generic leaf of the upper recovery of steer box `n`: `AtStage.RecoverSUpper` at stage `d.j`
for every datum in generic standing. -/
@[expose] def LemSGenRecoverSUpper (R : LeafData → StageBoxLists) (n : ℕ) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.RecoverSUpper R n d d.j

/-- The generic leaf of the compact recovery of the steer boxes: `AtStage.RecoverSCompact` at stage
`d.j` for every datum in generic standing. -/
@[expose] def LemSGenRecoverSCompact (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.RecoverSCompact R d d.j

/-- The generic leaf of the sign of the landing function at kick 0: `AtStage.SignsZero` at stage
`d.j` for every datum in generic standing. -/
@[expose] def LemSGenSignsZero (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.SignsZero R d d.j

/-- The generic leaf of the sign of the landing function at `lamMax`: `AtStage.SignsMax` at stage
`d.j` for every datum in generic standing. -/
@[expose] def LemSGenSignsMax (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.SignsMax R d d.j

/-- The generic leaves `LemSGenRecoverGLower R n` for every box index `n ≥ n₀`, the boxes of the
older layers. -/
@[expose] def LemSGenRecoverGLowerFrom (R : LeafData → StageBoxLists) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → LemSGenRecoverGLower R n

/-- The generic leaves `LemSGenRecoverGUpper R n` for every box index `n ≥ n₀`, the boxes of the
older layers. -/
@[expose] def LemSGenRecoverGUpperFrom (R : LeafData → StageBoxLists) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → LemSGenRecoverGUpper R n

/-- The generic leaves `LemSGenRecoverBLower R n` for every box index `n ≥ n₀`, the boxes of the
older layers. -/
@[expose] def LemSGenRecoverBLowerFrom (R : LeafData → StageBoxLists) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → LemSGenRecoverBLower R n

/-- The generic leaves `LemSGenRecoverBUpper R n` for every box index `n ≥ n₀`, the boxes of the
older layers. -/
@[expose] def LemSGenRecoverBUpperFrom (R : LeafData → StageBoxLists) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → LemSGenRecoverBUpper R n

/-- The generic leaves `LemSGenRecoverSLower R n` for every box index `n ≥ n₀`, the boxes of the
older layers. -/
@[expose] def LemSGenRecoverSLowerFrom (R : LeafData → StageBoxLists) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → LemSGenRecoverSLower R n

/-- The generic leaves `LemSGenRecoverSUpper R n` for every box index `n ≥ n₀`, the boxes of the
older layers. -/
@[expose] def LemSGenRecoverSUpperFrom (R : LeafData → StageBoxLists) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → LemSGenRecoverSUpper R n

/-- A property of every index follows from the indices below `n₀` and those from `n₀` on. -/
theorem family_of_fixed_and_from {H : ℕ → Prop} (n₀ : ℕ) (hfixed : ∀ n, n < n₀ → H n)
    (hfrom : ∀ n, n₀ ≤ n → H n) : ∀ n, H n :=
  fun n ↦ (lt_or_ge n n₀).elim (hfixed n) (hfrom n)

end Generic

section StageOne

/-- The stage one leaf of the regular inputs: `AtStage.RegularInputs` at stage 0 for every datum
with `OneStanding`. -/
@[expose] def LemSOneRegularInputs : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.RegularInputs d 0

/-- The stage one leaf of the phase lengths: `AtStage.Lengths` at stage 0 for every datum with
`OneStanding`. -/
@[expose] def LemSOneLengths : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.Lengths d 0

/-- The stage one leaf of the fit of the phases: `AtStage.Fit` at stage 0 for every datum with
`OneStanding`. -/
@[expose] def LemSOneFit (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.Fit R d 0

/-- The stage one leaf of the well formed growth boxes: `AtStage.WfG` at stage 0 for every datum
with `OneStanding`. -/
@[expose] def LemSOneWfG (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.WfG R d 0

/-- The stage one leaf of the well formed blend boxes: `AtStage.WfB` at stage 0 for every datum with
`OneStanding`. -/
@[expose] def LemSOneWfB (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.WfB R d 0

/-- The stage one leaf of the well formed steer boxes: `AtStage.WfS` at stage 0 for every datum with
`OneStanding`. -/
@[expose] def LemSOneWfS (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.WfS R d 0

/-- The stage one leaf of the initial growth bands: `AtStage.InitG` at stage 0 for every datum with
`OneStanding`. -/
@[expose] def LemSOneInitG (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.InitG R d 0

/-- The stage one leaf of the lower recovery of growth box `n`: `AtStage.RecoverGLower` at stage 0
for every datum with `OneStanding`. -/
@[expose] def LemSOneRecoverGLower (R : LeafData → StageBoxLists) (n : ℕ) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.RecoverGLower R n d 0

/-- The stage one leaf of the upper recovery of growth box `n`: `AtStage.RecoverGUpper` at stage 0
for every datum with `OneStanding`. -/
@[expose] def LemSOneRecoverGUpper (R : LeafData → StageBoxLists) (n : ℕ) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.RecoverGUpper R n d 0

/-- The stage one leaf of the compact recovery of the growth boxes: `AtStage.RecoverGCompact` at
stage 0 for every datum with `OneStanding`. -/
@[expose] def LemSOneRecoverGCompact (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.RecoverGCompact R d 0

/-- The stage one leaf of the growth hit: `AtStage.Hits` at stage 0 for every datum with
`OneStanding`. -/
@[expose] def LemSOneHits (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.Hits R d 0

/-- The stage one leaf of the initial blend bands: `AtStage.InitB` at stage 0 for every datum with
`OneStanding`. -/
@[expose] def LemSOneInitB (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.InitB R d 0

/-- The stage one leaf of the lower recovery of blend box `n`: `AtStage.RecoverBLower` at stage 0
for every datum with `OneStanding`. -/
@[expose] def LemSOneRecoverBLower (R : LeafData → StageBoxLists) (n : ℕ) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.RecoverBLower R n d 0

/-- The stage one leaf of the upper recovery of blend box `n`: `AtStage.RecoverBUpper` at stage 0
for every datum with `OneStanding`. -/
@[expose] def LemSOneRecoverBUpper (R : LeafData → StageBoxLists) (n : ℕ) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.RecoverBUpper R n d 0

/-- The stage one leaf of the compact recovery of the blend boxes: `AtStage.RecoverBCompact` at
stage 0 for every datum with `OneStanding`. -/
@[expose] def LemSOneRecoverBCompact (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.RecoverBCompact R d 0

/-- The stage one leaf of the initial steer bands: `AtStage.InitS` at stage 0 for every datum with
`OneStanding`. -/
@[expose] def LemSOneInitS (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.InitS R d 0

/-- The stage one leaf of the lower recovery of steer box `n`: `AtStage.RecoverSLower` at stage 0
for every datum with `OneStanding`. -/
@[expose] def LemSOneRecoverSLower (R : LeafData → StageBoxLists) (n : ℕ) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.RecoverSLower R n d 0

/-- The stage one leaf of the upper recovery of steer box `n`: `AtStage.RecoverSUpper` at stage 0
for every datum with `OneStanding`. -/
@[expose] def LemSOneRecoverSUpper (R : LeafData → StageBoxLists) (n : ℕ) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.RecoverSUpper R n d 0

/-- The stage one leaf of the compact recovery of the steer boxes: `AtStage.RecoverSCompact` at
stage 0 for every datum with `OneStanding`. -/
@[expose] def LemSOneRecoverSCompact (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.RecoverSCompact R d 0

/-- The stage one leaf of the sign of the landing function at kick 0: `AtStage.SignsZero` at stage
0 for every datum with `OneStanding`. -/
@[expose] def LemSOneSignsZero (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.SignsZero R d 0

/-- The stage one leaf of the sign of the landing function at `lamMax`: `AtStage.SignsMax` at stage
0 for every datum with `OneStanding`. -/
@[expose] def LemSOneSignsMax (R : LeafData → StageBoxLists) : Prop :=
  ∀ d : LeafData, OneStanding d → AtStage.SignsMax R d 0

end StageOne

section Assembly

/-- The leaves of Lemma S for the box record `R d` at stage `j`, which make up `StageLeaves`
together with the regularity of the stage fields. -/
structure StageHeads (R : LeafData → StageBoxLists) (d : LeafData) (j : ℕ) : Prop where
  /-- The leaf `AtStage.RegularInputs`. -/
  regularInputs : AtStage.RegularInputs d j
  /-- The leaf `AtStage.Lengths`. -/
  lengths : AtStage.Lengths d j
  /-- The leaf `AtStage.Fit`. -/
  fit : AtStage.Fit R d j
  /-- The leaf `AtStage.WfG`. -/
  wfG : AtStage.WfG R d j
  /-- The leaf `AtStage.WfB`. -/
  wfB : AtStage.WfB R d j
  /-- The leaf `AtStage.WfS`. -/
  wfS : AtStage.WfS R d j
  /-- The leaf `AtStage.InitG`. -/
  initG : AtStage.InitG R d j
  /-- The leaf `AtStage.RecoverGLower`. -/
  recoverG_lower : ∀ n, AtStage.RecoverGLower R n d j
  /-- The leaf `AtStage.RecoverGUpper`. -/
  recoverG_upper : ∀ n, AtStage.RecoverGUpper R n d j
  /-- The leaf `AtStage.RecoverGCompact`. -/
  recoverG_compact : AtStage.RecoverGCompact R d j
  /-- The leaf `AtStage.Hits`. -/
  hits : AtStage.Hits R d j
  /-- The leaf `AtStage.InitB`. -/
  initB : AtStage.InitB R d j
  /-- The leaf `AtStage.RecoverBLower`. -/
  recoverB_lower : ∀ n, AtStage.RecoverBLower R n d j
  /-- The leaf `AtStage.RecoverBUpper`. -/
  recoverB_upper : ∀ n, AtStage.RecoverBUpper R n d j
  /-- The leaf `AtStage.RecoverBCompact`. -/
  recoverB_compact : AtStage.RecoverBCompact R d j
  /-- The leaf `AtStage.InitS`. -/
  initS : AtStage.InitS R d j
  /-- The leaf `AtStage.RecoverSLower`. -/
  recoverS_lower : ∀ n, AtStage.RecoverSLower R n d j
  /-- The leaf `AtStage.RecoverSUpper`. -/
  recoverS_upper : ∀ n, AtStage.RecoverSUpper R n d j
  /-- The leaf `AtStage.RecoverSCompact`. -/
  recoverS_compact : AtStage.RecoverSCompact R d j
  /-- The leaf `AtStage.SignsZero`. -/
  signs_zero : AtStage.SignsZero R d j
  /-- The leaf `AtStage.SignsMax`. -/
  signs_max : AtStage.SignsMax R d j

/-- The leaves of Lemma S at stage `j` give the stage leaves of the box record at that stage. -/
theorem StageHeads.stageLeaves {R : LeafData → StageBoxLists} {d : LeafData} {j : ℕ}
    (h : StageHeads R d j) :
    StageLeaves d.pd.pr d.pd.th (Readout.stageSetup d.pd j) ((R d).runData d.pd j) := by
  set pd := d.pd
  have hreg : RegularInputs pd.pr pd.th (Readout.stageSetup pd j) := h.regularInputs
  have recG : ∀ (t : ℝ), ((R d).gBoxes pd j).toRunData.Recovered
      (Protocol.StageSetup.virtualGrowth pd.pr pd.th (Readout.stageSetup pd j) t) ↔
      ((R d).gBoxes pd j).InRecovered
        (Protocol.StageSetup.virtualGrowth pd.pr pd.th (Readout.stageSetup pd j) t) :=
    fun t ↦ Boxes.toRunData_recovered _ _
  refine
    { isOpen := isOpen_U hreg
      smooth_growth := smooth_growthField hreg
      smooth_pre := smooth_preField hreg
      smooth_field := smooth_fieldAt hreg
      affine := affine_fieldAt hreg
      agree_growth := fun l t x ht ↦ agree_growth_of hreg l t x ht
      agree_free := fun l t x ht ↦ agree_free_of hreg l t x ht
      wfG := Boxes.toRunData_wellFormed _ (h.wfG)
      wfB := Boxes.toRunData_wellFormed _ (h.wfB)
      wfS := Boxes.toRunData_wellFormed _ (h.wfS)
      lengths := h.lengths
      fit := h.fit
      initG := Boxes.init_of_boxes _ (h.initG)
      recoverG := ?_
      hits := ?_
      initB := ?_
      recoverB := ?_
      initS := ?_
      recoverS := ?_
      signs := ?_ }
  · exact Boxes.recover_of_families _
      (fun i ↦ fun c hc x hx hx0 hass t ht ↦ by
        have := h.recoverG_lower i.1 i.2 c hc x hx hx0 hass t ht
        simpa [StageBoxLists.gBoxes, Boxes.ofList] using this)
      (fun i ↦ fun c hc x hx hx0 hass t ht ↦ by
        have := h.recoverG_upper i.1 i.2 c hc x hx hx0 hass t ht
        simpa [StageBoxLists.gBoxes, Boxes.ofList] using this)
      (h.recoverG_compact)
  · intro hrec hsol
    exact h.hits (fun t ht ↦ (recG t).1 (hrec t ht)) hsol
  · intro hrec hsol hhit
    exact Boxes.init_of_boxes _ (h.initB (fun t ht ↦ (recG t).1 (hrec t ht)) hsol hhit)
  · intro hrec hsol hhit
    exact Boxes.recover_of_families _
      (fun i ↦ fun c hc x hx hx0 hass t ht ↦ by
        have := h.recoverB_lower i.1 i.2 (fun t ht ↦ (recG t).1 (hrec t ht)) hsol hhit
          c hc x hx hx0 hass t ht
        simpa [StageBoxLists.bBoxes, Boxes.ofList] using this)
      (fun i ↦ fun c hc x hx hx0 hass t ht ↦ by
        have := h.recoverB_upper i.1 i.2 (fun t ht ↦ (recG t).1 (hrec t ht)) hsol hhit
          c hc x hx hx0 hass t ht
        simpa [StageBoxLists.bBoxes, Boxes.ofList] using this)
      (h.recoverB_compact (fun t ht ↦ (recG t).1 (hrec t ht)) hsol hhit)
  · intro hrec hsol hhit heq hsolB hrecB
    have hrec' := fun t ht ↦ (recG t).1 (hrec t ht)
    have hrecB' : ∀ t ∈ Icc _ _, ((R d).bBoxes pd j).InRecovered _ :=
      fun t ht ↦ (Boxes.toRunData_recovered _ _).1 (hrecB t ht)
    exact Boxes.init_of_boxes _ (h.initS hrec' hsol hhit heq hsolB hrecB')
  · intro hrec hsol hhit heq hsolB hrecB l hl
    have hrec' := fun t ht ↦ (recG t).1 (hrec t ht)
    have hrecB' : ∀ t ∈ Icc _ _, ((R d).bBoxes pd j).InRecovered _ :=
      fun t ht ↦ (Boxes.toRunData_recovered _ _).1 (hrecB t ht)
    exact Boxes.recover_of_families _
      (fun i ↦ fun c hc x hx hx0 hass t ht ↦ by
        have := h.recoverS_lower i.1 i.2 hrec' hsol hhit heq hsolB hrecB' l hl c hc x
            hx hx0 hass t ht
        simpa [StageBoxLists.sBoxes, Boxes.ofList] using this)
      (fun i ↦ fun c hc x hx hx0 hass t ht ↦ by
        have := h.recoverS_upper i.1 i.2 hrec' hsol hhit heq hsolB hrecB' l hl c hc x
            hx hx0 hass t ht
        simpa [StageBoxLists.sBoxes, Boxes.ofList] using this)
      (h.recoverS_compact hrec' hsol hhit heq hsolB hrecB' l hl)
  · intro hrecG hsol hhit heq hsolB hrecB hfam
    have hrecG' : ∀ t ∈ Icc _ _, ((R d).gBoxes pd j).InRecovered _ :=
      fun t ht ↦ (recG t).1 (hrecG t ht)
    have hrecB' : ∀ t ∈ Icc _ _, ((R d).bBoxes pd j).InRecovered _ :=
      fun t ht ↦ (Boxes.toRunData_recovered _ _).1 (hrecB t ht)
    have hfam' : ∀ l ∈ Icc (0 : ℝ) _,
        ODE.SolvesOn _ _ _ _ (Protocol.StageSetup.family pd.pr pd.th (Readout.stageSetup pd j) l) ∧
        EqOn _ _ _ ∧ ∀ t ∈ Icc _ _, ((R d).sBoxes pd j).InRecovered _ :=
      fun l hl ↦ ⟨(hfam l hl).1, (hfam l hl).2.1,
        fun t ht ↦ (Boxes.toRunData_recovered _ _).1 ((hfam l hl).2.2 t ht)⟩
    exact ⟨h.signs_zero hrecG' hsol hhit heq hsolB hrecB' hfam',
      h.signs_max hrecG' hsol hhit heq hsolB hrecB' hfam'⟩


/-- The generic leaf families of a box record: the twenty-one leaves of Lemma S at every datum in
generic standing. -/
structure GenHeads (R : LeafData → StageBoxLists) : Prop where
  /-- The generic leaf `LemSGenRegularInputs`. -/
  regularInputs : LemSGenRegularInputs
  /-- The generic leaf `LemSGenLengths`. -/
  lengths : LemSGenLengths
  /-- The generic leaf `LemSGenFit`. -/
  fit : LemSGenFit R
  /-- The generic leaf `LemSGenWfG`. -/
  wfG : LemSGenWfG R
  /-- The generic leaf `LemSGenWfB`. -/
  wfB : LemSGenWfB R
  /-- The generic leaf `LemSGenWfS`. -/
  wfS : LemSGenWfS R
  /-- The generic leaf `LemSGenInitG`. -/
  initG : LemSGenInitG R
  /-- The generic leaf `LemSGenRecoverGLower`. -/
  recoverG_lower : ∀ n, LemSGenRecoverGLower R n
  /-- The generic leaf `LemSGenRecoverGUpper`. -/
  recoverG_upper : ∀ n, LemSGenRecoverGUpper R n
  /-- The generic leaf `LemSGenRecoverGCompact`. -/
  recoverG_compact : LemSGenRecoverGCompact R
  /-- The generic leaf `LemSGenHits`. -/
  hits : LemSGenHits R
  /-- The generic leaf `LemSGenInitB`. -/
  initB : LemSGenInitB R
  /-- The generic leaf `LemSGenRecoverBLower`. -/
  recoverB_lower : ∀ n, LemSGenRecoverBLower R n
  /-- The generic leaf `LemSGenRecoverBUpper`. -/
  recoverB_upper : ∀ n, LemSGenRecoverBUpper R n
  /-- The generic leaf `LemSGenRecoverBCompact`. -/
  recoverB_compact : LemSGenRecoverBCompact R
  /-- The generic leaf `LemSGenInitS`. -/
  initS : LemSGenInitS R
  /-- The generic leaf `LemSGenRecoverSLower`. -/
  recoverS_lower : ∀ n, LemSGenRecoverSLower R n
  /-- The generic leaf `LemSGenRecoverSUpper`. -/
  recoverS_upper : ∀ n, LemSGenRecoverSUpper R n
  /-- The generic leaf `LemSGenRecoverSCompact`. -/
  recoverS_compact : LemSGenRecoverSCompact R
  /-- The generic leaf `LemSGenSignsZero`. -/
  signs_zero : LemSGenSignsZero R
  /-- The generic leaf `LemSGenSignsMax`. -/
  signs_max : LemSGenSignsMax R

/-- The generic heads give the leaves at stage `d.j` of every datum in standing. -/
theorem GenHeads.atStage {R : LeafData → StageBoxLists} (hR : GenHeads R) {d : LeafData}
    (hst : GenStanding d) : StageHeads R d d.j :=
  ⟨hR.regularInputs d hst, hR.lengths d hst, hR.fit d hst, hR.wfG d hst, hR.wfB d hst,
    hR.wfS d hst, hR.initG d hst, fun n ↦ hR.recoverG_lower n d hst,
    fun n ↦ hR.recoverG_upper n d hst, hR.recoverG_compact d hst, hR.hits d hst, hR.initB d hst,
    fun n ↦ hR.recoverB_lower n d hst, fun n ↦ hR.recoverB_upper n d hst,
    hR.recoverB_compact d hst, hR.initS d hst, fun n ↦ hR.recoverS_lower n d hst,
    fun n ↦ hR.recoverS_upper n d hst, hR.recoverS_compact d hst, hR.signs_zero d hst,
    hR.signs_max d hst⟩

/-- The generic heads of a box record give its `StageLeaves` at the stage of every datum in generic
standing, the input of the stage schema. -/
theorem stageLeaves_of_genHeads (R : LeafData → StageBoxLists) (hR : GenHeads R) (d : LeafData)
    (hst : GenStanding d) :
    StageLeaves d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j) :=
  (hR.atStage hst).stageLeaves

end Assembly

end Leaves
end AffineCore
