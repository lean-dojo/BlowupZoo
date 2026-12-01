/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Facts
import AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis
import AffineCore.Skeleton.Statement.StageAnalysis.ModelLinks
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.Stage1Run
public import AffineCore.Skeleton.Framework.StageAux.GenSlots
import AffineCore.Skeleton.Framework.StageAux.Stage1UpToB
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
# Leaf data in standing at a generic stage

`genLeafData` fills the leaf data of stage `n` with every constant chosen from the letters (the
hypothesis constants, the growth, blend, steer and core box constants, the first stage letters and
the deviation `boxDev`). `genStanding_of_pre` shows that pre-standing at stage `n`, together with
the box facts slot, the schedule slot and the letter facts of the constants, puts this leaf data in
standing `GenStanding`, the hypothesis of every generic leaf.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenStandingOf

open Protocol Protocol.StageSetup Leaves

/-- The deviation `(1 + kRed + kChi1 + kW0 + kV0) εs` allowed in the steer model. -/
@[expose]
def boxDev (L : StageAnalysis.StageLetters) (εs : ℝ) : ℝ :=
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs

/-- The leaf data of stage `n` with all constants chosen from the letters. -/
@[expose]
def genLeafData (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) : LeafData :=
  ⟨W, L, P, ε, εs, boxDev L εs, N1, k, StageAnalysis.HypConsts.ofLetters W L P εs,
    BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs,
      BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs,
    BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs, BoxesGeneric.CoreConsts.ofLetters W L,
    BoxesStage1.FirstStageLetters.ofLetters P, n⟩

/-- The box facts at stage `n` for the constants chosen from the letters: the blend and steer leaf
facts, adequate growth constants, and the fact bundles `GrowthFacts`, `InitBSFacts`,
`SteerPampFacts`, `HitsGap`, `SteerDataFacts` and `Us0Facts`. -/
structure BoxFactsAt (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) : Prop where
  /-- The blend and steer boxes satisfy the generic leaf hypotheses at this stage. -/
  boxFacts : BoxesGeneric.LeafFacts W P N1 k (StageAnalysis.HypConsts.ofLetters W L P εs)
    (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
      (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs)
    (BoxesGeneric.CoreConsts.ofLetters W L) εs n
  /-- The chosen growth constants satisfy their adequacy conditions. -/
  hcG : GrowthAdequate.Adequate (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs) W
    (StageAnalysis.HypConsts.ofLetters W L P εs)
  /-- The planted state and growth boxes satisfy the growth-stage estimates. -/
  growthFacts : GrowthAdequate.GrowthFacts W P N1 k (StageAnalysis.HypConsts.ofLetters W L P εs)
    (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs) n
  /-- The recovered growth bounds supply the initial blend and steering bounds. -/
  initBS : GrowthAdequate.InitBSFacts W P N1 k (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs)
    (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
      (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs) n
  /-- The steering amplitude estimates hold with the chosen deviation allowance. -/
  steerPamp : GrowthAdequate.SteerPampFacts W P N1 k
    (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
    (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs) n (boxDev L εs)
  /-- The growing-mode slope has the margin required to hit the target. -/
  hitsGap : GrowthAdequate.HitsGap L εs W P N1 k
    (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs) n
  /-- The initial steering data lie in their prescribed normalized bands. -/
  steerData : GrowthAdequate.SteerDataFacts W P N1 k (StageAnalysis.HypConsts.ofLetters W L P εs)
    (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs)
      (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
    (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs) n εs (boxDev L εs)
  /-- The initial growing-mode slope has its prescribed relative error. -/
  us0 : GrowthAdequate.Us0Facts W P N1 k n (4 * L.kGyr * εs)

/-- The slot that `BoxFactsAt` holds at every stage in pre-standing. -/
@[expose] def BoxFactsSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ),
    GenSlots.GenPreStanding W L P ε εs N1 k n → BoxFactsAt W L P ε εs N1 k n

/-- The slot that `boxDev < 1` at every stage in pre-standing. -/
@[expose] def DevLtSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ),
    GenSlots.GenPreStanding W L P ε εs N1 k n → boxDev L εs < 1

/-- The slot that in pre-standing the schedule facts hold up to stage `n` and
`tIn n < tIn (n + 1)`. -/
@[expose] def GenSchedSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ),
    GenSlots.GenPreStanding W L P ε εs N1 k n →
    (∀ m : ℕ, m ≤ n → SchedFacts P N1 k (Protocol.readout W P N1 k) m) ∧
    Readout.tIn (protocolData W.CS P N1 k) n < Readout.tIn (protocolData W.CS P N1 k) (n + 1)

/-- The model links give the end sign condition `EndSignAt` with deviation `boxDev`. -/
theorem endSignAt_of_modelLinks {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {εs : ℝ} (hL : L.Valid) (hεs : 0 < εs)
    (ml : StageAnalysis.ModelLinks W L P εs) :
    EndSignAt P (boxDev L εs) := by
  obtain ⟨K, δ₀, _, _, hbody, _, _, hle⟩ := ml.endSign
  have hbox : 0 < 1 + L.kRed + L.kChi1 + L.kW0 + L.kV0 := by
    linarith [hL.kRed_pos, hL.kChi1_pos, hL.kW0_pos, hL.kV0_pos]
  have hdev : 0 < boxDev L εs := mul_pos hbox hεs
  intro M hM hend
  obtain ⟨h0, hc⟩ := hbody (boxDev L εs) hdev hle M hM hend
  exact ⟨fun hmu ↦ (h0 hmu).2, fun hmu ↦ (hc hmu).2⟩

/-- From `HypH` at stage `n + 1` and `tIn n < tIn (n + 1)`, the planting times increase strictly up
to `n + 1`. -/
theorem chain_of {C : StageAnalysis.HypConsts} {W : StageWindows} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 1))
    (hlt : Readout.tIn (protocolData W.CS P N1 k) n <
      Readout.tIn (protocolData W.CS P N1 k) (n + 1)) :
    ∀ i : ℕ, i < n + 1 → Readout.tIn (protocolData W.CS P N1 k) i <
      Readout.tIn (protocolData W.CS P N1 k) (i + 1) := by
  intro j hj
  rcases Nat.lt_or_ge j n with hjn | hjn
  · obtain ⟨h1, h2, h3, h4⟩ := hH.times (j + 1) (Nat.succ_pos j) (by omega)
    have e0 : (Protocol.readout W P N1 k).tIn (j + 1) = Readout.tIn (protocolData W.CS P N1 k) j :=
      Bridge.readout_tIn_succ W P N1 k j
    have e1 : (Protocol.readout W P N1 k).tIn (j + 1 + 1) =
        Readout.tIn (protocolData W.CS P N1 k) (j + 1) :=
      Bridge.readout_tIn_succ W P N1 k (j + 1)
    rw [e0] at h1
    rw [h4, e1] at h3
    exact (h1.trans h2).trans h3
  · have : j = n := by omega
    subst this
    exact hlt

/-- In pre-standing with `tIn n < tIn (n + 1)`, the stage index at `tIn n` is `n`. -/
theorem idxIn_of_pre {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenPreStanding W L P ε εs N1 k n)
    (hlt : Readout.tIn (protocolData W.CS P N1 k) n <
      Readout.tIn (protocolData W.CS P N1 k) (n + 1)) :
    Readout.stageIndex (protocolData W.CS P N1 k) (Readout.tIn (protocolData W.CS P N1 k) n) = n :=
  (Protocol.indexFactsBelow_of_chain _ (chain_of s.hH.1 hlt) n (Nat.lt_succ_self n)).2

/-- `boxDev < 1` in pre-standing, from `SmallEnough`. -/
theorem devLtSlot_of : DevLtSlot := by
  intro W L P ε εs N1 k n s
  have h := s.hsmall.box_half
  unfold boxDev
  linarith

/-- In pre-standing the log gain of the first stage is at least one. -/
theorem logGain_one_ge_of_pre {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    1 ≤ logGain P N1 k 1 := by
  obtain ⟨hN1, hlog, -, -, -⟩ := Stage1Run.schedule_at_one W P εs N1 k s.hschedF
  have h1 : 1 ≤ Real.log N1 := by
    have := s.hsmall.epss_le_one
    have hl : 0 ≤ Real.log N1 := Real.log_nonneg hN1.le
    nlinarith
  unfold logGain
  have hb : 0 < beta := by unfold beta; norm_num
  have hN : N P N1 1 = N1 := rfl
  rw [hN]
  nlinarith

/-- `boxDev` is positive for valid letters and `εs > 0`. -/
theorem boxDev_pos {L : StageAnalysis.StageLetters} {εs : ℝ} (hL : L.Valid) (hεs : 0 < εs) :
    0 < boxDev L εs := by
  have hbox : 0 < 1 + L.kRed + L.kChi1 + L.kW0 + L.kV0 := by
    linarith [hL.kRed_pos, hL.kChi1_pos, hL.kW0_pos, hL.kV0_pos]
  exact mul_pos hbox hεs

/-- In pre-standing with the box facts, the schedule facts, the letter facts of the constants,
`hypH` and no defaults below, the generic leaf data is in standing. -/
private theorem genStanding_of {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenPreStanding W L P ε εs N1 k n)
    (hB : BoxFactsAt W L P ε εs N1 k n)
    (hsched : ∀ m : ℕ, m ≤ n → SchedFacts P N1 k (Protocol.readout W P N1 k) m)
    (hlt : Readout.tIn (protocolData W.CS P N1 k) n <
      Readout.tIn (protocolData W.CS P N1 k) (n + 1))
    (hcpos : ConstsFacts (StageAnalysis.HypConsts.ofLetters W L P εs) W P)
    (hHb : ∀ m : ℕ, 2 ≤ m → m ≤ n → StageAnalysis.hypH W L P ε εs N1 k
        (Protocol.readout W P N1 k) m)
    (hNDb : ∀ m : ℕ, m < n → NoDefault (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) m)) :
    GenStanding (genLeafData W L P ε εs N1 k n) := by
  exact
    { one_le := s.hn
      hW := s.hW
      hL := s.hL
      hDom := s.hDom
      hP := s.hP
      hPW := s.hPW
      hε := s.hε
      hεle := s.hεle
      hεs := s.hεs
      hsmall := s.hsmall
      hdev := boxDev_pos s.hL s.hεs
      hdev_lt := devLtSlot_of W L P ε εs N1 k n s
      hN1 := (Stage1Run.schedule_at_one W P εs N1 k s.hschedF).1
      hL1 := logGain_one_ge_of_pre s
      hk := s.hk
      hschedF := s.hschedF
      hML := s.ml
      hCdef := rfl
      hH := s.hH.1
      hExtra := s.hH.2
      hHbelow := hHb
      sched := hsched n le_rfl
      schedBelow := fun m hm ↦ hsched m hm.le
      cpos := hcpos
      once := ⟨endSignAt_of_modelLinks s.hL s.hεs s.ml⟩
      idx := Protocol.indexFactsBelow_of_chain _ (chain_of s.hH.1 hlt)
      noDefaultBelow := hNDb
      thNonneg := Stage1UpToB.th_nonneg W P N1 k
      boxFacts := hB.boxFacts
      hcG := hB.hcG
      growthFacts := hB.growthFacts
      initBS := hB.initBS
      steerPamp := hB.steerPamp
      hitsGap := hB.hitsGap
      steerData := hB.steerData
      us0 := hB.us0
      hcBeq := rfl
      hcSeq := rfl
      hKeq := rfl
      hcGeq := rfl
      hdevEq := rfl }

/-- From the box facts slot, the schedule slot and the letter facts of the constants, pre-standing
at stage `n` puts `genLeafData` in standing. -/
theorem genStanding_of_pre (hB : BoxFactsSlot) (hS : GenSchedSlot) (hC : ConstsFactsOfLetters)
    {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    GenStanding (genLeafData W L P ε εs N1 k n) :=
  genStanding_of s (hB W L P ε εs N1 k n s) (hS W L P ε εs N1 k n s).1 (hS W L P ε εs N1 k n s).2
    (hC W L P ε εs s.hW s.hL s.hεs s.hsmall) s.hHbelow s.noDefaultBelow

end GenStandingOf
end StageAux
end Skeleton
end AffineCore
