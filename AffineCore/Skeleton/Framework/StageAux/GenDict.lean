/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.GenSlots
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Schedule facts in pre-standing

We read the schedule facts of the protocol under the pre-standing assumptions of a generic stage:
the clock law, `SchedFacts` up to stage `n`, nonnegative horizon, ordered stage times, positive
scales and `Λ ≥ 2`. These prove the slots `GenDictSlot` (`genDictSlot_of`) and `GenSchedSlot`
(`genSchedSlot_of_pre`).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenDict

/-- A time of positive stage index is after the start time of the protocol. -/
private theorem tin_le_of_stageIndex_pos (pd : Protocol.ProtocolData) {t : ℝ} {n : ℕ}
    (h : Protocol.Readout.stageIndex pd t = n) (hn : 1 ≤ n) : pd.H0.tin ≤ t := by
  by_contra hlt
  push Not at hlt
  have hset : {m : ℕ | ∀ i ≤ m, Protocol.tIn pd.pr pd.th pd.schedule pd.H0 i ≤ t} = ∅ := by
    ext m
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
    refine ⟨0, Nat.zero_le m, ?_⟩
    rw [← Protocol.readout_tIn_eq, Protocol.tIn_zero]
    exact not_le.2 hlt
  have : Protocol.Readout.stageIndex pd t = 0 := by
    unfold Protocol.Readout.stageIndex Protocol.stageIndex
    rw [hset, csSup_empty]
    rfl
  omega

/-- In pre-standing the clock law holds at stage `n`. -/
private theorem clockLaw_of_pre {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma n := by
  have hHH := s.hH.1
  refine ⟨hHH.sigma_zero, fun j hj1 hjn ↦ ⟨hHH.sigma_pos j (by omega), ?_, ?_⟩⟩
  · exact (hHH.clock_all j hj1 (by omega)).1
  · exact (hHH.clock_all j hj1 (by omega)).2

/-- In pre-standing the schedule facts hold at stage `n`. -/
theorem schedFacts_of_pre {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    Leaves.SchedFacts P N1 k (Protocol.readout W P N1 k) n := by
  have hn2 : 2 ≤ n + 1 := by have := s.hn; omega
  have hclk : SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma (n + 1 - 1) := by
    rw [Nat.add_sub_cancel]; exact clockLaw_of_pre s
  have hS3 := ScheduleFacts.S3 s.hschedF hclk
  have hS5 := ScheduleFacts.S5 s.hschedF hclk
  have hσ : 0 < (Protocol.readout W P N1 k).sigma n := s.hH.1.sigma_pos n (Nat.lt_succ_self n)
  have hL : 0 < logGain P N1 k (n + 1) := SchedS5.L_pos hS5 (by omega) le_rfl
  have hs0 : 0 < (Protocol.readout W P N1 k).sTilt P N1 k (n + 1) := SchedS3.s_pos hS3 hn2 le_rfl
  have hsε : (Protocol.readout W P N1 k).sTilt P N1 k (n + 1) ≤ εs := SchedS3.s_le hS3 hn2 le_rfl
  have hspi : (Protocol.readout W P N1 k).sTilt P N1 k (n + 1) < Real.pi / 2 := by
    have := s.hsmall.epss_le_half
    linarith [Real.pi_gt_three]
  have hsin : 0 < Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k (n + 1)) :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hLam : SkeletonReadout.Lam P N1 k (n + 1) = logGain P N1 k (n + 1) := by
    change steerRate P (n + 1) (logGain P N1 k (n + 1)) = _
    exact ScheduleAux.steerRate_eq P (n + 1) hn2 _
  refine ⟨hL, hs0, hspi, ?_, by rw [hLam]; exact hL, ?_⟩
  · change 0 < stageRate P (n + 1) (logGain P N1 k (n + 1))
        ((Protocol.readout W P N1 k).sigma (n + 1 - 2))
        ((Protocol.readout W P N1 k).sigma (n + 1 - 1))
    unfold stageRate
    rw [Nat.add_sub_cancel]
    exact mul_pos hσ hsin
  · change 0 < steerRange P (n + 1) (logGain P N1 k (n + 1))
        ((Protocol.readout W P N1 k).sigma (n + 1 - 2))
        ((Protocol.readout W P N1 k).sigma (n + 1 - 1))
    unfold steerRange
    rw [ite_eq_right (by omega)]
    have := s.hPW.vbar_lt_cLam
    have := s.hW.vbar_gt
    have hcLam : 0 < P.cLam := by linarith
    exact mul_pos (mul_pos hcLam hL) hsin

/-- In pre-standing the schedule facts hold at every stage `m ≤ n`. -/
private theorem schedFacts_of_pre_le {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenPreStanding W L P ε εs N1 k n) {m : ℕ}
    (hm : m ≤ n) : Leaves.SchedFacts P N1 k (Protocol.readout W P N1 k) m := by
  have hclkn := clockLaw_of_pre s
  have hclk : SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma (m + 1 - 1) := by
    rw [Nat.add_sub_cancel]
    exact ⟨hclkn.1, fun j hj1 hjm ↦ hclkn.2 j hj1 (hjm.trans hm)⟩
  have hS3 := ScheduleFacts.S3 s.hschedF hclk
  have hS5 := ScheduleFacts.S5 s.hschedF hclk
  have hL : 0 < logGain P N1 k (m + 1) := SchedS5.L_pos hS5 (by omega) le_rfl
  have hcLam : 0 < P.cLam := by linarith [s.hPW.vbar_lt_cLam, s.hW.vbar_gt]
  rcases Nat.eq_zero_or_pos m with h0 | hmpos
  · subst h0
    have hsin : 0 < Real.sin P.sStar :=
      Real.sin_pos_of_pos_of_lt_pi s.hP.sStar_pos
        (s.hP.sStar_lt_one.trans (by linarith [Real.pi_gt_three]))
    have hσ0 : 0 < (Protocol.readout W P N1 k).sigma 0 := s.hH.1.sigma_pos 0 (by omega)
    have hs : (Protocol.readout W P N1 k).sTilt P N1 k (0 + 1) = P.sStar := by rfl
    refine ⟨hL, by rw [hs]; exact s.hP.sStar_pos,
      by rw [hs]; exact s.hP.sStar_lt_one.trans_le (by linarith [Real.pi_gt_three]), ?_, ?_, ?_⟩
    · change 0 < stageRate P (0 + 1) (logGain P N1 k (0 + 1))
          ((Protocol.readout W P N1 k).sigma (0 + 1 - 2))
          ((Protocol.readout W P N1 k).sigma (0 + 1 - 1))
      unfold stageRate stageTilt
      rw [ite_eq_left (by omega)]
      exact mul_pos hσ0 hsin
    · change 0 < steerRate P (0 + 1) (logGain P N1 k (0 + 1))
      unfold steerRate; rw [ite_eq_left (by omega)]; exact s.hP.Lambda1_pos
    · change 0 < steerRange P (0 + 1) (logGain P N1 k (0 + 1))
          ((Protocol.readout W P N1 k).sigma (0 + 1 - 2))
          ((Protocol.readout W P N1 k).sigma (0 + 1 - 1))
      unfold steerRange; rw [ite_eq_left (by omega)]
      exact mul_pos (mul_pos hcLam s.hP.Lambda1_pos) hsin
  · have hm2 : 2 ≤ m + 1 := by omega
    have hσ : 0 < (Protocol.readout W P N1 k).sigma m := s.hH.1.sigma_pos m (by omega)
    have hs0 : 0 < (Protocol.readout W P N1 k).sTilt P N1 k (m + 1) := SchedS3.s_pos hS3 hm2 le_rfl
    have hsε : (Protocol.readout W P N1 k).sTilt P N1 k (m + 1) ≤ εs := SchedS3.s_le hS3 hm2 le_rfl
    have hspi : (Protocol.readout W P N1 k).sTilt P N1 k (m + 1) < Real.pi / 2 := by
      have := s.hsmall.epss_le_half
      linarith [Real.pi_gt_three]
    have hsin : 0 < Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k (m + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
    have hLam : SkeletonReadout.Lam P N1 k (m + 1) = logGain P N1 k (m + 1) := by
      change steerRate P (m + 1) (logGain P N1 k (m + 1)) = _
      exact ScheduleAux.steerRate_eq P (m + 1) hm2 _
    refine ⟨hL, hs0, hspi, ?_, by rw [hLam]; exact hL, ?_⟩
    · change 0 < stageRate P (m + 1) (logGain P N1 k (m + 1))
          ((Protocol.readout W P N1 k).sigma (m + 1 - 2))
          ((Protocol.readout W P N1 k).sigma (m + 1 - 1))
      unfold stageRate
      rw [Nat.add_sub_cancel]
      exact mul_pos hσ hsin
    · change 0 < steerRange P (m + 1) (logGain P N1 k (m + 1))
          ((Protocol.readout W P N1 k).sigma (m + 1 - 2))
          ((Protocol.readout W P N1 k).sigma (m + 1 - 1))
      unfold steerRange
      rw [ite_eq_right (by omega)]
      exact mul_pos (mul_pos hcLam hL) hsin

/-- In pre-standing the horizon of stage `n` is nonnegative. -/
private theorem horizon_nonneg_of_pre {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).horizon := by
  rw [ReadoutDict.inputs_eq_scheduleOf]
  unfold Protocol.scheduleOf
  dsimp only
  rw [ite_eq_right (by have := s.hn; omega)]
  exact div_nonneg (by linarith [s.hW.CS_gt]) (s.hH.1.sigma_pos (n - 1) (by omega)).le

/-- In pre-standing the times of stage `n` are ordered `tIn ≤ tA ≤ tOne ≤ tB`. -/
private theorem times_order_of_pre {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤
      Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) n ∧
      Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) n ≤
        Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n ∧
      Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n ≤
        Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := by
  have hsch := schedFacts_of_pre s
  have hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam := by
    rw [← ReadoutDict.readout_Gam_succ]; exact hsch.Gam_pos
  have hΛ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam := by
    rw [← ReadoutDict.readout_Lam_succ]; exact hsch.Lam_pos
  refine Bridge.tIn_le_tB (Protocol.protocolData W.CS P N1 k) n (horizon_nonneg_of_pre s) ?_ ?_
  · rw [ReadoutDict.inputs_blendLen]; positivity
  · rw [ReadoutDict.inputs_steerLen]
    have : 0 < 1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam := by
      positivity
    positivity

/-- In pre-standing the scales of stage `n` are positive, `2 Cvth s ≤ 1` and `Λ ≥ 2`. -/
theorem scales_of_pre {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    (∀ i : ℕ, i ≤ n → 0 < BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) i) ∧
    (∀ i : ℕ, i + 1 ≤ n → 0 < BoxesGeneric.sigAt (Protocol.protocolData W.CS P N1 k) i) ∧
    0 < BoxesGeneric.varpiAt (Protocol.protocolData W.CS P N1 k) n ∧
    0 ≤ BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) n ∧
    2 * W.Cvth * BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) n ≤ 1 ∧
    2 ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam := by
  have hn2 : 2 ≤ n + 1 := by have := s.hn; omega
  have htilt : ∀ i : ℕ, BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) i =
      (Protocol.readout W P N1 k).sTilt P N1 k (i + 1) := fun i ↦
    (ReadoutDict.readout_sTilt_succ W P N1 k i).symm
  have hpos : ∀ i : ℕ, i ≤ n → 0 < BoxesGeneric.tiltScaleAt (Protocol.protocolData W.CS P N1 k) i :=
    fun i hi ↦ by
    rw [htilt]; exact (schedFacts_of_pre_le s hi).sTilt_pos
  have hsch := schedFacts_of_pre s
  have hΛeq : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam =
      SkeletonReadout.Lam P N1 k (n + 1) :=
    (ReadoutDict.readout_Lam_succ W P N1 k n).symm
  have hclk : SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma (n + 1 - 1) := by
    rw [Nat.add_sub_cancel]; exact clockLaw_of_pre s
  have hS3 := ScheduleFacts.S3 s.hschedF hclk
  have hS5 := ScheduleFacts.S5 s.hschedF hclk
  have hS15 := ScheduleFacts.S15 s.hschedF hclk
  refine ⟨hpos, ?_, ?_, (hpos n le_rfl).le, ?_, ?_⟩
  · intro i hi
    change 0 < Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) i
    rw [← Bridge.readout_sigma_succ]
    exact s.hH.1.sigma_pos (i + 1) (by omega)
  · change 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Lam *
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.sAngle
    rw [hΛeq]
    exact mul_pos hsch.Lam_pos (hpos n le_rfl)
  · rw [htilt]
    have hc := SchedS3.cone_s hS3 hn2 le_rfl
    have h1 : εs * P.sStar ≤ 1 := by
      have := s.hsmall.epss_le_half; have := s.hP.sStar_lt_one; have :=
        s.hP.sStar_pos; have := s.hεs
      nlinarith
    exact hc.trans h1
  · rw [hΛeq, show SkeletonReadout.Lam P N1 k (n + 1) = logGain P N1 k (n + 1) from
      ScheduleAux.steerRate_eq P (n + 1) hn2 _]
    have h5 := SchedS5.five_log_le_L hS5 (show 1 ≤ n + 1 by omega) le_rfl
    have hlog := sched_S15.one_le_eps_log hS15 (show 1 ≤ n + 1 by omega) le_rfl
    have hεh := s.hsmall.epss_le_half
    have hε0 := s.hεs
    nlinarith

/-- In pre-standing stage `n` has positive length. -/
private theorem tIn_lt_tB_of_pre {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n <
      Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := by
  have hsch := schedFacts_of_pre s
  have hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam := by
    rw [← ReadoutDict.readout_Gam_succ]; exact hsch.Gam_pos
  have hΛ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam := by
    rw [← ReadoutDict.readout_Lam_succ]; exact hsch.Lam_pos
  have hbl : 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).blendLen /
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam := by
    rw [ReadoutDict.inputs_blendLen]; positivity
  have hst : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).steerLen /
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam := by
    rw [ReadoutDict.inputs_steerLen]
    have : 0 < 1 / (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam := by
      positivity
    positivity
  have hhor : 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).horizon := by
    rw [ReadoutDict.inputs_eq_scheduleOf]
    unfold Protocol.scheduleOf
    dsimp only
    rw [ite_eq_right (by have := s.hn; omega)]
    exact div_nonneg (by linarith [s.hW.CS_gt]) (s.hH.1.sigma_pos (n - 1) (by omega)).le
  obtain ⟨h1, h2, -⟩ := Bridge.tIn_le_tB (Protocol.protocolData W.CS P N1 k) n hhor hbl hst.le
  refine h1.trans_lt (h2.trans_lt ?_)
  rw [(Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n).2.2.1,
      (Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n).2.2.2.1]
  change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th <
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.steerLen /
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam
  have : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.steerLen /
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp.Gam := hst
  linarith

/-- The slot `GenDictSlot`. -/
theorem genDictSlot_of : GenSlots.GenDictSlot := by
  intro W L P ε εs N1 k n s
  have hsch := schedFacts_of_pre s.pre
  have hσ : 0 < (Protocol.readout W P N1 k).sigma n := s.hH.1.sigma_pos n (Nat.lt_succ_self n)
  have hclk0 : SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma (1 - 1) :=
    ⟨s.hH.1.sigma_zero, fun j hj hj0 ↦ absurd hj0 (by omega)⟩
  have hN1 : 1 < N1 := sched_S15.one_lt_N (ScheduleFacts.S15 s.hschedF hclk0) le_rfl le_rfl
  have h0 : 1 ≤ P.N0 := ScheduleAux.one_le_N0 P s.hP.one_le_A0
  have hN : ∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0 := fun j _ ↦
    (one_pos.trans_le (ScheduleAux.one_le_N P N1 h0 hN1.le j)).ne'
  have hΓ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam := by
    rw [← ReadoutDict.readout_Gam_succ]; exact hsch.Gam_pos
  have hΛ : 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Lam := by
    rw [← ReadoutDict.readout_Lam_succ]; exact hsch.Lam_pos
  have hsin : 0 < Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k (n + 1)) :=
    Real.sin_pos_of_pos_of_lt_pi hsch.sTilt_pos (hsch.sTilt_lt.trans (by linarith [Real.pi_pos]))
  have hbl : 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).blendLen /
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n).Gam := by
    rw [ReadoutDict.inputs_blendLen]; positivity
  have hlt := tIn_lt_tB_of_pre s.pre
  have htin : (Protocol.protocolData W.CS P N1 k).H0.tin ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n := by
    have hidx := s.hidx0 (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
      (by rw [Bridge.readout_tIn_succ, Bridge.readout_tB_succ]; exact ⟨le_rfl, hlt⟩)
    exact tin_le_of_stageIndex_pos _ hidx s.hn
  exact ⟨ReadoutAlong.regularInputs_protocolData W s.hP N1 k n hN hΓ.le hΛ.le hbl, htin, hΓ, hΛ,
    mul_pos hsch.logGain_pos hsin, hσ, one_pos.trans_le (ScheduleAux.one_le_N P N1 h0 hN1.le _)⟩

/-- Under the closed standing assumptions the times of stage `n` are ordered. -/
theorem times_order_of_standing {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenClosedStanding W L P ε εs N1 k n) :
    Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤
      Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) n ∧
      Protocol.Readout.tA (Protocol.protocolData W.CS P N1 k) n ≤
        Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n ∧
      Protocol.Readout.tOne (Protocol.protocolData W.CS P N1 k) n ≤
        Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n := times_order_of_pre s.pre

/-- The schedule slot: in pre-standing the schedule facts hold up to `n` and
`tIn n < tIn (n + 1)`. -/
theorem genSchedSlot_of_pre :
    ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ),
      GenSlots.GenPreStanding W L P ε εs N1 k n →
        (∀ m : ℕ, m ≤ n → Leaves.SchedFacts P N1 k (Protocol.readout W P N1 k) m) ∧
          Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n <
            Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) :=
  fun _ _ _ _ _ _ _ _ s ↦ ⟨fun _ hm ↦ schedFacts_of_pre_le s hm, tIn_lt_tB_of_pre s⟩

end GenDict
end StageAux
end Skeleton
end AffineCore
