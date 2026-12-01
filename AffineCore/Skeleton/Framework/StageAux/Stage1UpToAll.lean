/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.PlantBridge

public import AffineCore.Skeleton.Statement.StageAnalysis.Induction
import AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis
import AffineCore.Skeleton.Framework.StageAux.Stage1UpTo
import AffineCore.Skeleton.Framework.StageAux.Stage1UpToB
import AffineCore.Skeleton.Framework.StageAux.Stage1UpToE
import AffineCore.Skeleton.Framework.StageAux.Stage1UpToBN
public import AffineCore.Skeleton.Framework.StageAux.Stage1Closed
import AffineCore.Skeleton.Framework.StageAux.Stage1RowsA
import AffineCore.Skeleton.Framework.StageAux.Stage1RowsC
import AffineCore.Skeleton.Framework.StageAux.Stage1RowsL
import AffineCore.Skeleton.Framework.StageAux.Stage2Letters
import AffineCore.Skeleton.Framework.StageAux.BaseCaseLetters
import AffineCore.Skeleton.Framework.StageAux.Stage1GainFloor
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The base case of Lemma S

We prove `InductionBase`, the base of the induction of Lemma S (`inductionBase_of_slots`): in
standing, the setup of stage `0` has no default branch, `hypH` holds at stage `2`, and the facts of
Lemma S hold up to `tIn 2`. `lemmaSFactsUpTo_two_of` collects the clauses proved in the
`Stage1UpTo*` modules under the letter facts `LetterFacts`, and `stage1Terminal_ofLetters` gives the
terminal facts of the first stage with the hypothesis constants of the letters.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1UpToAll

/-- The inequalities that the clauses up to `tIn 2` use: the log gain windows contain the
first-stage ranges, `COmHat`, `zeta2Lo`, `CTheta` and `cSig` fit the first-stage values, and `A0` is
small against `N1^β` (with its square and cube versions). -/
structure LetterFacts (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) : Prop where
  /-- The all-time gain lower edge GallLo is at most one. -/
  GallLo_le : W.GallLo ≤ 1
  /-- The all-time gain upper edge covers 2 + Λ₁⁻¹. -/
  GallHi_ge : 2 + P.Lambda1⁻¹ ≤ W.GallHi
  /-- The landing gain lower edge covers 1 + log 2. -/
  Glo_le : W.Glo ≤ 1 + Real.log 2
  /-- The landing gain upper edge covers 2 + 1/Λ₁. -/
  Ghi_ge : 2 + 1 / P.Lambda1 ≤ W.Ghi
  /-- The first-stage steering coefficient cv1 fits the vorticity window COmHat. -/
  cv1_le : P.cv1 ≤ W.COmHat
  /-- The normalized vorticity cap COmHat is at least one. -/
  one_le_COmHat : 1 ≤ W.COmHat
  /-- The vertical covector floor is at most sqrt(1-zPlus²). -/
  zeta2Lo_le : W.zeta2Lo ≤ Real.sqrt (1 - P.zPlus ^ 2)
  /-- The temperature cap CTheta covers exp(Ghi+ε). -/
  CTheta_ge : Real.exp (W.Ghi + ε) ≤ W.CTheta
  /-- The lower gradient-scale constant cSig is at most exp(1+log 2). -/
  cSig_le : W.cSig ≤ Real.exp (1 + Real.log 2)
  /-- The datum gradient A₀ is at most ε times the first landing scale exp(1+log 2) N₁^β. -/
  A0_anchor : P.A0 ≤ ε * (Real.exp (1 + Real.log 2) * N1 ^ beta)
  /-- The datum gradient A₀ is at most ε² times the first landing scale exp(1+log 2) N₁^β. -/
  A0_sep : P.A0 ≤ ε ^ 2 * (Real.exp (1 + Real.log 2) * N1 ^ beta)
  /-- The cubed datum amplitude A₀³ fits the first landing scale exp(1+log 2) N₁^β. -/
  A0_cube : P.A0 ^ 3 ≤ Real.exp (1 + Real.log 2) * N1 ^ beta
  /-- The first-stage gradient exp(2+1/Λ₁) N₁^β plus A₀ fits CSig*N₁^β. -/
  A0_top : Real.exp (2 + 1 / P.Lambda1) * N1 ^ beta + P.A0 ≤ W.CSig * N1 ^ beta

/-- In standing, the letter facts hold. -/
private theorem letterFacts_of_standing (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (ε εs N1 : ℝ) (k : ℕ → ℕ) (st : Stage1Closed.Standing W L P ε εs N1 k) :
    LetterFacts W P ε N1 := by
  have hW := st.hW
  have hP := st.hP
  have hPW := st.hPW
  have gH := st.growthHyps
  have hvbar : 3 / 2 < W.vbar := hW.vbar_gt
  have hGhi : 1 + W.vbar < W.Ghi := hW.Ghi_gt
  have hH2 : 1 ≤ P.H2 := hP.one_le_H2
  have hcLam : W.vbar < P.cLam := hPW.vbar_lt_cLam
  have hΛ3 : 3 ≤ P.Lambda1 := by
    have h := hPW.Lambda1_ge
    nlinarith
  have hΛpos : 0 < P.Lambda1 := by linarith
  have hinv : 1 / P.Lambda1 ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h4 : 2 + 1 / P.Lambda1 ≤ W.Ghi := by linarith
  have hI0 := Stage1GainFloor.I0_pos_le
  have h3 : W.Glo ≤ 1 + Real.log 2 := by have := hW.Glo_lt; linarith
  have hcv : W.vbar < W.cv := lt_of_le_of_lt (le_max_left _ _) hPW.cv_gt
  have hCO : W.cv < W.COmHat := lt_of_le_of_lt (le_max_left _ _) hPW.COmHat_gt
  have h6 : 1 ≤ W.COmHat := by linarith
  have hsin : 0 < Real.sin P.sStar := gH.sin_pos
  have hz0 : 0 ≤ P.zPlus := by
    unfold DesignParams.zPlus
    exact mul_nonneg (mul_nonneg (mul_nonneg hP.cLam_pos.le hΛpos.le)
        (zero_le_one.trans hH2)) hsin.le
  have hz4 : P.zPlus ≤ 1 / 4 := hPW.zPlus_le
  have h7 : W.zeta2Lo ≤ Real.sqrt (1 - P.zPlus ^ 2) := by
    have hsq : Real.sqrt (((15 : ℝ) / 16) ^ 2) ≤ Real.sqrt (1 - P.zPlus ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_sq (by norm_num)] at hsq
    exact hW.zeta2Lo_lt.le.trans hsq
  have hε4 : ε ≤ 1 / 4 := st.hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h8 : Real.exp (W.Ghi + ε) ≤ W.CTheta := by
    have hexpε : Real.exp ε ≤ 1 / (1 - ε) :=
      Real.exp_bound_div_one_sub_of_interval st.hε.le (by linarith)
    have h43 : 1 / (1 - ε) ≤ 4 / 3 := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 4)
          (by linarith : (3 : ℝ) / 4 ≤ 1 - ε)
      norm_num at h ⊢
      linarith
    have hpos : 0 < Real.exp W.Ghi := Real.exp_pos _
    rw [Real.exp_add]
    calc Real.exp W.Ghi * Real.exp ε ≤ Real.exp W.Ghi * (4 / 3) := by gcongr; linarith
      _ ≤ (1 + W.COmHat) * Real.exp W.Ghi := by nlinarith
      _ ≤ W.CTheta := hW.CTheta_gt.le
  have h9 : W.cSig ≤ Real.exp (1 + Real.log 2) := by
    unfold StageWindows.cSig
    exact Real.exp_le_exp.2 h3
  have hclk : SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma (1 - 1) := by
    refine ⟨Bridge.readout_sigma_zero W P N1 k, fun j hj hj0 ↦ absurd hj0 (by omega)⟩
  have hS7 := st.hSF.S7 hclk
  have hA0 : P.A0 ≤ εs ^ 2 * (W.cSig * N1 ^ beta) := hS7.A0_le_clock1 le_rfl
  have hA0c : P.A0 ^ 3 ≤ W.cSig * N1 ^ beta := hS7.A0_cube_le_clock1 le_rfl
  have hNβ : 0 ≤ N1 ^ beta := Real.rpow_nonneg (zero_le_one.trans gH.one_lt_N1.le) _
  have hεs0 : 0 ≤ εs := st.hεs.le
  have hεsε : εs ≤ ε := st.hSE.epss_le_eps
  have hcSig0 : 0 ≤ W.cSig := (Real.exp_pos _).le
  have hcN : W.cSig * N1 ^ beta ≤ Real.exp (1 + Real.log 2) * N1 ^ beta :=
    mul_le_mul_of_nonneg_right h9 hNβ
  have hcN0 : 0 ≤ W.cSig * N1 ^ beta := mul_nonneg hcSig0 hNβ
  have h10 : P.A0 ≤ ε * (Real.exp (1 + Real.log 2) * N1 ^ beta) := by
    have : εs ^ 2 ≤ ε := by nlinarith
    calc P.A0 ≤ εs ^ 2 * (W.cSig * N1 ^ beta) := hA0
      _ ≤ ε * (W.cSig * N1 ^ beta) := mul_le_mul_of_nonneg_right this hcN0
      _ ≤ ε * (Real.exp (1 + Real.log 2) * N1 ^ beta) := mul_le_mul_of_nonneg_left hcN st.hε.le
  have h11 : P.A0 ≤ ε ^ 2 * (Real.exp (1 + Real.log 2) * N1 ^ beta) := by
    have : εs ^ 2 ≤ ε ^ 2 := by nlinarith
    calc P.A0 ≤ εs ^ 2 * (W.cSig * N1 ^ beta) := hA0
      _ ≤ ε ^ 2 * (W.cSig * N1 ^ beta) := mul_le_mul_of_nonneg_right this hcN0
      _ ≤ ε ^ 2 * (Real.exp (1 + Real.log 2) * N1 ^ beta) :=
        mul_le_mul_of_nonneg_left hcN (sq_nonneg _)
  have h12 : P.A0 ^ 3 ≤ Real.exp (1 + Real.log 2) * N1 ^ beta := hA0c.trans hcN
  have h13 : Real.exp (2 + 1 / P.Lambda1) * N1 ^ beta + P.A0 ≤ W.CSig * N1 ^ beta := by
    have he1 : Real.exp (2 + 1 / P.Lambda1) ≤ Real.exp W.Ghi := Real.exp_le_exp.2 h4
    have he2 : W.cSig ≤ Real.exp W.Ghi := by
      unfold StageWindows.cSig
      exact Real.exp_le_exp.2 (by linarith [hI0.2, Real.log_two_lt_d9])
    have hA0' : P.A0 ≤ (1 / 4) * (Real.exp W.Ghi * N1 ^ beta) := by
      have : εs ^ 2 ≤ 1 / 4 := by nlinarith
      calc P.A0 ≤ εs ^ 2 * (W.cSig * N1 ^ beta) := hA0
        _ ≤ (1 / 4) * (W.cSig * N1 ^ beta) := mul_le_mul_of_nonneg_right this hcN0
        _ ≤ (1 / 4) * (Real.exp W.Ghi * N1 ^ beta) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he2 hNβ) (by norm_num)
    have hzH : 3 / 2 < W.zetaHi := hW.zetaHi_gt
    have hpos : 0 ≤ Real.exp W.Ghi * N1 ^ beta := mul_nonneg (Real.exp_pos _).le hNβ
    unfold StageWindows.CSig
    calc Real.exp (2 + 1 / P.Lambda1) * N1 ^ beta + P.A0
        ≤ Real.exp W.Ghi * N1 ^ beta + (1 / 4) * (Real.exp W.Ghi * N1 ^ beta) := by
          gcongr
      _ = (5 / 4) * (Real.exp W.Ghi * N1 ^ beta) := by ring
      _ ≤ W.zetaHi * (Real.exp W.Ghi * N1 ^ beta) := mul_le_mul_of_nonneg_right (by linarith) hpos
      _ = W.zetaHi * Real.exp W.Ghi * N1 ^ beta := by ring
  exact {
    GallLo_le := hW.GallLo_lt.le
    GallHi_ge := by rw [← one_div]; exact h4.trans hW.GallHi_ge
    Glo_le := h3
    Ghi_ge := h4
    cv1_le := (lt_of_le_of_lt (le_max_right _ _) hPW.COmHat_gt).le
    one_le_COmHat := h6
    zeta2Lo_le := h7
    CTheta_ge := h8
    cSig_le := h9
    A0_anchor := h10
    A0_sep := h11
    A0_cube := h12
    A0_top := h13 }

/-- In standing, with the conclusions of the first stage, the angle window, the letter facts and the
loop equations up to `tIn 2`, the facts of Lemma S hold up to `tIn 2`. -/
private theorem lemmaSFactsUpTo_two_of (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (ε εs N1 : ℝ) (k : ℕ → ℕ) (st : Stage1Closed.Standing W L P ε εs N1 k)
    (hidx0 : ∀ t, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t →
      t < Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 →
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (hidx1 : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1)
    {D : Protocol.StageSetup.StageRunData 0}
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ l ∈ Icc 0 (Protocol.Readout.stageSetup
      (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax,
      ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).psi ∈
        Icc (P.sStar - 1) (P.sStar + 1))
    (hLF : LetterFacts W P ε N1)
    (hloop : StageAnalysis.LoopEquationsUpTo P N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn 2)) :
    StageAnalysis.ReadoutFactsUpTo W P ε N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn 2) := by
  have gH := st.growthHyps
  have sH := st.steerHyps
  have hP := st.hP
  have hN1 : 1 ≤ N1 := gH.one_lt_N1.le
  have hN1pos : 0 < N1 := one_pos.trans_le hN1
  have hL1 : 1 ≤ logGain P N1 k 1 := gH.one_le_L
  have hε0 : 0 ≤ ε := st.hε.le
  obtain ⟨-, -, hT1, hT0, hT2, hTA, hTO, hTB, _⟩ := Stage1UpToB.reading_facts W P N1 k hidx0
  obtain ⟨htin_ta, hta_t1, ht1_tb, hΓeq⟩ := BaseCase.firstStage_times W P N1 k hP hC
  have hidx0' : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0 := by grind
  have hlam : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∈
      Icc 0 (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax :=
    ⟨hC.lam_mem.1.le, hC.lam_mem.2⟩
  have hboxT : ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi ∈
        Icc (P.sStar - 1) (P.sStar + 1) := by
    intro t ht
    rw [hC.traj_eq]
    exact hbox _ hlam t ht
  obtain ⟨etIn, etA, etOne, etB, -, -, -⟩ :=
    Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) 0
  have hidxS : ∀ t ∈ Ico ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0 := by grind
  have hidxA : ∀ t ∈ Ico ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0 := by grind
  have h410 : StageAnalysis.FirstStageKick P N1 k (Protocol.readout W P N1 k) :=
    Stage1Rows.firstStageKick_readout W st.hW P hP st.hPW N1 hN1 k D hC (hbox _ hlam) hidxS hidx1
  have h411 : StageAnalysis.FirstKickChoice W P N1 k (Protocol.readout W P N1 k) :=
    Stage1RowsL.firstKickChoice_of_conclusions W st.hW P hP st.hPW N1 hN1 k D hC hbox hidxA hidx1
  have h47 : StageAnalysis.FirstStageGrowth P N1 k (Protocol.readout W P N1 k) :=
    Stage1RowsA.firstStageGrowth_of_growthHyps gH (fun t ht ↦
      hidx0' t ⟨ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩)
  have h46 := Stage1RowsA.firstStageFrame_before_landing gH hC hidx0' hidx1
  have h48 := (Stage1RowsA.firstStageSteer_of_conclusions gH sH hP hC hbox hidx0' hidx1).2.1
  have h412f := Stage1RowsC.firstStageMasses_of_conclusions W P hP st.hPW N1 hN1 k D hC
      hboxT hidx0 hidx1
  have htimes : (Protocol.readout W P N1 k).tIn 1 < (Protocol.readout W P N1 k).tA 1 ∧
      (Protocol.readout W P N1 k).tA 1 < (Protocol.readout W P N1 k).tOne 1 ∧
      (Protocol.readout W P N1 k).tOne 1 < (Protocol.readout W P N1 k).tB 1 ∧
      (Protocol.readout W P N1 k).tB 1 = (Protocol.readout W P N1 k).tIn 2 := by grind
  have hGhi' : 2 + P.Lambda1⁻¹ ≤ W.Ghi := by rw [← one_div]; exact hLF.Ghi_ge
  have hσ0 : 0 < (Protocol.readout W P N1 k).sigma 0 := by
    rw [Bridge.readout_sigma_zero]
    unfold DesignParams.sigma0
    exact Real.sqrt_pos.2 gH.A0_pos
  have hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k 1 := by
    rw [ReadoutDict.readout_Gam_succ W P N1 k 0, hΓeq]
    exact mul_pos (by unfold DesignParams.sigma0; exact Real.sqrt_pos.2 gH.A0_pos) gH.sin_pos
  exact {
    a := Stage1UpToB.a_upTo_two_of_conclusions W P N1 k hP hN1pos.ne' hidx0 hC h47
    c := Stage1UpTo.c_upTo_two_of_conclusions W P ε N1 k D st.hW hP st.hPW hε0 hN1
        hL1 hC hidx0 hboxT
      hLF.zeta2Lo_le hLF.Ghi_ge hLF.CTheta_ge
    d := Stage1UpTo.d_upTo_two_of_conclusions W P ε N1 k D st.hW hP st.hPW st.hε hN1
        hL1 hC hidx1 hboxT
      hLF.A0_anchor hLF.A0_sep hLF.A0_cube hLF.A0_top hLF.cSig_le
    e := Stage1UpToE.e_upTo_two_of_conclusions W P ε N1 k D st.hW hP st.hPW hε0 hN1 hC hidx0 hboxT
    f := Stage1UpTo.f_upTo_two_of_conclusions W P N1 k D hP hN1 hC hidx0
    plus := Stage1UpToB.plus_upTo_two_of_items W P ε N1 k _ hP hN1pos hε0 htimes hσ0 h46
        h47 h48 h410 h411
      hLF.GallLo_le hLF.GallHi_ge hLF.Glo_le hGhi' hLF.cv1_le hLF.one_le_COmHat
    junctions := Stage1UpToB.J_upTo_two_of_conclusions W P N1 k hP hN1pos hidx0 hC h46 h47
    H4 := Stage1UpToB.H4_upTo_two_of_items W P ε N1 k _ hP hN1pos hε0
        (lt_of_lt_of_le one_pos hL1) htimes
      hσ0 hΓ h46 h47 h412f
    witness := Stage1UpTo.W_upTo_two W P ε N1 k _
    ramp := Stage1UpTo.ramp_upTo_two_of_conclusions W P ε N1 k D hP hε0 hN1 hL1 hC hidx0
    b := Stage1UpToBN.b_upTo_two W P ε N1 k hP htimes hΓ h47
    nodefault := Stage1UpTo.nodefault_upTo_two_of_conclusions W P N1 k D st.hW hP hN1 hL1 hC
    loop := hloop }

/-- In standing, `hypH` holds at stage `2` and the facts of Lemma S hold up to `tIn 2`. -/
private theorem inductionBase_of_standing (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (ε εs N1 : ℝ) (k : ℕ → ℕ) (st : Stage1Closed.Standing W L P ε εs N1 k)
    (hidx0 : ∀ t, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t →
      t < Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 →
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (hidx1 : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1)
    {D : Protocol.StageSetup.StageRunData 0}
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ l ∈ Icc 0 (Protocol.Readout.stageSetup
      (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax,
      ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).psi ∈
        Icc (P.sStar - 1) (P.sStar + 1))
    (hLF : LetterFacts W P ε N1)
    (hTerm : BaseCase.FirstStageTerminal P N1 (StageAnalysis.HypConsts.ofLetters W L P εs)
      (Protocol.protocolData W.CS P N1 k))
    (hloop : StageAnalysis.LoopEquationsUpTo P N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn 2)) :
    StageAnalysis.hypH W L P ε εs N1 k (Protocol.readout W P N1 k) 2 ∧
      StageAnalysis.ReadoutFactsUpTo W P ε N1 k (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tIn 2) :=
  ⟨BaseCaseLetters.hypH_two W L P ε εs N1 k st.hW st.hL st.hP st.hεs.le hidx0 hidx1 hC hTerm,
    lemmaSFactsUpTo_two_of W L P ε εs N1 k st hidx0 hidx1 hC hbox hLF hloop⟩

/-- The terminal facts of the first stage persist when the gain and clock windows widen and the
separation and landing tolerance grow. -/
private theorem stage1Terminal_mono {P : DesignParams} {N1 : ℝ} {C C' : StageAnalysis.HypConsts}
    {pd : Protocol.ProtocolData} (h : BaseCase.FirstStageTerminal P N1 C pd)
    (hgLo : C'.gainLo ≤ C.gainLo) (hgHi : C.gainHi ≤ C'.gainHi) (hcLo : C'.clockLo ≤ C.clockLo)
    (hcHi : C.clockHi ≤ C'.clockHi) (hsep : C.sigmaSep ≤ C'.sigmaSep)
    (haTol : C.aTolLand ≤ C'.aTolLand)
    (hN : 0 ≤ N1) : BaseCase.FirstStageTerminal P N1 C' pd where
  ta_ge := h.ta_ge
  rigid := h.rigid
  psi_tb := h.psi_tb
  det_tb := h.det_tb
  normM_tb := h.normM_tb
  normMinv_tb := h.normMinv_tb
  Theta_tb := h.Theta_tb
  gain_tb := by
    have hr : 0 ≤ N1 ^ (-(7 : ℝ) / 8) := Real.rpow_nonneg hN _
    exact ⟨(mul_le_mul_of_nonneg_right hgLo hr).trans h.gain_tb.1,
      h.gain_tb.2.trans (mul_le_mul_of_nonneg_right hgHi hr)⟩
  sigma_pos := h.sigma_pos
  clock := by
    have hr : 0 ≤ N1 ^ beta := Real.rpow_nonneg hN _
    exact ⟨(mul_le_mul_of_nonneg_right hcLo hr).trans h.clock.1,
      h.clock.2.trans (mul_le_mul_of_nonneg_right hcHi hr)⟩
  sep := ⟨h.sep.1.trans (mul_le_mul_of_nonneg_right hsep h.sigma_pos.le), h.sep.2⟩
  Aratio := ⟨by linarith [h.Aratio.1], h.Aratio.2⟩

/-- In standing, the terminal facts of the first stage hold with `HypConsts.ofLetters`, given
`εs ≤ kClock`. -/
private theorem stage1Terminal_ofLetters (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (st : Stage1Closed.Standing W L P ε εs N1 k)
    {D : Protocol.StageSetup.StageRunData 0}
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D)
    (hboxT : ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi ∈
        Icc (P.sStar - 1) (P.sStar + 1))
    (hk : εs ≤ L.kClock) :
    BaseCase.FirstStageTerminal P N1 (StageAnalysis.HypConsts.ofLetters W L P εs)
      (Protocol.protocolData W.CS P N1 k) := by
  have hT := Stage2Letters.firstStageTerminal_of_standing st hC hboxT
  have gH := st.growthHyps
  have hI0 := Stage1GainFloor.I0_pos_le
  have hvbar : 3 / 2 < W.vbar := st.hW.vbar_gt
  have hΛ3 : 3 ≤ P.Lambda1 := by
    have h := st.hPW.Lambda1_ge
    have := st.hPW.vbar_lt_cLam
    have := st.hP.one_le_H2
    nlinarith
  have hinv : 1 / P.Lambda1 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hkG : 0 ≤ L.kGain * εs := mul_nonneg st.hL.kGain_pos.le st.hεs.le
  refine stage1Terminal_mono hT ?_ ?_ le_rfl le_rfl le_rfl ?_ (zero_le_one.trans gH.one_lt_N1.le)
  · change Real.exp (1 + I0 - L.kGain * εs) ≤ Real.exp (1 + Real.log 2)
    exact Real.exp_le_exp.2 (by linarith [hI0.2])
  · change Real.exp (2 + 1 / P.Lambda1) ≤ Real.exp (1 + W.vbar + L.kGain * εs)
    exact Real.exp_le_exp.2 (by linarith)
  · change εs ^ 2 ≤ L.kClock * εs
    nlinarith [st.hεs.le]

/-- The base case `InductionBase` of Lemma S from the slots of the first stage and the loop
equations up to `tIn 2`. -/
theorem inductionBase_of_slots (hCslot : Stage1Closed.ConclusionsSlot)
    (hk : ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs : ℝ),
      L.Valid → L.Dominates W P → StageAnalysis.SmallEnough W L P ε εs → εs ≤ L.kClock)
    (hloopSlot : ∀ (W : StageWindows) (L : StageAnalysis.StageLetters)
        (P : DesignParams) (ε εs N1 : ℝ)
      (k : ℕ → ℕ), Stage1Closed.Standing W L P ε εs N1 k →
      StageAnalysis.LoopEquationsUpTo P N1 k (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tIn 2)) :
    StageAnalysis.InductionBase := by
  intro W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE _hML hkk hSF
  have st : Stage1Closed.Standing W L P ε εs N1 k :=
    { hW := hW, hL := hL, hD := hD, hP := hP, hPW := hPW, hε := hε, hε' := hε',
       hεs := hεs, hSE := hSE,
      hk := hkk, hSF := hSF }
  obtain ⟨⟨D, hC⟩, hbox, h23⟩ := hCslot W L P ε εs N1 k st
  have gH := st.growthHyps
  have hidx1 := Stage1Closed.hidxB_of_local gH h23
  have hidx0 : ∀ t, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t →
      t < Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 →
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0 := by
    intro t h1 h2
    exact Stage1Closed.stageIndexChain _ 0 t (fun i hi ↦ by rw [Nat.le_zero.mp hi]) h1
      (by rw [Protocol.tIn_succ]; exact h2)
  have hlam : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∈
      Icc 0 (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax :=
    ⟨hC.lam_mem.1.le, hC.lam_mem.2⟩
  have hboxT : ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi ∈
        Icc (P.sStar - 1) (P.sStar + 1) := by
    intro t ht
    rw [hC.traj_eq]
    exact hbox _ hlam t ht
  exact ⟨hC.noDefault, inductionBase_of_standing W L P ε εs N1 k st hidx0 hidx1 hC hbox
      (letterFacts_of_standing W L P ε εs N1 k st)
    (stage1Terminal_ofLetters W L P ε εs N1 k st hC hboxT (hk W L P ε εs hL hD hSE))
      (hloopSlot W L P ε εs N1 k st)⟩

end Stage1UpToAll
end StageAux
end Skeleton
end AffineCore
