/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.Stage1Closed
import AffineCore.Skeleton.Framework.StageAux.Stage1Rows
import AffineCore.Skeleton.Framework.StageAux.Stage1RowsC
import AffineCore.Skeleton.Framework.StageAux.Stage1RowsL
public import AffineCore.Skeleton.Framework.StageAux.Stage2Rows
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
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
import Mathlib.Topology.Sheaves.Init

/-!
# Closing the first stage: Proposition 4.12 and Lemma 4.11

We prove the closed forms of Lemma 4.11 for the first stage and of the parts (a) to (g) of
Proposition 4.12, and the growth proposition of the second stage, from the slots `ConclusionsSlot`,
`HoldSlot` (the hold facts of the first-stage rows), `SecondStageSlot` (the inputs of the second
stage) and `HoldMassSlot` (the hold mass of the second growth is at most `(1 + kHoldMass εs) sin s*`
and at most `Ch`), with the stage index from `Stage1Closed.stageIndexChain`.
`firstLandingStatement_of_slots` assembles Proposition 4.12.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1ClosedB

open Protocol Protocol.StageSetup

/-- In standing, the hold facts of the first-stage rows hold. -/
def HoldSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ), Stage1Closed.Standing W L P ε εs N1 k → Stage1RowsC.HoldFacts W P N1 k

/-- In standing, given the conclusions of the first stage and the angle window of its trajectory,
the second stage has its inputs, regular inputs, and its blend ends before the third planting. -/
@[expose] def SecondStageSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ), Stage1Closed.Standing W L P ε εs N1 k →
    ∀ D : Protocol.StageSetup.StageRunData 0,
      Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D →
      (∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi ∈
          Icc (P.sStar - 1) (P.sStar + 1)) →
    Stage2Rows.SecondStageInputs W P N1 k ε ∧
    Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) ∧
    (Protocol.readout W P N1 k).tOne 2 < (Protocol.readout W P N1 k).tIn 3

/-- In standing, given the first-stage conclusions and angle window, the hold mass
`Gam 1 · logGain 2 / (acoef · ustar)` of the second planting is at most `(1 + kHoldMass εs) sin s*`
and at most `Ch`. -/
@[expose] def HoldMassSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ), Stage1Closed.Standing W L P ε εs N1 k →
    ∀ D : Protocol.StageSetup.StageRunData 0,
      Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D →
      (∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi ∈
          Icc (P.sStar - 1) (P.sStar + 1)) →
    (Protocol.readout W P N1 k).Gam P N1 k 1 *
        (logGain P N1 k 2 /
          (Readings.acoef (Protocol.protocolData W.CS P N1 k).pr.eta
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).P
              (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1)
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).x0 1 *
            Readings.ustar (Protocol.protocolData W.CS P N1 k).pr.eta
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).P
              (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1)
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).x0 1)) ≤
      (1 + L.kHoldMass * εs) * Real.sin P.sStar ∧
    (Protocol.readout W P N1 k).Gam P N1 k 1 *
        (logGain P N1 k 2 /
          (Readings.acoef (Protocol.protocolData W.CS P N1 k).pr.eta
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).P
              (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1)
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).x0 1 *
            Readings.ustar (Protocol.protocolData W.CS P N1 k).pr.eta
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).P
              (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1)
              (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).x0 1)) ≤ W.Ch

/-- With `tOne 2 < tIn 3`, the stage index is `1` from the second planting to the end of its
blend. -/
theorem hidx2_of_local {W : StageWindows} {P : DesignParams}
    {N1 : ℝ} {k : ℕ → ℕ} (h : Stage1RowsA.GrowthHyps W P N1 k)
    (h13 : (Protocol.readout W P N1 k).tOne 2 < (Protocol.readout W P N1 k).tIn 3) :
    ∀ t ∈ Icc (Readout.tIn (protocolData W.CS P N1 k) 1) (Readout.tOne
      (protocolData W.CS P N1 k) 1),
      Readout.stageIndex (protocolData W.CS P N1 k) t = 1 := by
  intro t ht
  have e1 : (Protocol.readout W P N1 k).tOne 2 = Readout.tOne (protocolData W.CS P N1 k) 1 :=
    StageAux.Bridge.readout_tOne_succ W P N1 k 1
  have e3 : (Protocol.readout W P N1 k).tIn 3 = Readout.tIn (protocolData W.CS P N1 k) 2 :=
    StageAux.Bridge.readout_tIn_succ W P N1 k 2
  refine Stage1Closed.stageIndexChain _ 1 t (Stage1Closed.chain_one h) ht.1 ?_
  rw [← e3]
  exact ht.2.trans_lt (by rw [← e1]; exact h13)

/-- The stage index is `0` before the end of the first stage. -/
theorem hidx0_of_local (W : StageWindows) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ) :
    ∀ t, Readout.tIn (protocolData W.CS P N1 k) 0 ≤ t →
    t < Readout.tB (protocolData W.CS P N1 k) 0 →
      Readout.stageIndex (protocolData W.CS P N1 k) t = 0 := by
  intro t h1 h2
  have eB : (Protocol.readout W P N1 k).tB 1 = Readout.tB (protocolData W.CS P N1 k) 0 :=
    StageAux.Bridge.readout_tB_succ W P N1 k 0
  refine Stage1Closed.hidx0_of_local W P N1 k t ⟨?_, ?_⟩
  · rw [Stage1Readout.tIn_one_eq]; exact h1
  · rw [eB]; exact h2

/-- From the conclusions of the first stage and the angle window of its runs, the trajectory keeps
`psi` within `1` of `s*` during the steer. -/
private theorem hbox_traj {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {D : StageRunData 0}
    (hC : StageConclusions (protocolData W.CS P N1 k).pr (protocolData W.CS P N1 k).th
      (Readout.stageSetup (protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ l ∈ Icc 0 (Readout.stageSetup (protocolData W.CS P N1 k) 0).inp.lamMax,
      ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).family (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th l t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1)) :
    ∀ t ∈ Icc ((Readout.stageSetup (protocolData W.CS P N1 k) 0).t1 (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th)
        ((Readout.stageSetup (protocolData W.CS P N1 k) 0).tb (protocolData W.CS P N1 k).pr
          (protocolData W.CS P N1 k).th),
      ((Readout.stageSetup (protocolData W.CS P N1 k) 0).traj (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th t).psi ∈ Icc (P.sStar - 1) (P.sStar + 1) := by
  intro t ht
  rw [traj_eq_family hC t]
  exact hbox _ (lam_mem_Icc hC) t ht

/-- In standing, `A0 ≤ ε cSig N1^β`. -/
theorem A0_anchor {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ}
    {k : ℕ → ℕ} (s : Stage1Closed.Standing W L P ε εs N1 k) : P.A0 ≤ ε * (W.cSig * N1 ^ beta) := by
  obtain ⟨hN1, -, -, h7, -⟩ := Stage1Run.schedule_at_one W P εs N1 k s.hSF
  have h := SchedS7.A0_le_clock1 h7 le_rfl
  have hNN : N P N1 1 = N1 := rfl
  rw [hNN] at h
  have hc : 0 ≤ W.cSig * N1 ^ beta :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (one_pos.trans hN1) _).le
  have hεs : εs ^ 2 ≤ ε := by
    have h1 := s.hSE.epss_le_eps
    have h2 := s.hSE.epss_le_one
    nlinarith [s.hεs]
  exact h.trans (mul_le_mul_of_nonneg_right hεs hc)

/-- Lemma 4.11 for the first stage from the conclusions slot. -/
theorem firstKickChoiceStatement_of_slot (hC : Stage1Closed.ConclusionsSlot) :
    StageAnalysis.FirstKickChoiceStatement := by
  intro W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk _hND hSF
  have s : Stage1Closed.Standing W L P ε εs N1 k :=
    ⟨hW, hL, hD, hP, hPW, hε, hε', hεs, hSE, hk, hSF⟩
  obtain ⟨⟨D, hCD⟩, hbox, h23⟩ := hC W L P ε εs N1 k s
  have hG := s.growthHyps
  obtain ⟨htin, -, -, -⟩ := Stage1Run.times0 W P hP N1 k D hCD
  exact Stage1RowsL.firstKickChoice_of_conclusions W hW P hP hPW N1 hG.one_lt_N1.le k D hCD hbox
    (fun t ht ↦ hidx0_of_local W P N1 k t (htin.le.trans ht.1) ht.2)
    (Stage1Closed.hidxB_of_local hG h23)

/-- Proposition 4.12 (b) from the conclusions slot. -/
private theorem firstLandingGradientStatement_of_slot (hC : Stage1Closed.ConclusionsSlot) :
    StageAnalysis.FirstLandingGradientStatement := by
  intro W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk _hND hSF
  have s : Stage1Closed.Standing W L P ε εs N1 k :=
    ⟨hW, hL, hD, hP, hPW, hε, hε', hεs, hSE, hk, hSF⟩
  obtain ⟨⟨D, hCD⟩, hbox, h23⟩ := hC W L P ε εs N1 k s
  have hG := s.growthHyps
  exact Stage1Rows.firstLandingGradient_of_conclusions W hW P hP hPW N1 hG.one_lt_N1.le k D hCD
    (hbox _ (lam_mem_Icc hCD)) (Stage1Closed.hidxB_of_local hG h23)

/-- Proposition 4.12 (e) from the conclusions slot. -/
private theorem firstStageLengthStatement_of_slot (hC : Stage1Closed.ConclusionsSlot) :
    StageAnalysis.FirstStageLengthStatement := by
  intro W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk _hND hSF
  have s : Stage1Closed.Standing W L P ε εs N1 k :=
    ⟨hW, hL, hD, hP, hPW, hε, hε', hεs, hSE, hk, hSF⟩
  obtain ⟨⟨D, hCD⟩, -, -⟩ := hC W L P ε εs N1 k s
  exact Stage1Rows.firstStageLength_of_conclusions W P hP N1 s.growthHyps.one_lt_N1.le k D hCD

/-- Proposition 4.12 (f) from the conclusions slot. -/
private theorem firstStageMassesStatement_of_slot (hC : Stage1Closed.ConclusionsSlot) :
    StageAnalysis.FirstStageMassesStatement := by
  intro W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk _hND hSF
  have s : Stage1Closed.Standing W L P ε εs N1 k :=
    ⟨hW, hL, hD, hP, hPW, hε, hε', hεs, hSE, hk, hSF⟩
  obtain ⟨⟨D, hCD⟩, hbox, h23⟩ := hC W L P ε εs N1 k s
  have hG := s.growthHyps
  exact Stage1RowsC.firstStageMasses_of_conclusions W P hP hPW N1 hG.one_lt_N1.le k D hCD
      (hbox_traj hCD hbox)
    (hidx0_of_local W P N1 k) (Stage1Closed.hidxB_of_local hG h23)

/-- Proposition 4.12 (a) from the conclusions slot and the hold slot. -/
private theorem firstLandingHoldStatement_of_slots (hC : Stage1Closed.ConclusionsSlot)
    (hH : HoldSlot) :
    StageAnalysis.FirstLandingHoldStatement := by
  intro W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk _hND hSF
  have s : Stage1Closed.Standing W L P ε εs N1 k :=
    ⟨hW, hL, hD, hP, hPW, hε, hε', hεs, hSE, hk, hSF⟩
  obtain ⟨⟨D, hCD⟩, hbox, h23⟩ := hC W L P ε εs N1 k s
  have hG := s.growthHyps
  exact Stage1RowsC.firstLandingHold_of_conclusions W P hP hPW N1 hG.one_lt_N1.le k
      hG.one_le_L D hCD
    (hbox_traj hCD hbox) (hidx0_of_local W P N1 k) (Stage1Closed.hidxB_of_local hG h23)
    (hH W L P ε εs N1 k s)

/-- Proposition 4.12 (c) from the conclusions slot and the hold slot. -/
private theorem firstLandingScaleStatement_of_slots (hC : Stage1Closed.ConclusionsSlot)
    (hH : HoldSlot) :
    StageAnalysis.FirstLandingScaleStatement := by
  intro W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk _hND hSF
  have s : Stage1Closed.Standing W L P ε εs N1 k :=
    ⟨hW, hL, hD, hP, hPW, hε, hε', hεs, hSE, hk, hSF⟩
  obtain ⟨⟨D, hCD⟩, hbox, h23⟩ := hC W L P ε εs N1 k s
  have hG := s.growthHyps
  have hε2 : ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / 4 := (hε'.trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith
  exact Stage1RowsC.firstLandingScale_of_conclusions W P hW hP hPW ε hε hε2 N1 hG.one_lt_N1.le
      k hG.one_le_L D
    hCD (hbox_traj hCD hbox) (hidx0_of_local W P N1 k)
      (Stage1Closed.hidxB_of_local hG h23)
    (A0_anchor s) (hH W L P ε εs N1 k s)

/-- The hold slot from the conclusions slot and the second-stage slot. -/
theorem holdSlot_of (hC : Stage1Closed.ConclusionsSlot)
    (h2 : SecondStageSlot) : HoldSlot := by
  intro W L P ε εs N1 k s
  obtain ⟨⟨D, hCD⟩, hbox, _⟩ := hC W L P ε εs N1 k s
  obtain ⟨I, H, h13⟩ := h2 W L P ε εs N1 k s D hCD (hbox_traj hCD hbox)
  have hG := s.growthHyps
  obtain ⟨h1, h2', h3, h4, h5⟩ :=
    Stage2Rows.holdFacts_two W P s.hP s.hPW N1 hG.one_lt_N1.le k hG.one_le_L
    D hCD (hbox_traj hCD hbox) I.cos_sAngle I.acoef_pos I.bcoef_pos.le H I.horizon_nonneg
    (hidx2_of_local hG h13)
  exact ⟨h1, h2', h3, h4, h5⟩

/-- The growth proposition of the second stage from the slots. -/
theorem secondStageGrowthStatement_of_slots (hC : Stage1Closed.ConclusionsSlot)
    (h2 : SecondStageSlot) :
      StageAnalysis.SecondStageGrowthStatement := by
  intro W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk _hND hSF
  have s : Stage1Closed.Standing W L P ε εs N1 k :=
    ⟨hW, hL, hD, hP, hPW, hε, hε', hεs, hSE, hk, hSF⟩
  obtain ⟨⟨D, hCD⟩, hbox, _⟩ := hC W L P ε εs N1 k s
  obtain ⟨I, H, h13⟩ := h2 W L P ε εs N1 k s D hCD (hbox_traj hCD hbox)
  have hG := s.growthHyps
  exact Stage2Rows.secondStageGrowth_of_conclusions W P hP hPW ε N1 hG.one_lt_N1.le k
      hG.one_le_L D hCD
    (hbox_traj hCD hbox) I H (hidx2_of_local hG h13)

/-- Proposition 4.12 (g) from the slots and the hold mass slot. -/
private theorem firstHoldMassStatement_of_slots (hC : Stage1Closed.ConclusionsSlot)
    (h2 : SecondStageSlot) (hm : HoldMassSlot) : StageAnalysis.FirstHoldMassStatement := by
  intro W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk _hND hSF
  have s : Stage1Closed.Standing W L P ε εs N1 k :=
    ⟨hW, hL, hD, hP, hPW, hε, hε', hεs, hSE, hk, hSF⟩
  obtain ⟨⟨D, hCD⟩, hbox, _⟩ := hC W L P ε εs N1 k s
  obtain ⟨I, H, h13⟩ := h2 W L P ε εs N1 k s D hCD (hbox_traj hCD hbox)
  obtain ⟨hm1, hm2⟩ := hm W L P ε εs N1 k s D hCD (hbox_traj hCD hbox)
  have hG := s.growthHyps
  have hE := Stage2Rows.existsData_two W P hP hPW N1 hG.one_lt_N1.le k hG.one_le_L D hCD
      (hbox_traj hCD hbox)
    I.cos_sAngle I.acoef_pos I.bcoef_pos.le
  have hseed : (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.Theta 1 < 0 := by
    rw [Stage2Rows.x0_one_Theta_one]; exact I.seed_neg
  have hu : 0 < Readings.ustar (protocolData W.CS P N1 k).pr.eta
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).P (Readout.tIn (protocolData W.CS P N1 k) 1)
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 := by
    unfold Readings.ustar
    exact Real.sqrt_pos.2 (div_pos I.bcoef_pos I.acoef_pos)
  have htarget : (Readout.stageSetup (protocolData W.CS P N1 k) 1).inp.target =
      Real.exp (logGain P N1 k 2) *
        -(Readout.stageSetup (protocolData W.CS P N1 k) 1).x0.Theta 1 := by
    rw [Stage2Rows.x0_one_Theta_one]; exact I.target_eq
  obtain ⟨hta2, -, -⟩ := Stage2GrowthExists.ta_eq_of_fit hE H hseed (mul_pos I.acoef_pos hu)
    I.logGain_pos htarget I.fit
  have hlen : (Protocol.readout W P N1 k).tA 2 - (Protocol.readout W P N1 k).tB 1 =
      logGain P N1 k 2 /
        (Readings.acoef (protocolData W.CS P N1 k).pr.eta
          (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
            (Readout.tIn (protocolData W.CS P N1 k) 1)
              (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1 *
          Readings.ustar (protocolData W.CS P N1 k).pr.eta
            (Readout.stageSetup (protocolData W.CS P N1 k) 1).P
            (Readout.tIn (protocolData W.CS P N1 k) 1)
              (Readout.stageSetup (protocolData W.CS P N1 k) 1).x0 1) := by
    have htB : (Protocol.readout W P N1 k).tB 1 = Readout.tIn (protocolData W.CS P N1 k) 1 :=
      StageAux.Bridge.readout_tB_succ W P N1 k 0
    have htA : (Protocol.readout W P N1 k).tA 2 = Readout.tA (protocolData W.CS P N1 k) 1 :=
      StageAux.Bridge.readout_tA_succ W P N1 k 1
    rw [htA, htB, show Readout.tA (protocolData W.CS P N1 k) 1 =
      (Readout.stageSetup (protocolData W.CS P N1 k) 1).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th from rfl, hta2, ← Stage2Rows.tin_one_eq]
    ring
  rw [← hlen] at hm1 hm2
  exact Stage2Rows.firstHoldMass_of_conclusions W L P hP hPW εs N1 hG.one_lt_N1.le k
      hG.one_le_L D hCD
    (hbox_traj hCD hbox) I.cos_sAngle I.acoef_pos I.bcoef_pos.le H I.horizon_nonneg
    (hidx2_of_local hG h13) hm1 hm2

/-- Proposition 4.12 from its parts (a) to (g). -/
private theorem firstLandingStatement_of_parts (ha : StageAnalysis.FirstLandingHoldStatement)
    (hb : StageAnalysis.FirstLandingGradientStatement)
    (hc : StageAnalysis.FirstLandingScaleStatement) (hd : StageAnalysis.FirstLandingAngleStatement)
    (he : StageAnalysis.FirstStageLengthStatement)
    (hf : StageAnalysis.FirstStageMassesStatement) (hg : StageAnalysis.FirstHoldMassStatement) :
      StageAnalysis.FirstLandingStatement := by
  intro W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk hND hSF
  exact ⟨ha W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk hND hSF,
    hb W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk hND hSF,
    hc W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk hND hSF,
    hd W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk hND hSF,
    he W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk hND hSF,
    hf W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk hND hSF,
    hg W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk hND hSF⟩

/-- Proposition 4.12 from the slots and part (d). -/
theorem firstLandingStatement_of_slots
    (hC : Stage1Closed.ConclusionsSlot)
    (h2 : SecondStageSlot) (hm : HoldMassSlot) (hd : StageAnalysis.FirstLandingAngleStatement) :
      StageAnalysis.FirstLandingStatement := by
  exact firstLandingStatement_of_parts (firstLandingHoldStatement_of_slots hC (holdSlot_of hC h2))
      (firstLandingGradientStatement_of_slot hC)
          (firstLandingScaleStatement_of_slots hC (holdSlot_of hC h2)) hd
      (firstStageLengthStatement_of_slot hC) (firstStageMassesStatement_of_slot hC)
          (firstHoldMassStatement_of_slots hC h2 hm)

end Stage1ClosedB
end StageAux
end Skeleton
end AffineCore
