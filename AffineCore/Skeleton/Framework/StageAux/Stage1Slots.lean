/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Bridge

public import AffineCore.Skeleton.Leaves.R05
public import AffineCore.Skeleton.Framework.StageAux.Stage1Closed
import AffineCore.Skeleton.Framework.StageAux.Stage1Conclusions
import AffineCore.Skeleton.Framework.StageAux.Stage1LeavesSteer
import AffineCore.Skeleton.Framework.StageAux.Stage1Standing
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
# Slots of the first stage from standing

We build a leaf datum of stage `0` from the letters (`leafData`) and show it is in `OneStanding`
whenever the first-stage standing holds. From the conclusions of the first stage and a slot for the
times of the second stage (`SecondStageTimesSlot`) we fill the conclusions slot of `Stage1Closed`,
and with the slot for the explicit second growth (`SecondStageExistsSlot`) the second-stage
hypotheses of Propositions 4.6 and 4.12 (d).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Slots

/-- In standing, the times of the second stage are ordered: `tIn 2 ≤ tA 2 ≤ tOne 2`,
`tIn 2 < tOne 2` and the blend of the second layer ends before the third planting. -/
@[expose] def SecondStageTimesSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ), Stage1Closed.Standing W L P ε εs N1 k → (Protocol.readout W P N1 k).tIn 2 ≤
    (Protocol.readout W P N1 k).tA 2 ∧ (Protocol.readout W P N1 k).tA 2 ≤
    (Protocol.readout W P N1 k).tOne 2 ∧ (Protocol.readout W P N1 k).tIn 2 <
    (Protocol.readout W P N1 k).tOne 2 ∧ (Protocol.readout W P N1 k).tOne 2 <
    (Protocol.readout W P N1 k).tIn 3

/-- In standing, the second stage has the explicit growth data of `Stage2GrowthExists` for some
slope and rate, and regular inputs. -/
@[expose] def SecondStageExistsSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
      (ε εs N1 : ℝ) (k : ℕ → ℕ),
    Stage1Closed.Standing W L P ε εs N1 k →
    (∃ u γ : ℝ, Stage2GrowthExists.ExistsData (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) u γ) ∧
      Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1)

/-- The leaf datum of stage `0` with the given letters, constants and the first-stage letters
`BoxesStage1.FirstStageLetters.ofLetters`. -/
def leafData (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts) (cG : BoxesGrowth.GrowthBoxConsts)
    (cB : BoxesGeneric.BlendBoxConsts)
    (cS : BoxesGeneric.SteerBoxConsts) (K : BoxesGeneric.CoreConsts) : Leaves.LeafData :=
  ⟨W, L, P, ε, εs, 0, N1, k, C, cG, cB, cS, K, BoxesStage1.FirstStageLetters.ofLetters P, 0⟩

/-- The first-stage standing gives `OneStanding` of the leaf datum of stage `0`. -/
private theorem oneStanding {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (s : Stage1Closed.Standing W L P ε εs N1 k)
    (C : StageAnalysis.HypConsts) (cG : BoxesGrowth.GrowthBoxConsts)
    (cB : BoxesGeneric.BlendBoxConsts) (cS : BoxesGeneric.SteerBoxConsts)
    (K : BoxesGeneric.CoreConsts) : Leaves.OneStanding (leafData W L P ε εs N1 k C cG cB cS K) :=
  { hW := s.hW
    hP := s.hP
    hPW := s.hPW
    hN1 := s.growthHyps.one_lt_N1
    hL1 := s.growthHyps.one_le_L
    hk := s.hk
    hk1 := Stage1Standing.ofLetters_valid s.hW s.hP s.hPW
    hk1eq := rfl }

/-- In standing, the first stage has its conclusions and every steer run keeps `psi` within `1` of
`s*`. -/
theorem conclusions_of_standing {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} (s : Stage1Closed.Standing W L P ε εs N1 k)
    (C : StageAnalysis.HypConsts) (cG : BoxesGrowth.GrowthBoxConsts)
    (cB : BoxesGeneric.BlendBoxConsts) (cS : BoxesGeneric.SteerBoxConsts)
    (K : BoxesGeneric.CoreConsts) :
    Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0)
        ((Leaves.recordOf (leafData W L P ε εs N1 k C cG cB cS K)).runData
          (Protocol.protocolData W.CS P N1 k) 0) ∧
      ∀ l ∈ Icc 0 (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax,
        ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).psi ∈
          Icc (P.sStar - 1) (P.sStar + 1) := by
  have hC := Stage1Conclusions.stageConclusions_one _ (oneStanding s C cG cB cS K)
  refine ⟨hC, fun l hl t ht ↦ ?_⟩
  have hrec : (BoxesStage1.runData1 (BoxesStage1.consts1 (BoxesStage1.FirstStageLetters.ofLetters P)
      (Protocol.protocolData W.CS P N1 k)) (BoxesStage1.consts1
        (BoxesStage1.FirstStageLetters.ofLetters P)
      (Protocol.protocolData W.CS P N1 k)).taMax).St.Recovered
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t) :=
    hC.family_recovered l hl t ht
  have hψ := ((Stage1LeavesSteer.st_recovered_iff _ _ _).1 hrec).2
  have hlt : (BoxesStage1.FirstStageLetters.ofLetters P).psiPlus < P.sStar + 1 :=
    (Stage1Standing.ofLetters_valid s.hW s.hP s.hPW).psiPlus_lt
  have hs8 : P.sStar ≤ 1 / 8 := s.hPW.sStar_le
  constructor
  · linarith [hψ.1]
  · exact (hψ.2.trans_lt hlt).le

/-- The conclusions slot of `Stage1Closed` from the second-stage times slot. -/
theorem conclusionsSlot_of (h2 : SecondStageTimesSlot) : Stage1Closed.ConclusionsSlot := by
  intro W L P ε εs N1 k s
  obtain ⟨hC, hbox⟩ := conclusions_of_standing s (StageAnalysis.HypConsts.ofLetters W L P εs)
    (BoxesGrowth.GrowthBoxConsts.ofLetters W L P ε εs)
      (BoxesGeneric.BlendBoxConsts.ofLetters W L ε εs)
    (BoxesGeneric.SteerBoxConsts.ofLetters W L P ε εs) (BoxesGeneric.CoreConsts.ofLetters W L)
  obtain ⟨-, -, h12, h23⟩ := h2 W L P ε εs N1 k s
  exact ⟨⟨_, hC⟩, hbox, h12.trans h23⟩

/-- The second-stage hypotheses of Proposition 4.6 from the two slots. -/
theorem secondStageFrameHyp_of_slots (hE : SecondStageExistsSlot) (h2 : SecondStageTimesSlot) :
    ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
        (ε εs N1 : ℝ) (k : ℕ → ℕ),
      Stage1Closed.Standing W L P ε εs N1 k →
      (∃ u γ : ℝ, Stage2GrowthExists.ExistsData (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) u γ) ∧
        Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) ∧
        (Protocol.readout W P N1 k).tIn 2 ≤ (Protocol.readout W P N1 k).tA 2 ∧
        (Protocol.readout W P N1 k).tA 2 < (Protocol.readout W P N1 k).tIn 3 := by
  intro W L P ε εs N1 k s
  obtain ⟨hED, H⟩ := hE W L P ε εs N1 k s
  obtain ⟨h2a, ha1, -, h13⟩ := h2 W L P ε εs N1 k s
  exact ⟨hED, H, h2a, ha1.trans_lt h13⟩

/-- The second-stage hypotheses of Proposition 4.12 (d) from the two slots. -/
theorem secondStageAngleHyp_of_slots (hE : SecondStageExistsSlot) (h2 : SecondStageTimesSlot) :
    ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
        (ε εs N1 : ℝ) (k : ℕ → ℕ),
      Stage1Closed.Standing W L P ε εs N1 k →
      (∃ u γ : ℝ, Stage2GrowthExists.ExistsData (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) u γ) ∧
        Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) ∧
        (Protocol.readout W P N1 k).tB 1 < (Protocol.readout W P N1 k).tOne 2 ∧
        (Protocol.readout W P N1 k).tOne 2 < (Protocol.readout W P N1 k).tIn 3 := by
  intro W L P ε εs N1 k s
  obtain ⟨hED, H⟩ := hE W L P ε εs N1 k s
  obtain ⟨-, -, h12, h23⟩ := h2 W L P ε εs N1 k s
  refine ⟨hED, H, ?_, h23⟩
  rw [StageAux.Bridge.readout_tB_eq_tIn_succ]; exact h12

end Stage1Slots
end StageAux
end Skeleton
end AffineCore
