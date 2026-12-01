/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Stage1Run

public import AffineCore.Skeleton.Framework.StageAux.Stage1RowsA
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
# Closing the first stage: Propositions 4.6 and 4.7

The standing assumptions `Standing` of the first stage, the identification `stageIndexChain` of
the stage index from the planting times, and the slot `ConclusionsSlot`, the stage conclusions of
the first stage with the angle window of the steer runs. `firstStageGrowthStatement` proves
Proposition 4.7, and `firstStageFrameStatement_of_slots` gives Proposition 4.6 from the conclusions
slot and the facts of the second stage.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Closed

/-- The stage index is `n` at every time in `[tIn n, tIn (n + 1))` once the planting times up to `n`
are at most `tIn n`. -/
@[expose] def StageIndexChain : Prop :=
  ∀ (pd : Protocol.ProtocolData) (n : ℕ) (t : ℝ),
    (∀ i ≤ n, Protocol.Readout.tIn pd i ≤ Protocol.Readout.tIn pd n) →
    Protocol.Readout.tIn pd n ≤ t → t < Protocol.Readout.tIn pd (n + 1) →
    Protocol.Readout.stageIndex pd t = n

/-- The stage index chain holds for every protocol. -/
theorem stageIndexChain : StageIndexChain :=
  fun pd _n _t hle h1 h2 ↦ Protocol.stageIndex_eq_of_chain pd (fun i hi ↦ (hle i hi).trans h1) h2

/-- The standing assumptions of the first stage: valid windows and letters, admissible compatible
design, `0 < ε ≤ min (1/4, s*, Ctl)`, `εs` small, admissible `k` and the schedule facts. -/
structure Standing (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ)
    (k : ℕ → ℕ) : Prop where
  /-- The windows are valid. -/
  hW : W.Valid
  /-- The stage letters are valid. -/
  hL : L.Valid
  /-- The stage letters dominate. -/
  hD : L.Dominates W P
  /-- The design is admissible. -/
  hP : P.Admissible
  /-- The design is compatible with the windows. -/
  hPW : P.Compatible W
  /-- `ε > 0`. -/
  hε : 0 < ε
  /-- `ε ≤ min (1/4, s*, Ctl)`. -/
  hε' : ε ≤ min (min (1 / 4) P.sStar) W.Ctl
  /-- `εs > 0`. -/
  hεs : 0 < εs
  /-- `εs` is small enough. -/
  hSE : StageAnalysis.SmallEnough W L P ε εs
  /-- `k` is admissible. -/
  hk : KAdmissible P k
  /-- The schedule facts hold for the readout scales. -/
  hSF : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma

/-- Standing gives the growth hypotheses of the first-stage rows. -/
theorem Standing.growthHyps {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (s : Standing W L P ε εs N1 k) : Stage1RowsA.GrowthHyps W P N1 k :=
  Stage1RowsA.growthHyps_of_letters W P εs N1 k s.hW s.hP s.hPW s.hSE.epss_le_one s.hSF

/-- Standing gives the steer hypotheses of the first-stage rows. -/
theorem Standing.steerHyps {W : StageWindows} {L : StageAnalysis.StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} (s : Standing W L P ε εs N1 k) : Stage1RowsA.SteerHyps W P :=
  Stage1RowsA.steerHyps_of_letters W P s.hW s.hP s.hPW

/-- The slot for the first stage: it has stage conclusions for some run data, every steer run keeps
`psi` within `1` of `s*`, and the third layer is planted after the second, `tIn 2 < tIn 3`. -/
@[expose] def ConclusionsSlot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
      (ε εs N1 : ℝ) (k : ℕ → ℕ),
      Standing W L P ε εs N1 k →
      (∃ D : Protocol.StageSetup.StageRunData 0,
        Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D) ∧
      (∀ l ∈ Icc 0 (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax,
        ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).psi ∈
          Icc (P.sStar - 1) (P.sStar + 1)) ∧
      (Protocol.readout W P N1 k).tIn 2 < (Protocol.readout W P N1 k).tIn 3

/-- Under the growth hypotheses, the first blend ends before the second layer is planted. -/
private theorem tOne_lt_tIn_two {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : Stage1RowsA.GrowthHyps W P N1 k) :
    (Protocol.readout W P N1 k).tOne 1 < (Protocol.readout W P N1 k).tIn 2 := by
  rw [Stage1Readout.tOne_one, Stage1Readout.tIn_two, Stage1Run.tb0_eq]
  exact lt_add_of_pos_right _ (div_pos (by have := h.Lambda1_pos; positivity) h.gam_pos)

/-- Under the growth hypotheses, the planting times up to `1` are at most `tIn 1`. -/
theorem chain_one {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : Stage1RowsA.GrowthHyps W P N1 k) :
    ∀ i ≤ 1, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) i ≤
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1 := by
  intro i hi
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h0 | h1
  · rw [h0, ← Stage1Readout.tIn_one_eq W P N1 k, ← Stage1Readout.tIn_two_eq W P N1 k,
        Bridge.readout_tIn_one,
      Stage1Readout.tIn_two]
    obtain ⟨h01, h12⟩ := Stage1RowsA.tin_le_ta_le_t1 h
    exact (h01.trans h12).trans (Stage1RowsA.t1_le_tb h)
  · rw [h1]

/-- The stage index is `0` on the window of the first stage. -/
theorem hidx0_of_local (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0 := by
  intro t ht
  refine stageIndexChain _ 0 t (fun i hi ↦ by rw [Nat.le_zero.mp hi]) ?_ ?_
  · rw [← Stage1Readout.tIn_one_eq W P N1 k]; exact ht.1
  · rw [← Stage1Readout.tIn_two_eq W P N1 k,
        ← StageAux.Bridge.readout_tB_eq_tIn_succ W P N1 k 0]; exact ht.2

/-- With `tIn 2 < tIn 3`, the stage index at the end of the first stage is `1`. -/
theorem hidxB_of_local {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : Stage1RowsA.GrowthHyps W P N1 k)
    (h23 : (Protocol.readout W P N1 k).tIn 2 < (Protocol.readout W P N1 k).tIn 3) :
    Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1 := by
  refine stageIndexChain _ 1 _ (chain_one h) le_rfl ?_
  have e2 := Stage1Readout.tIn_two_eq W P N1 k
  have e3 : (Protocol.readout W P N1 k).tIn 3 =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 2 :=
    StageAux.Bridge.readout_tIn_succ W P N1 k 2
  rw [e2, e3] at h23
  exact h23

/-- Proposition 4.7: the growth and blend statement of the first stage holds. -/
theorem firstStageGrowthStatement : StageAnalysis.FirstStageGrowthStatement := by
  intro W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk _hND hSF
  have hG := (Standing.mk hW hL hD hP hPW hε hε' hεs hSE hk hSF).growthHyps
  refine Stage1RowsA.firstStageGrowth_of_growthHyps hG (fun t ht ↦
      stageIndexChain _ 0 t (fun i hi ↦ by rw [Nat.le_zero.mp hi]) ?_ ?_)
  · rw [← Stage1Readout.tIn_one_eq W P N1 k]; exact ht.1
  · rw [← Stage1Readout.tIn_two_eq W P N1 k]; exact ht.2.trans_lt (tOne_lt_tIn_two hG)

/-- Proposition 4.6 from the conclusions slot and the no-default and time facts of the second
stage. -/
theorem firstStageFrameStatement_of_slots (hC : ConclusionsSlot)
    (hE : ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
      (ε εs N1 : ℝ) (k : ℕ → ℕ),
      Standing W L P ε εs N1 k →
      (∃ u γ : ℝ, Stage2GrowthExists.ExistsData (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) u γ) ∧
        Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) ∧
        (Protocol.readout W P N1 k).tIn 2 ≤ (Protocol.readout W P N1 k).tA 2 ∧
        (Protocol.readout W P N1 k).tA 2 < (Protocol.readout W P N1 k).tIn 3) :
    StageAnalysis.FirstStageFrameStatement := by
  intro W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk _hND hSF
  have s : Standing W L P ε εs N1 k := ⟨hW, hL, hD, hP, hPW, hε, hε', hεs, hSE, hk, hSF⟩
  obtain ⟨⟨D, hCD⟩, -, -⟩ := hC W L P ε εs N1 k s
  obtain ⟨⟨u, γ, hED⟩, H, h2a, hta3⟩ := hE W L P ε εs N1 k s
  have h3 : (Protocol.readout W P N1 k).tIn 3 =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 2 :=
    StageAux.Bridge.readout_tIn_succ W P N1 k 2
  have hBeq : (Protocol.readout W P N1 k).tB 1 =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1 := by
    rfl
  refine Stage1RowsA.firstStageFrame_of_conclusions s.growthHyps hCD hED H
      (hidx0_of_local W P N1 k)
    (hidxB_of_local s.growthHyps (h2a.trans_lt hta3)) (fun t ht ↦
      stageIndexChain _ 1 t (chain_one s.growthHyps) ?_ ?_)
  · rw [← hBeq]; exact ht.1.le
  · rw [← h3]; exact ht.2.trans_lt hta3

end Stage1Closed
end StageAux
end Skeleton
end AffineCore
