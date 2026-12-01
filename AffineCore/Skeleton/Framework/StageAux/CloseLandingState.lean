/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Framework.StageAux.CloseLanding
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
# Frame and covector facts of the landed state

For the end state of stage `j`, the facts of `CloseLanding.LandingFacts` that come from the
recovered steer boxes and the hold steps `HoldAngles`, `HoldLengths` and `HoldFrames`: unit
determinants (`det_one_tb`), frame bounds (`norm_frame_tb`), floors and windows for the covectors
(`zeta2_floor_tb`, `zeta_len_tb`), positive amplitudes (`P_pos_tb`) and the window for `ψ`
(`psi_tb`), with the constants chosen from the letters.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseLandingState

/-- The end time `tB (j + 1)` lies in the window `Wwin (j + 1)` when the window is nonempty. -/
private theorem tB_mem_Wwin (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    (hW : (Protocol.readout W P N1 k).tIn (j + 1) ≤ (Protocol.readout W P N1 k).tB (j + 1)) :
    (Protocol.readout W P N1 k).tB (j + 1) ∈ (Protocol.readout W P N1 k).Wwin (j + 1) :=
  ⟨hW, le_rfl⟩

/-- Every flow map of the end state of stage `j` has determinant one. -/
theorem det_one_tb (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    (hviii : StageAnalysis.HoldFrames W L P ε εs N1 k (Protocol.readout W P N1 k) (j + 1))
    (hW : (Protocol.readout W P N1 k).tIn (j + 1) ≤ (Protocol.readout W P N1 k).tB (j + 1))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1)) = j + 1)
      (i : Fin (j + 1)) :
    Mat2.det (((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
          (Protocol.protocolData W.CS P N1 k).pr
            (Protocol.protocolData W.CS P N1 k).th)).M i) = 1 := by
  have hB :
      (Protocol.readout W P N1 k).tB (j + 1) =
        (Protocol.readout W P N1 k).tIn (j + 1 + 1) := rfl
  have h := (hviii.2.1 (i.val + 1) (by omega) (by omega) _ (tB_mem_Wwin W P N1 k hW)).1
  rwa [hB, CloseLanding.readout_M_tIn_succ W P N1 k hidx i] at h

/-- Every flow map of the end state of stage `j` and its cotransform have norm at most one for the
first layer and `CK / s_{i+1}` for the others. -/
theorem norm_frame_tb (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    (hviii : StageAnalysis.HoldFrames W L P ε εs N1 k (Protocol.readout W P N1 k) (j + 1))
    (hW : (Protocol.readout W P N1 k).tIn (j + 1) ≤ (Protocol.readout W P N1 k).tB (j + 1))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1)) = j + 1)
      (i : Fin (j + 1)) :
    ‖((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).M i‖ ≤
        (if i.val + 1 ≤ 1 then 1 else (StageAnalysis.HypConsts.ofLetters W L P εs).CK /
          (Protocol.readout W P N1 k).sTilt P N1 k (i.val + 1)) ∧
      ‖Mat2.cotrans (((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).M i)‖ ≤
        (if i.val + 1 ≤ 1 then 1 else (StageAnalysis.HypConsts.ofLetters W L P εs).CK /
          (Protocol.readout W P N1 k).sTilt P N1 k (i.val + 1)) := by
  have hB :
      (Protocol.readout W P N1 k).tB (j + 1) =
        (Protocol.readout W P N1 k).tIn (j + 1 + 1) := rfl
  obtain ⟨-, -, -, -, -, hM, hMinv⟩ :=
    hviii.2.1 (i.val + 1) (by omega) (by omega) _ (tB_mem_Wwin W P N1 k hW)
  rw [CloseLanding.readout_Minv_eq, hB, CloseLanding.readout_M_tIn_succ W P N1 k hidx i] at hMinv
  rw [hB, CloseLanding.readout_M_tIn_succ W P N1 k hidx i] at hM
  refine ⟨hM, ?_⟩
  have e : ‖Mat2.cotrans (((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).M i)‖ =
      ‖Mat2.transpose (Mat2.cotrans
        (((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
          (Protocol.protocolData W.CS P N1 k).pr
            (Protocol.protocolData W.CS P N1 k).th)).M i))‖ := by
    unfold Mat2.transpose
    exact (ContinuousLinearMap.adjoint.norm_map _).symm
  rw [e]
  exact hMinv

/-- Every covector of the end state of stage `j` has vertical component at least `zeta2Floor`. -/
theorem zeta2_floor_tb (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ}
    (hvi : StageAnalysis.HoldLengths W L P ε εs N1 k (Protocol.readout W P N1 k) (j + 1))
    (hW : (Protocol.readout W P N1 k).tIn (j + 1) ≤ (Protocol.readout W P N1 k).tB (j + 1))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1)) = j + 1)
    (hz2 : W.zeta2Lo ≤ 1 - L.kZeta2 * εs) (i : Fin (j + 1)) :
    (StageAnalysis.HypConsts.ofLetters W L P εs).zeta2Floor ≤
      (Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
            (Protocol.protocolData W.CS P N1 k).pr
              (Protocol.protocolData W.CS P N1 k).th)) i) 1 := by
  have hB :
      (Protocol.readout W P N1 k).tB (j + 1) =
        (Protocol.readout W P N1 k).tIn (j + 1 + 1) := rfl
  obtain ⟨-, hz, -⟩ := hvi.2.1 (i.val + 1) (by omega) (by omega) _ (tB_mem_Wwin W P N1 k hW)
  rw [hB, CloseLanding.readout_zeta_tIn_succ W P N1 k hidx i] at hz
  exact hz2.trans hz.1

/-- Every covector of the end state of stage `j` has length in `[lenLo, lenHi]`. -/
theorem zeta_len_tb (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    (hvi : StageAnalysis.HoldLengths W L P ε εs N1 k (Protocol.readout W P N1 k) (j + 1))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1)) = j + 1)
      (i : Fin (j + 1)) :
    (StageAnalysis.HypConsts.ofLetters W L P εs).lenLo ≤
        ‖Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).traj
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) i‖ ∧
      ‖Readings.zeta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).traj
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) i‖ ≤
        (StageAnalysis.HypConsts.ofLetters W L P εs).lenHi := by
  -- The stage index `j + 1` at `tIn (j + 1)` means that stage `j` has started by then.
  have hW : (Protocol.readout W P N1 k).tIn (j + 1) ≤ (Protocol.readout W P N1 k).tB (j + 1) := by
    set pd := Protocol.protocolData W.CS P N1 k
    have h := hidx
    unfold Protocol.Readout.stageIndex Protocol.stageIndex at h
    have hne : {m : ℕ | ∀ i ≤ m, Protocol.tIn pd.pr pd.th pd.schedule pd.H0 i ≤
        Protocol.Readout.tIn pd (j + 1)}.Nonempty := by
      by_contra h0
      rw [Set.not_nonempty_iff_eq_empty.1 h0, csSup_empty, Nat.bot_eq_zero] at h
      omega
    have hbdd : BddAbove {m : ℕ | ∀ i ≤ m, Protocol.tIn pd.pr pd.th pd.schedule pd.H0 i ≤
        Protocol.Readout.tIn pd (j + 1)} := by
      by_contra h0
      rw [Nat.sSup_of_not_bddAbove h0] at h
      omega
    have hmem := Nat.sSup_mem hne hbdd
    rw [Set.mem_ofPred_eq, h] at hmem
    exact hmem j (Nat.le_succ j)
  have hB :
      (Protocol.readout W P N1 k).tB (j + 1) =
        (Protocol.readout W P N1 k).tIn (j + 1 + 1) := rfl
  obtain ⟨hlen, -⟩ := hvi.2.1 (i.val + 1) (by omega) (by omega) _ (tB_mem_Wwin W P N1 k hW)
  rw [hB, CloseLanding.readout_zeta_tIn_succ W P N1 k hidx i] at hlen
  exact hlen

/-- Every amplitude `Pamp` of the end state of stage `j` is positive. -/
theorem P_pos_tb (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    (hvi : StageAnalysis.HoldLengths W L P ε εs N1 k (Protocol.readout W P N1 k) (j + 1))
    (hW : (Protocol.readout W P N1 k).tIn (j + 1) ≤ (Protocol.readout W P N1 k).tB (j + 1))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1)) = j + 1)
      (i : Fin (j + 1)) :
    0 < Readings.Pamp ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) i := by
  have hB :
      (Protocol.readout W P N1 k).tB (j + 1) =
        (Protocol.readout W P N1 k).tIn (j + 1 + 1) := rfl
  obtain ⟨-, -, hTh, -⟩ := hvi.2.1 (i.val + 1) (by omega) (by omega) _ (tB_mem_Wwin W P N1 k hW)
  rw [hB, CloseLanding.readout_Theta_tIn_succ W P N1 k hidx i] at hTh
  unfold Readings.Pamp
  linarith

/-- At the end of stage `j` the angle `ψ` lies in `|ψ| ≤ psiMax` and in `(1 ± psiTol) s*`. -/
theorem psi_tb (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ}
    (hv : StageAnalysis.HoldAngles L P ε εs N1 k (Protocol.readout W P N1 k) (j + 1))
    (hW : (Protocol.readout W P N1 k).tIn (j + 1) ≤ (Protocol.readout W P N1 k).tB (j + 1))
    (hidx : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1)) = j + 1)
    (hpsi_hi : (1 + L.kPsi * εs) * P.sStar ≤ P.psiPlus)
    (hpsi_lo : -P.psiPlus ≤ (1 - L.kPsi * εs) * P.sStar) :
    |((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).psi| ≤
        (StageAnalysis.HypConsts.ofLetters W L P εs).psiMax ∧
      ((1 - (StageAnalysis.HypConsts.ofLetters W L P εs).psiTol) * P.sStar ≤
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).psi ∧
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).traj
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).psi ≤
        (1 + (StageAnalysis.HypConsts.ofLetters W L P εs).psiTol) * P.sStar) := by
  have hB :
      (Protocol.readout W P N1 k).tB (j + 1) =
        (Protocol.readout W P N1 k).tIn (j + 1 + 1) := rfl
  have h := hv.2.2.1 _ (tB_mem_Wwin W P N1 k hW)
  rw [hB, CloseLanding.readout_psi_tIn_succ W P N1 k hidx] at h
  refine ⟨?_, h⟩
  rw [abs_le]
  exact ⟨hpsi_lo.trans h.1, h.2.trans hpsi_hi⟩

end CloseLandingState
end StageAux
end Skeleton
end AffineCore
