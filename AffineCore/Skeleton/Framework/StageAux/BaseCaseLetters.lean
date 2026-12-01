/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis
public import AffineCore.Skeleton.Framework.StageAux.BaseCase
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The base case with the constants chosen from the letters

Specialises the base case of `BaseCase` to the constants `HypConsts.ofLetters W L P εs` built from
the windows, the stage letters and the design. `baseConsts_ofLetters` checks the sign conditions
`BaseConsts` from the letter ranges, `hypH_extra_two` gives the extra clauses of `hypH` at stage two
(vacuous there), and `hypH_two` assembles `StageAnalysis.hypH` at stage `2`, the start of the
induction of Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace BaseCaseLetters

/-- For valid windows and stage letters, an admissible design and `εs ≥ 0`, the constants
`HypConsts.ofLetters W L P εs` satisfy the sign conditions `BaseCase.BaseConsts`. -/
private theorem baseConsts_ofLetters (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (εs : ℝ) (hW : W.Valid) (hLv : L.Valid) (hP : P.Admissible) (hεs : 0 ≤ εs) :
    BaseCase.BaseConsts (StageAnalysis.HypConsts.ofLetters W L P εs) P where
  zeta2Floor_le := by
    change W.zeta2Lo ≤ 1
    have := hW.zeta2Lo_lt
    linarith
  lenLo_le := by
    change 1 - L.kZetaLen * εs ≤ 1
    have := mul_nonneg hLv.kZetaLen_pos.le hεs
    linarith
  one_le_lenHi := by
    change (1 : ℝ) ≤ 3 / 2 + L.kZetaLen * εs
    have := mul_nonneg hLv.kZetaLen_pos.le hεs
    linarith
  sStar_le_psiMax := by
    change |P.sStar| ≤ P.psiPlus
    rw [abs_of_pos hP.sStar_pos]
    unfold DesignParams.psiPlus DesignParams.zPlus
    have hsin : 0 ≤ Real.sin P.sStar :=
      (Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos (hP.sStar_lt_one.trans (by cega))).le
    have := mul_nonneg (mul_nonneg (mul_nonneg hP.cLam_pos.le hP.Lambda1_pos.le)
      (le_trans zero_le_one hP.one_le_H2)) hsin
    linarith
  psiTol_nonneg := by
    change 0 ≤ L.kPsi * εs
    exact mul_nonneg hLv.kPsi_pos.le hεs
  rhoLandLo_le := by
    change -(L.kRhoLand * εs) ≤ 0
    have := mul_nonneg hLv.kRhoLand_pos.le hεs
    linarith
  rhoLandHi_ge := by
    change 0 ≤ Real.log (3 / 2) + L.kRhoLand * εs
    have h1 : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
    have := mul_nonneg hLv.kRhoLand_pos.le hεs
    linarith

/-- The extra clauses `StageAnalysis.HypHExtra` hold at stage `2` for every readout, because at
`m = 2` each of them quantifies over an empty range of layers `j ≥ 1`. -/
private theorem hypH_extra_two (L : StageAnalysis.StageLetters) (P : DesignParams) (ε N1 : ℝ)
    (k : ℕ → ℕ)
    (S : SkeletonReadout) : StageAnalysis.HypHExtra L P ε N1 k S 2 where
  Omega_incr_eps := fun j hj hj2 ↦ absurd hj2 (by omega)
  rho_incr_eps := fun j hj hj2 ↦ absurd hj2 (by omega)
  logP_eps := fun j hj hj2 ↦ absurd hj2 (by omega)
  tail_mass := fun j hj hj2 ↦ absurd hj2 (by omega)

/-- The induction hypothesis `StageAnalysis.hypH` at stage `2` for the protocol readout, with the
constants chosen from the letters, from the stage conclusions of protocol stage `0` and its terminal
facts. -/
theorem hypH_two (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) {D : Protocol.StageSetup.StageRunData 0} (hW : W.Valid)
    (hLv : L.Valid) (hP : P.Admissible) (hεs : 0 ≤ εs)
    (hidx0 : ∀ t, Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 0 ≤ t →
      t < Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0 →
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (hidx1 : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1)
    (h : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D)
    (hT : BaseCase.FirstStageTerminal P N1 (StageAnalysis.HypConsts.ofLetters W L P εs)
      (Protocol.protocolData W.CS P N1 k)) :
    StageAnalysis.hypH W L P ε εs N1 k (Protocol.readout W P N1 k) 2 :=
  ⟨BaseCase.hypH_two_of_firstStage W P N1 k (StageAnalysis.HypConsts.ofLetters W L P εs) hP
    hidx0 hidx1 h hT
      (baseConsts_ofLetters W L P εs hW hLv hP hεs),
    hypH_extra_two L P ε N1 k (Protocol.readout W P N1 k)⟩

end BaseCaseLetters
end StageAux
end Skeleton
end AffineCore
