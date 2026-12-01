/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.HypShape
public import AffineCore.Skeleton.Framework.IndexFacts
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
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
# The stage index along the readout under `HypH`

Under `HypH` at stage `n + 2` the protocol planting times increase (`chain_of_hypH`) and the stage
index is `n + 1` on the window of protocol stage `n + 1` (`stageIndex_window`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace IndexAt

/-- Under `HypH` at stage `m`, the protocol planting times increase strictly below `m`. -/
theorem chain_of_hypH {C : StageAnalysis.HypConsts} {W : StageWindows} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {m : ℕ} (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) m) :
    ∀ i, i + 1 < m → Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) i <
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (i + 1) := by
  intro i hi
  obtain ⟨h1, h2, h3, h4⟩ := hH.times (i + 1) (Nat.succ_pos i) hi
  rw [← Bridge.readout_tIn_succ W P N1 k i, ← Bridge.readout_tIn_succ W P N1 k (i + 1), ← h4]
  linarith

/-- With positive rates and nonnegative horizon, protocol stage `j` has positive length. -/
theorem tIn_lt_tIn_succ_of_sched (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ)
    (hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k (j + 1))
    (hΛ : 0 < SkeletonReadout.Lam P N1 k (j + 1))
    (hh : 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).horizon) :
    Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) j <
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (j + 1) := by
  rw [ReadoutDict.readout_Gam_succ] at hΓ
  rw [ReadoutDict.readout_Lam_succ W P N1 k j] at hΛ
  refine Protocol.tIn_lt_tIn_succ _ j hΓ ?_ ?_ hh
  · change 0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).blendLen
    rw [ReadoutDict.inputs_blendLen]
    exact one_pos
  · change 0 ≤ (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) j).steerLen
    rw [ReadoutDict.inputs_steerLen]
    positivity

/-- Under `HypH` at stage `n + 2`, the stage index is `n + 1` on the window of protocol stage
`n + 1` and at its planting time. -/
theorem stageIndex_window {C : StageAnalysis.HypConsts} {W : StageWindows} {P : DesignParams}
    {N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (hH : StageAnalysis.HypH C P N1 k (Protocol.readout W P N1 k) (n + 2))
    (hlen : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) <
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 2)) :
    (∀ t ∈ Ico (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1))
        (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 2)),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n + 1) ∧
    Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1)) = n + 1 :=
  Protocol.stageIndex_on_window _ (fun i hi ↦ chain_of_hypH hH i (by omega)) hlen

end IndexAt
end StageAux
end Skeleton
end AffineCore
