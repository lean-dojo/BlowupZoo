/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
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
# The stage length bound from the letters

`windows_le_lenStage`: for leaf data in standing, the growth bound `taMaxG` plus the blend and steer
lengths is at most `lenStage / σ_{j-1}`, given the line `StageLenLine` that compares the rate `Γ` of
the next stage with `logGain σ_{j-1}`.
-/

public section

noncomputable section

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CloseTimesLetters

open Protocol Leaves BoxesGrowth

/-- The rate `Γ` of stage `j + 1` is at least `(1 - ε) logGain σ_{j-1}` for some `ε < 1`, with the
matching bound on the stage length. -/
@[expose]
def StageLenLine (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (C : StageAnalysis.HypConsts)
    (cG : GrowthBoxConsts) (j : ℕ) : Prop :=
  ∃ ε : ℝ, ε < 1 ∧
    (1 - ε) * (logGain P N1 k (j + 1) * (Protocol.readout W P N1 k).sigma (j - 1)) ≤
      (Protocol.readout W P N1 k).Gam P N1 k (j + 1) ∧
    cG.cap.taMaxCoef * logGain P N1 k (j + 1) + 2 + 1 / logGain P N1 k (j + 1) ≤
      C.lenStage * (1 - ε) * logGain P N1 k (j + 1)

/-- For leaf data in standing with `StageLenLine`,
`taMaxG + blendLen/Γ + steerLen/Γ ≤ lenStage / σ_{j-1}`. -/
theorem windows_le_lenStage {d : LeafData} (hst : GenStanding d)
    (hline : StageLenLine d.W d.P d.N1 d.k d.C d.cG d.j) :
    taMaxG d.cG d.pd d.j + (Readout.stageSetup d.pd d.j).inp.blendLen /
      (Readout.stageSetup d.pd d.j).inp.Gam +
        (Readout.stageSetup d.pd d.j).inp.steerLen / (Readout.stageSetup d.pd d.j).inp.Gam ≤
      d.C.lenStage / d.S.sigma (d.j + 1 - 2) := by
  obtain ⟨ε, hε, hrate, hcoef⟩ := hline
  have hj := hst.one_le
  have hinp : (Readout.stageSetup d.pd d.j).inp = Readout.inputs d.pd d.j := rfl
  have hLam : (Readout.inputs d.pd d.j).Lam = logGain d.P d.N1 d.k (d.j + 1) := by
    unfold LeafData.pd
    rw [← ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k d.j]
    change (if d.j + 1 ≤ 1 then d.P.Lambda1 else logGain d.P d.N1 d.k (d.j + 1)) = _
    rw [ite_eq_right (by omega)]
  have hGam : (Readout.inputs d.pd d.j).Gam = d.S.Gam d.P d.N1 d.k (d.j + 1) :=
    (ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k d.j).symm
  have hbl : (Readout.inputs d.pd d.j).blendLen = 1 :=
    ReadoutDict.inputs_blendLen d.W d.P d.N1 d.k d.j
  have hsl : (Readout.inputs d.pd d.j).steerLen = 1 + 1 / (Readout.inputs d.pd d.j).Lam :=
    ReadoutDict.inputs_steerLen d.W d.P d.N1 d.k d.j
  have hidx : d.j + 1 - 2 = d.j - 1 := by omega
  have key := fit_of_rate_window hst.hcG.taMaxCoef_pos hst.sched.logGain_pos hst.sched.Gam_pos
    (hst.hH.sigma_pos (d.j - 1) (by omega)) hε hrate hcoef
  unfold taMaxG
  rw [hinp, hbl, hsl, hLam, hGam, hidx]
  simpa [mul_div_assoc] using key.2

end CloseTimesLetters
end StageAux
end Skeleton
end AffineCore
