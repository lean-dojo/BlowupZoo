/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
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
# An upper bound on the length of a stage

`stageLen_upper` bounds the whole stage of layer `j + 1`, from planting to the end of the steer, by
`CS / sigma (j - 1)` in standing. The growth phase is at most `taMaxG`, the bound `taMaxCoef Λ / Γ`
of the growth boxes (`ta_sub_tIn_le`), and `stageLen_upper_of_fit` adds the blend and steer and
compares the sum with the window `CS` using the rate bound `Γ ≥ (1 - ε) Λ sigma (j - 1)`.
-/

public section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace StageLenUpper

open Protocol Protocol.StageSetup Leaves BoxesGrowth

/-- In standing, with the conclusions of stage `d.j`, the growth phase of layer `d.j + 1` lasts at
most `taMaxG`, the bound `taMaxCoef Λ / Γ` of the growth boxes. -/
theorem ta_sub_tIn_le (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    d.S.tA (d.j + 1) - d.S.tIn (d.j + 1) ≤ taMaxG d.cG d.pd d.j := by
  obtain ⟨j', e⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by have := hst.one_le; omega⟩
  have hta := hC.ta_mem.2
  have eA : d.S.tA (d.j + 1) = (Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th := by rfl
  have eIn : d.S.tIn (d.j + 1) = (Readout.stageSetup d.pd d.j).tin := by rfl
  have eMax : ((recordOf d).runData d.pd d.j).taMax = taMaxG d.cG d.pd d.j := by
    change (recordOf d).taMax d.pd d.j = _
    rw [e]
    rfl
  rw [eA, eIn, ← eMax]
  linarith

/-- For `j ≥ 1`, write `Λ` for the log gain and `Γ` for the growth rate of layer `j + 1`. If the
growth phase is at most `taMaxG`, `Γ ≥ (1 - ε) Λ sigma (j - 1)` and
`taMaxCoef Λ + 2 + 1/Λ ≤ CS (1 - ε) Λ`, then the stage of layer `j + 1` lasts at most
`CS / sigma (j - 1)` from `tIn` to `tB`. -/
private theorem stageLen_upper_of_fit (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (cG : GrowthBoxConsts) {j : ℕ} (hj : 1 ≤ j)
    (hta : (Protocol.readout W P N1 k).tA (j + 1) - (Protocol.readout W P N1 k).tIn (j + 1) ≤
      taMaxG cG (protocolData W.CS P N1 k) j)
    (hτ : 0 < cG.cap.taMaxCoef) (hL : 0 < logGain P N1 k (j + 1))
    (hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k (j + 1))
    (hσ : 0 < (Protocol.readout W P N1 k).sigma (j - 1)) {ε : ℝ} (hε : ε < 1)
    (hrate : (1 - ε) * (logGain P N1 k (j + 1) * (Protocol.readout W P N1 k).sigma (j - 1)) ≤
      (Protocol.readout W P N1 k).Gam P N1 k (j + 1))
    (hcoef : cG.cap.taMaxCoef * logGain P N1 k (j + 1) + 2 + 1 / logGain P N1 k (j + 1) ≤
      W.CS * (1 - ε) * logGain P N1 k (j + 1)) :
    (Protocol.readout W P N1 k).tB (j + 1) - (Protocol.readout W P N1 k).tIn (j + 1) ≤
      W.CS / (Protocol.readout W P N1 k).sigma (j - 1) := by
  have hfit : taMaxG cG (protocolData W.CS P N1 k) j +
      (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.blendLen /
        (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.Gam +
      (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.steerLen /
        (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.Gam ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.horizon :=
    (fit_taMaxG hj cG hτ hε hL hΓ hσ hrate hcoef).2
  have hhor : (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.horizon =
      W.CS / (Protocol.readout W P N1 k).sigma (j - 1) := by
    change (Readout.inputs (protocolData W.CS P N1 k) j).horizon = _
    rw [ReadoutDict.inputs_eq_scheduleOf]
    change (if j + 1 ≤ 1 then _ else W.CS / (Protocol.readout W P N1 k).sigma (j - 1)) = _
    rw [ite_eq_right (by omega)]
  have eB : (Protocol.readout W P N1 k).tB (j + 1) = (Protocol.readout W P N1 k).tA (j + 1) +
      (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.blendLen /
        (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.Gam +
      (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.steerLen /
        (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.Gam := by rfl
  rw [← hhor, eB]
  linarith

/-- In standing, with the conclusions of stage `d.j`, the stage of layer `d.j + 1` lasts at most
`CS / sigma (d.j - 1)` from planting to the end of the steer. -/
theorem stageLen_upper (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j)) :
    d.S.tB (d.j + 1) - d.S.tIn (d.j + 1) ≤ d.W.CS / d.S.sigma (d.j - 1) := by
  have hj := hst.one_le
  obtain ⟨ε, hε, hrate, hcoef⟩ := hst.growthFacts.fit
  exact stageLen_upper_of_fit d.W d.P d.N1 d.k d.cG hj (ta_sub_tIn_le d hst hC)
    hst.hcG.taMaxCoef_pos hst.sched.logGain_pos hst.sched.Gam_pos
    (hst.hH.sigma_pos (d.j - 1) (by omega)) hε hrate hcoef

end StageLenUpper
end StageAux
end Skeleton
end AffineCore
