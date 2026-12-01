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
import AffineCore.Skeleton.Framework.StageAux.GrowthAdequate
import AffineCore.Skeleton.Framework.StageAux.RecoverGPsi
import AffineCore.Skeleton.Framework.StageAux.RecoverGParent
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates
import AffineCore.Skeleton.Framework.StageAux.RecoverGBudgetsOfStanding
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
# The angle box of growth in standing

`psi_window_growth`: in standing, along a growth run of a later stage that stays in the assumed
growth boxes, `psi` stays within the relative tolerance `psiTolR` of the frozen angle `sOne`. This
is the recovery of the angle box of the growth phase.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverGPsiStanding

open Protocol Leaves BoxesGrowth GrowthAdequate

/-- In standing, along a growth run in the assumed growth boxes, `psi` lies in
`[(1 - psiTolR) sOne, (1 + psiTolR) sOne]`. -/
theorem psi_window_growth {d : LeafData} (hst : GenStanding d) {c : ℝ}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)}
    (hx : ODE.SolvesOn (StageField.growthField d.pd.pr (Readout.stageSetup d.pd d.j).P)
      ((Readout.stageSetup d.pd d.j).U d.pd.th) (Readout.stageSetup d.pd d.j).tin c x)
    (hx0 : x (Readout.stageSetup d.pd d.j).tin = (Readout.stageSetup d.pd d.j).x0)
    (hA : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (Protocol.StageSetup.Boxes.ofList (growthList d.cG d.pd d.j)
        (growthC d.cG d.pd d.j)).InAssumed (x t)) :
    ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      (1 - d.cG.box.psiTolR) * sOne (Frozen.ofStage d.cG.cap d.pd d.j) ≤ (x t).psi ∧
        (x t).psi ≤ (1 + d.cG.box.psiTolR) * sOne (Frozen.ofStage d.cG.cap d.pd d.j) := by
  have hn := hst.one_le
  have hcb : RecoverGParent.ChartBudget d := RecoverGTop.chartBudgetG_of_standing d hst
  have hzb : RecoverGParent.ZetaBudget d := RecoverGBudgetsOfStanding.zetaBudget_of_standing d hst
  have hA' : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      ((recordOf d).gBoxes d.pd d.j).InAssumed (x t) := by
    intro t ht
    obtain ⟨j', hj'⟩ : ∃ j', d.j = j' + 1 := ⟨d.j - 1, by omega⟩
    have h := hA t ht
    rw [show (recordOf d).gBoxes d.pd d.j =
        Protocol.StageSetup.Boxes.ofList (growthList d.cG d.pd d.j) (growthC d.cG d.pd d.j) from by
      rw [hj']; exact recordOf_gBoxes_succ d d.pd j']
    exact h
  have hrate : ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin c,
      |StageField.growthControl d.pd.pr (Readout.stageSetup d.pd d.j).P t (x t)| ≤
        GrowthRates.psiRateFine d.cG d.pd d.j := fun t ht ↦
    RecoverGParent.growthControl_abs_le_fine_of d hst hcb hzb hc ⟨hx, hx0, hA'⟩
          (Ioo_subset_Icc_self ht)
  have hK0 : 0 ≤ GrowthRates.psiRateFine d.cG d.pd d.j := by
    obtain ⟨t, ht⟩ : ∃ t, t ∈ Icc (Readout.stageSetup d.pd d.j).tin c := ⟨_, left_mem_Icc.2 hc.1⟩
    exact (abs_nonneg _).trans
      (RecoverGParent.growthControl_abs_le_fine_of d hst hcb hzb hc ⟨hx, hx0, hA'⟩ ht)
  have hlo : (1 - d.cG.box.psiTolR) * sOne (Frozen.ofStage d.cG.cap d.pd d.j) +
      GrowthRates.psiRateFine d.cG d.pd d.j *
        ((Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin) ≤
      (Readout.stageSetup d.pd d.j).x0.psi := hst.growthFacts.psi_drift_lo
  have hhi : (Readout.stageSetup d.pd d.j).x0.psi +
      GrowthRates.psiRateFine d.cG d.pd d.j *
        ((Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin) ≤
      (1 + d.cG.box.psiTolR) * sOne (Frozen.ofStage d.cG.cap d.pd d.j) :=
        hst.growthFacts.psi_drift_hi
  have hlen : GrowthRates.psiRateFine d.cG d.pd d.j * (c - (Readout.stageSetup d.pd d.j).tin) ≤
      GrowthRates.psiRateFine d.cG d.pd d.j *
        ((Readout.stageSetup d.pd d.j).thor - (Readout.stageSetup d.pd d.j).tin) :=
    mul_le_mul_of_nonneg_left (by linarith [hc.2]) hK0
  refine RecoverGPsi.psi_window_of_rate hx hrate ?_ ?_
  · rw [hx0]
    exact le_trans (by linarith) hlo
  · rw [hx0]
    exact le_trans (by linarith) hhi

end RecoverGPsiStanding
end StageAux
end Skeleton
end AffineCore
