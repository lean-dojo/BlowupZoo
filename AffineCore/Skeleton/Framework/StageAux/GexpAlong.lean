/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Flow

public import AffineCore.Skeleton.Framework.StageAux.GExpansion
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
# The growth flow is a growth run

`along_virtualGrowth`: for leaf data in standing with the stage conclusions, the growth flow
`virtualGrowth` is a run in the sense of `GExpansion.Along` up to every `c ≤ thor`, so the expansion
applies to it.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GexpAlong

open BoxesGeneric RecoverGTop GExpansion Leaves Protocol Protocol.StageSetup

/-- For leaf data in standing with the stage conclusions, the growth flow is a growth run up to
every `c ≤ thor`. -/
theorem along_virtualGrowth (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    {c : ℝ} (hc : c ≤ (Readout.stageSetup d.pd d.j).thor) :
    Along d c ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th) := by
  have hrec : ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      ((recordOf d).gBoxes d.pd d.j).InRecovered
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t) :=
    fun t ht ↦ (Boxes.toRunData_recovered _ _).1 (hC.growth_recovered t ⟨ht.1, ht.2.trans hc⟩)
  have h0 : (Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th
      (Readout.stageSetup d.pd d.j).tin =
      (Readout.stageSetup d.pd d.j).x0 := by
    unfold Protocol.StageSetup.virtualGrowth
    exact ODE.flow_self
  exact ⟨hC.growth_solves.mono le_rfl hc, h0,
    fun t ht ↦ gAssumed_of_gRecovered d hst (hrec t ht),
    fun t ht ↦ growthRecAt_of_recovered d hst (hrec t ht)⟩

/-- For leaf data in standing, `sin s > 0` for the tilt `sAngG`. -/
theorem sin_sAngG_pos (d : LeafData) (hst : GenStanding d) : 0 < Real.sin (sAngG d) := by
  have hsw := sAngG_window d hst
  exact Real.sin_pos_of_pos_of_lt_pi hsw.1 (by linarith [Real.pi_gt_three])

/-- For leaf data in standing, the frequency `NTopG` is positive. -/
theorem NTopG_pos (d : LeafData) (hst : GenStanding d) : 0 < NTopG d := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hS15⟩ := hst.hschedF (d.j + 1)
    (RecoverGTop.clockLaw_of d hst hst.hCdef)
  exact lt_trans zero_lt_one (hS15 (d.j + 1) (by omega) le_rfl).1

end GexpAlong
end StageAux
end Skeleton
end AffineCore
