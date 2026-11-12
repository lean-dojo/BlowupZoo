/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05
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
# The horizon of the next stage

`horizon_next_nonneg`: for leaf data in standing, the horizon of protocol stage `j + 1` is
nonnegative.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace IndexAtTB

open Protocol Leaves

/-- For leaf data in standing, the horizon of the next stage is nonnegative. -/
theorem horizon_next_nonneg (d : LeafData) (hst : GenStanding d) :
    0 ≤ (Readout.inputs d.pd (d.j + 1)).horizon := by
  have hj := hst.one_le
  have hσ : 0 < d.S.sigma d.j := hst.hH.sigma_pos d.j (Nat.lt_succ_self d.j)
  have hCS : 0 < d.W.CS := one_pos.trans hst.hW.CS_gt
  have h : (Readout.inputs d.pd (d.j + 1)).horizon = d.W.CS / d.S.sigma d.j := by
    change (Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) (d.j + 1)).horizon = _
    rw [ReadoutDict.inputs_eq_scheduleOf, Nat.add_sub_cancel]
    dsimp only [Protocol.scheduleOf]
    rw [ite_eq_right (by omega)]
    rfl
  rw [h]
  exact (div_pos hCS hσ).le

end IndexAtTB
end StageAux
end Skeleton
end AffineCore
