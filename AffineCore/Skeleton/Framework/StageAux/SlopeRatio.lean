/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.RunBoxes
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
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
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The slope ratio observable

`slopeRatio us0 S0 i` is the slope `Omega / Theta` of layer `i` over its initial growing-mode slope
`us0`, with `Theta` capped at `-S0/2` so that it is continuous everywhere. It is the observable of
the slope box of the growth phase.
-/

public section

noncomputable section

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SlopeRatio

/-- The slope ratio `Omega i / (us0 · min (Theta i) (-S0/2))`. -/
@[expose] def slopeRatio {m : ℕ} (us0 S0 : ℝ) (i : Fin m) (x : StageState m) : ℝ :=
  x.Omega i / (us0 * min (x.Theta i) (-(S0 / 2)))

/-- For `us0 ≠ 0` and `S0 > 0`, the slope ratio is continuous. -/
theorem continuous_slopeRatio {m : ℕ} {us0 S0 : ℝ} (hus : us0 ≠ 0) (hS : 0 < S0) (i : Fin m) :
    Continuous (slopeRatio us0 S0 i) := by
  unfold slopeRatio
  have hden : Continuous fun x : StageState m ↦ us0 * min (x.Theta i) (-(S0 / 2)) :=
    continuous_const.mul ((StageState.continuous_Theta _).min continuous_const)
  refine (StageState.continuous_Omega _).div hden fun x ↦ ?_
  have : min (x.Theta i) (-(S0 / 2)) ≤ -(S0 / 2) := min_le_right _ _
  exact mul_ne_zero hus (by linarith)

/-- Where `Theta i ≤ -S0/2`, the slope ratio is `(Omega / Theta) / us0`. -/
theorem slopeRatio_eq_div {m : ℕ} {us0 S0 : ℝ} {i : Fin m} {x : StageState m}
    (h : x.Theta i ≤ -(S0 / 2)) :
    slopeRatio us0 S0 i x = (x.Omega i / x.Theta i) / us0 := by cas

end SlopeRatio
end StageAux
end Skeleton
end AffineCore
