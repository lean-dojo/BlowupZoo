/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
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
# From every shorter interval to a half-open one

Properties that hold on every `[a, T)` with `T < b` hold on `[a, b)`: monotonicity, one-sided
derivatives and smoothness. `AffineCore.Skeleton.Framework.UpToBridge` uses them to extend
properties of the skeleton from every earlier time to a half-open interval.
-/

public section

noncomputable section

open Set Filter Topology

namespace AffineCore
namespace ODE

/-- A function monotone on `[a, T)` for every `T < b` is monotone on `[a, b)`. -/
theorem monotoneOn_Ico_of_forall_lt {a b : ℝ} {f : ℝ → ℝ}
    (h : ∀ T, T < b → MonotoneOn f (Ico a T)) : MonotoneOn f (Ico a b) := by
  intro s hs t ht hst
  obtain ⟨T, hT1, hT2⟩ := exists_between ht.2
  exact h T hT2 ⟨hs.1, lt_of_le_of_lt hst hT1⟩ ⟨ht.1, hT1⟩ hst

/-- For `x < T`, the interval `[a, T)` is a neighbourhood of `x` within `[a, b)`. -/
private theorem Ico_mem_nhdsWithin_Ico {a b T x : ℝ} (hxT : x < T) :
    Ico a T ∈ 𝓝[Ico a b] x := by
  have : Iio T ∈ 𝓝 x := Iio_mem_nhds hxT
  filter_upwards [inter_mem_nhdsWithin (Ico a b) this] with y hy
  exact ⟨hy.1.1, hy.2⟩

/-- A derivative within `[a, T)` at a point `x < T` is also a derivative within `[a, b)`. -/
theorem hasDerivWithinAt_Ico_of_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b T x : ℝ} {f : ℝ → F} {f' : F} (hxT : x < T)
    (h : HasDerivWithinAt f f' (Ico a T) x) : HasDerivWithinAt f f' (Ico a b) x :=
  h.mono_of_mem_nhdsWithin (Ico_mem_nhdsWithin_Ico hxT)

/-- A function `C^n` on `[a, T)` for every `T < b` is `C^n` on `[a, b)`. -/
theorem contDiffOn_Ico_of_forall_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {f : ℝ → F} {n : WithTop ℕ∞}
    (h : ∀ T, T < b → ContDiffOn ℝ n f (Ico a T)) : ContDiffOn ℝ n f (Ico a b) := by
  intro x hx
  obtain ⟨T, hT1, hT2⟩ := exists_between hx.2
  have hc := h T hT2 x ⟨hx.1, hT1⟩
  exact hc.mono_of_mem_nhdsWithin (Ico_mem_nhdsWithin_Ico hT1)

end ODE
end AffineCore
