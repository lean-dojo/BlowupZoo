/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Support.Iterated

import BoussinesqBlowup.Analysis.Kit
import BoussinesqBlowup.Hypotheses
public import BoussinesqBlowup.Analysis.Family
import BoussinesqBlowup.Lit.PotentialTheory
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Integrals of compactly supported families

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `abs_integral_le_of_support`: If `f` vanishes outside the ball of radius `ρ` and `|f| ≤ b`, then
  `|∫ f| ≤ |B_ρ| b`.
* `continuousOn_integral_fam`: The integral of a continuous family of smooth functions that vanish
  outside a fixed ball is continuous in the parameter.
-/

public section

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open PDE

/-- If `f` vanishes outside the ball of radius `ρ` and `|f| ≤ b`, then `|∫ f| ≤ |B_ρ| b`. -/
theorem abs_integral_le_of_support (f : R2 → ℝ) (ρ b : ℝ)
    (hsupp : ∀ x : R2, ρ < ‖x‖ → f x = 0) (hb : ∀ x : R2, |f x| ≤ b) :
    |∫ x, f x| ≤ (volume (Metric.closedBall (0 : R2) ρ)).toReal * b := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : R2) ρ)
    (fun x hx ↦ hsupp x (by rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx)),
    ← Real.norm_eq_abs, mul_comm]
  exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
    fun x _ ↦ (Real.norm_eq_abs _).trans_le (hb x)

/-- The integral of a continuous family of smooth functions that vanish outside a fixed ball is
continuous in the parameter. -/
theorem continuousOn_integral_fam {α : Type*} [TopologicalSpace α] {P : Set α}
    {f : α → R2 → ℝ} (ρ : ℝ)
    (hf : SmoothFam P univ f) (hsupp : ∀ p ∈ P, ∀ x : R2, ρ < ‖x‖ → f p x = 0) :
    ContinuousOn (fun p ↦ ∫ x, f p x) P := by
  refine continuousOn_integral_of_compact_support (k := Metric.closedBall (0 : R2) ρ)
    (isCompact_closedBall _ _) ?_ (fun p x hp hx ↦ hsupp p hp x ?_)
  · exact (by simpa [iteratedPartialDeriv_word] using hf.joint [] :
      ContinuousOn (fun q : α × R2 ↦ f q.1 q.2) (P ×ˢ univ))
  · rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx

end Evolution
end BoussinesqBlowup
