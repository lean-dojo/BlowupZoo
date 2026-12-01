/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.StageAnalysis
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The gain bracket of the first stage

The integral `I0 = ∫_0^1 dτ / ((1 + τ^2/2)^2 (1 + τ))` is positive and at most `log 2`
(`I0_pos_le`), and for valid windows and a compatible admissible design the log gain window of the
first stage contains `[1 + log 2, 2 + 1/Lambda1]` (`firstStage_gain_bracket`).
-/

public section

noncomputable section

open Set intervalIntegral

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1GainFloor

/-- The integrand of `I0` is continuous on `[0, 1]`. -/
private theorem continuousOn_integrand :
    ContinuousOn (fun τ : ℝ ↦ ((1 + τ ^ 2 / 2) ^ 2)⁻¹ * (1 + τ)⁻¹) (Icc 0 1) := by
  apply ContinuousOn.mul
  · exact ContinuousOn.inv₀ (by fun_prop) fun x _ ↦ by positivity
  · exact ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ by linarith [hx.1]

/-- `0 < I0 ≤ log 2`. -/
theorem I0_pos_le : 0 < I0 ∧ I0 ≤ Real.log 2 := by
  have hint : IntervalIntegrable (fun τ : ℝ ↦ ((1 + τ ^ 2 / 2) ^ 2)⁻¹ * (1 + τ)⁻¹)
      MeasureTheory.volume 0 1 :=
    (continuousOn_integrand.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hg : ContinuousOn (fun τ : ℝ ↦ (1 + τ)⁻¹) (Icc 0 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ by linarith [hx.1]
  have hgint : IntervalIntegrable (fun τ : ℝ ↦ (1 + τ)⁻¹) MeasureTheory.volume 0 1 :=
    (hg.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  constructor
  · unfold I0
    refine intervalIntegral_pos_of_pos_on hint (fun x hx ↦ ?_) zero_lt_one
    have h1 : 0 < 1 + x := by linarith [hx.1]
    positivity
  · have hlog : ∫ τ in (0 : ℝ)..1, (1 + τ)⁻¹ = Real.log 2 := by norm_num
    unfold I0
    rw [← hlog]
    refine intervalIntegral.integral_mono_on zero_le_one hint hgint fun x hx ↦ ?_
    have h1 : 0 < 1 + x := by linarith [hx.1]
    have h2 : 1 ≤ (1 + x ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg x]
    calc ((1 + x ^ 2 / 2) ^ 2)⁻¹ * (1 + x)⁻¹ ≤ 1 * (1 + x)⁻¹ := by
          apply mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h2) (inv_nonneg.mpr h1.le)
      _ = (1 + x)⁻¹ := one_mul _

/-- For valid windows and a compatible admissible design, `Glo ≤ 1 + log 2` and
`2 + 1/Lambda1 ≤ Ghi`. -/
theorem firstStage_gain_bracket {W : StageWindows} {P : DesignParams} (hV : W.Valid)
    (hC : P.Compatible W) (hA : P.Admissible) :
    W.Glo ≤ 1 + Real.log 2 ∧ 2 + 1 / P.Lambda1 ≤ W.Ghi := by
  constructor
  · have := hV.Glo_lt
    have := I0_pos_le.2
    linarith
  · have hv := hV.vbar_gt
    have hc := hC.vbar_lt_cLam
    have hH := hA.one_le_H2
    have hL := hC.Lambda1_ge
    have hG := hV.Ghi_gt
    have h3 : 3 ≤ P.Lambda1 := by nlinarith
    have hinv : 1 / P.Lambda1 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
    linarith

end Stage1GainFloor
end StageAux
end Skeleton
end AffineCore
