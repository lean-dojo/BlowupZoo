/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Framework.ODE.HittingWindow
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Arithmetic for the hit time and the stage length

Inequalities that turn a rate within `1 ± x` of `Γ ≥ (1 - e) L σ''` into bounds on the hit time
`L / rate` and the stage length in units of `1 / σ''` (`gd_fit`, `gd_stage_len`,
`gd_stage_len_Klen`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GExpansionDrift

/-- For `0 ≤ x ≤ 1/2`, `1/(1 - x) ≤ 1 + 2x`. -/
private theorem gd_inv_one_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ 1 + 2 * x := by
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- `(1 + a ε)(1 + b ε) ≤ 1 + (a + b + 1) ε` when `a b ε ≤ 1`. -/
private theorem gd_prod_upper {a b ε : ℝ} (hε : 0 ≤ ε) (hab : a * b * ε ≤ 1) :
    (1 + a * ε) * (1 + b * ε) ≤ 1 + (a + b + 1) * ε := by nlinarith

/-- If `Γ ≥ (1 - e) L σ''` and `(1 + 2x)(1 + 2e) ≤ CS`, then `L / ((1 - x) Γ) ≤ CS / σ''`. -/
theorem gd_fit {L Γ x e σpp CS : ℝ} (hL : 0 < L) (hΓ : 0 < Γ) (hσ : 0 < σpp) (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / 2) (he0 : 0 ≤ e) (he : e ≤ 1 / 2) (hΓL : (1 - e) * (L * σpp) ≤ Γ)
    (hCS : (1 + 2 * x) * (1 + 2 * e) ≤ CS) : L / ((1 - x) * Γ) ≤ CS / σpp := by
  have h1x : 0 < 1 - x := by linarith
  have hLΓ : L / Γ ≤ (1 + 2 * e) / σpp := by
    rw [div_le_div_iff₀ hΓ hσ]
    have := gd_inv_one_sub_le he0 he
    have key : L * σpp ≤ (1 + 2 * e) * ((1 - e) * (L * σpp)) := by
      have : 1 ≤ (1 + 2 * e) * (1 - e) := by nlinarith
      nlinarith [mul_pos hL hσ]
    nlinarith [mul_pos hL hσ]
  calc L / ((1 - x) * Γ) = (1 - x)⁻¹ * (L / Γ) := by field_simp
    _ ≤ (1 + 2 * x) * ((1 + 2 * e) / σpp) :=
        mul_le_mul (gd_inv_one_sub_le hx0 hx) hLΓ (div_pos hL hΓ).le (by linarith)
    _ = (1 + 2 * x) * (1 + 2 * e) / σpp := by ring
    _ ≤ CS / σpp := div_le_div_of_nonneg_right hCS hσ.le

/-- If `τ ≤ (1 + 2x) L / Γ` and `Γ ≥ (1 - e) L σ''`, then
`τ + q / Γ ≤ (1 + 2x)(1 + q / L)(1 + 2e) / σ''`. -/
private theorem gd_stage_len {τ L Γ x e σpp q : ℝ} (hL : 0 < L) (hΓ : 0 < Γ) (hσ : 0 < σpp)
    (hx0 : 0 ≤ x) (he0 : 0 ≤ e) (he : e ≤ 1 / 2) (hq : 0 ≤ q) (hΓL : (1 - e) * (L * σpp) ≤ Γ)
    (h : τ ≤ (1 + 2 * x) * (L / Γ)) :
    τ + q / Γ ≤ (1 + 2 * x) * (1 + q / L) * ((1 + 2 * e) / σpp) := by
  have hLΓ : L / Γ ≤ (1 + 2 * e) / σpp := by
    rw [div_le_div_iff₀ hΓ hσ]
    have : 1 ≤ (1 + 2 * e) * (1 - e) := by nlinarith
    nlinarith [mul_pos hL hσ]
  have hqΓ : q / Γ = q / L * (L / Γ) := by field_simp
  have hqL : 0 ≤ q / L := div_nonneg hq hL.le
  calc τ + q / Γ ≤ (1 + 2 * x) * (L / Γ) + q / L * (L / Γ) := by rw [hqΓ]; linarith
    _ = ((1 + 2 * x) + q / L) * (L / Γ) := by ring
    _ ≤ ((1 + 2 * x) * (1 + q / L)) * (L / Γ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (div_pos hL hΓ).le
    _ ≤ (1 + 2 * x) * (1 + q / L) * ((1 + 2 * e) / σpp) :=
        mul_le_mul_of_nonneg_left hLΓ (by positivity)

/-- The stage length bound `τ + (2 + 1/L)/Γ ≤ (1 + (4 Kg + 8) εs) / σ''` under the smallness of
`εs`. -/
theorem gd_stage_len_Klen {τ L Γ Kg εs σpp : ℝ} (hL : 2 ≤ L) (hΓ : 0 < Γ) (hσ : 0 < σpp)
    (hεs : 0 ≤ εs) (he : εs ≤ 1 / 2) (hKg : 0 ≤ Kg) (hLinv : L⁻¹ ≤ εs)
    (hs1 : 6 * Kg * εs ≤ 1) (hs2 : (4 * Kg + 8) * εs ≤ 1) (hΓL : (1 - εs) * (L * σpp) ≤ Γ)
    (h : τ ≤ (1 + 2 * (Kg * εs)) * (L / Γ)) :
    τ + (2 + L⁻¹) / Γ ≤ (1 + (4 * Kg + 8) * εs) / σpp := by
  have hL0 : 0 < L := by linarith
  have hq : 0 ≤ 2 + L⁻¹ := by positivity
  have h1 := gd_stage_len hL0 hΓ hσ (by positivity) hεs he hq hΓL h
  have hqL : (2 + L⁻¹) / L ≤ 3 * εs := by
    calc (2 + L⁻¹) / L = (2 + L⁻¹) * L⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ 3 * L⁻¹ := by nlinarith [inv_pos.2 hL0]
      _ ≤ 3 * εs := by linarith
  have hprod :
      (1 + 2 * (Kg * εs)) * (1 + (2 + L⁻¹) / L) * (1 + 2 * εs) ≤ 1 + (4 * Kg + 8) * εs := by
    have hA : (1 + 2 * (Kg * εs)) * (1 + (2 + L⁻¹) / L) ≤ 1 + (2 * Kg + 4) * εs := by
      calc (1 + 2 * (Kg * εs)) * (1 + (2 + L⁻¹) / L) ≤ (1 + 2 * Kg * εs) * (1 + 3 * εs) := by
            have : 0 ≤ 1 + 2 * (Kg * εs) := by positivity
            nlinarith
        _ ≤ 1 + (2 * Kg + 3 + 1) * εs := gd_prod_upper hεs (by nlinarith)
        _ = 1 + (2 * Kg + 4) * εs := by ring
    calc (1 + 2 * (Kg * εs)) * (1 + (2 + L⁻¹) / L) * (1 + 2 * εs)
        ≤ (1 + (2 * Kg + 4) * εs) * (1 + 2 * εs) :=
          mul_le_mul_of_nonneg_right hA (by linarith)
      _ ≤ 1 + ((2 * Kg + 4) + 2 + 1) * εs := gd_prod_upper hεs (by nlinarith)
      _ ≤ 1 + (4 * Kg + 8) * εs := by nlinarith
  calc τ + (2 + L⁻¹) / Γ ≤ (1 + 2 * (Kg * εs)) * (1 + (2 + L⁻¹) / L) * ((1 + 2 * εs) / σpp) := h1
    _ = (1 + 2 * (Kg * εs)) * (1 + (2 + L⁻¹) / L) * (1 + 2 * εs) / σpp := by ring
    _ ≤ (1 + (4 * Kg + 8) * εs) / σpp := div_le_div_of_nonneg_right hprod hσ.le

end GExpansionDrift
end StageAux
end Skeleton
end AffineCore
