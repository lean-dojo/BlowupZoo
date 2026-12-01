/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence

public import BoussinesqBlowup.ReducedSystem.LandingWindows
import BoussinesqBlowup.ReducedSystem.FlatInterface
import BoussinesqBlowup.ReducedSystem.WindowEstimates
public import BoussinesqBlowup.ReducedSystem.Dressed.Parking
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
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
# Analytic facts about the pre-crossing run

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `overTilt_coast`: On the coast (`s ≥ 1`, control `1`), the over-tilt is `C tan ψ₀ / ψ₀`.
* `tan_ratio_bounds`: For `0 < ψ₀ ≤ 1/100`, `1 + ψ₀²/3 ≤ tan ψ₀ / ψ₀ ≤ 1 + ψ₀²/3 + 0.14 ψ₀⁴`.
* `preTimeInputs_enclosure`: Alternating Taylor bounds for the time inputs: `sin (ψ₀ y) / ψ₀` lies
  between `y (1 - ψ₀² y²/6)` and `y (1 - ψ₀² y²/6 + ψ₀⁴ y⁴/120)`, and `cos (ψ₀ y)` between `1 - ψ₀²
  y²/2` and `1 - ψ₀² y²/2 + ψ₀⁴ y⁴/24`, for `y = flatStep s`.
* `preTimeInputs_hasDerivAt`: Time derivatives of the two inputs `sin (ψ₀ flatStep s) / ψ₀` and `cos
  (ψ₀ flatStep s)`.
-/

public section

open Real Set

namespace BoussinesqBlowup.Num

/-- On the coast (`s ≥ 1`, control `1`), the over-tilt is `C tan ψ₀ / ψ₀`. -/
theorem overTilt_coast {ψ₀ s : ℝ} (hs : 1 ≤ s) (C : ℝ) :
    overTilt ψ₀ (flatControl s) C = C * tan ψ₀ / ψ₀ := by
  change C * tan (ψ₀ * flatStep s) / ψ₀ = C * tan ψ₀ / ψ₀
  rw [ReducedSystem.flatStep_of_one_le s hs, mul_one]

/-- For `0 < ψ₀ ≤ 1/100`, `1 + ψ₀²/3 ≤ tan ψ₀ / ψ₀ ≤ 1 + ψ₀²/3 + 0.14 ψ₀⁴`. -/
theorem tan_ratio_bounds {ψ₀ : ℝ} (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) :
    1 + ψ₀ ^ 2 / 3 ≤ tan ψ₀ / ψ₀ ∧ tan ψ₀ / ψ₀ ≤ 1 + ψ₀ ^ 2 / 3 + 0.14 * ψ₀ ^ 4 := by
  have h := WindowEstimates.lemmaE1_k_tan_small hψ.le (by linarith : ψ₀ ≤ 0.02)
  constructor
  · rw [le_div_iff₀ hψ]
    nlinarith [h.1]
  · rw [div_le_iff₀ hψ]
    nlinarith [h.2]

/-- Alternating Taylor bounds for the time inputs: `sin (ψ₀ y) / ψ₀` lies between `y (1 - ψ₀² y²/6)`
and `y (1 - ψ₀² y²/6 + ψ₀⁴ y⁴/120)`, and `cos (ψ₀ y)` between `1 - ψ₀² y²/2` and
`1 - ψ₀² y²/2 + ψ₀⁴ y⁴/24`, for `y = flatStep s`. -/
theorem preTimeInputs_enclosure {ψ₀ : ℝ} (hψ : 0 < ψ₀) (s : ℝ) :
    flatStep s * (1 - ψ₀ ^ 2 * flatStep s ^ 2 / 6) ≤ sin (ψ₀ * flatStep s) / ψ₀ ∧
    sin (ψ₀ * flatStep s) / ψ₀ ≤
      flatStep s * (1 - ψ₀ ^ 2 * flatStep s ^ 2 / 6 + ψ₀ ^ 4 * flatStep s ^ 4 / 120) ∧
    1 - ψ₀ ^ 2 * flatStep s ^ 2 / 2 ≤ cos (ψ₀ * flatStep s) ∧
    cos (ψ₀ * flatStep s) ≤ 1 - ψ₀ ^ 2 * flatStep s ^ 2 / 2 + ψ₀ ^ 4 * flatStep s ^ 4 / 24 := by
  obtain ⟨h0, _⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux s
  have hx0 : 0 ≤ ψ₀ * flatStep s := mul_nonneg hψ.le h0
  obtain ⟨hs1, hs2⟩ := WindowEstimates.lemmaE1_k_sin_small hx0
  have hc1 := Real.one_sub_sq_div_two_le_cos (x := ψ₀ * flatStep s)
  have hc2 := WindowEstimates.cos_le_taylor_four (ψ₀ * flatStep s)
  have e1 : ψ₀ * flatStep s * (1 - (ψ₀ * flatStep s) ^ 2 / 6)
      = flatStep s * (1 - ψ₀ ^ 2 * flatStep s ^ 2 / 6) * ψ₀ := by ring
  have e2 : ψ₀ * flatStep s * (1 - (ψ₀ * flatStep s) ^ 2 / 6 + (ψ₀ * flatStep s) ^ 4 / 120)
      = flatStep s * (1 - ψ₀ ^ 2 * flatStep s ^ 2 / 6 + ψ₀ ^ 4 * flatStep s ^ 4 / 120) * ψ₀ := by
    ring
  have e3 : (ψ₀ * flatStep s) ^ 2 / 2 = ψ₀ ^ 2 * flatStep s ^ 2 / 2 := by ring
  have e4 : (ψ₀ * flatStep s) ^ 4 / 24 = ψ₀ ^ 4 * flatStep s ^ 4 / 24 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hψ, ← e1]
    exact hs1
  · rw [div_le_iff₀ hψ, ← e2]
    exact hs2
  · rw [← e3]
    exact hc1
  · rw [← e3, ← e4]
    exact hc2

/-- Time derivatives of the two inputs `sin (ψ₀ flatStep s) / ψ₀` and `cos (ψ₀ flatStep s)`. -/
theorem preTimeInputs_hasDerivAt {ψ₀ : ℝ} (hψ : 0 < ψ₀) (s : ℝ) :
    HasDerivAt (fun s ↦ sin (ψ₀ * flatStep s) / ψ₀) (cos (ψ₀ * flatStep s) * deriv flatStep s) s ∧
    HasDerivAt (fun s ↦ cos (ψ₀ * flatStep s))
      (-(ψ₀ ^ 2) * (sin (ψ₀ * flatStep s) / ψ₀) * deriv flatStep s) s := by
  have hH : HasDerivAt flatStep (deriv flatStep s) s :=
    (ReducedSystem.flatStep_hasDerivAt_aux s).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun s ↦ ψ₀ * flatStep s) (ψ₀ * deriv flatStep s) s := hH.const_mul ψ₀
  have hk : ψ₀ ^ 2 / ψ₀ = ψ₀ := by rw [pow_two, mul_div_cancel_right₀ _ hψ.ne']
  constructor
  · refine (h1.sin.div_const ψ₀).congr_deriv ?_
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hψ.ne']
  · refine h1.cos.congr_deriv ?_
    calc -sin (ψ₀ * flatStep s) * (ψ₀ * deriv flatStep s)
        = -(ψ₀ ^ 2 / ψ₀) * sin (ψ₀ * flatStep s) * deriv flatStep s := by rw [hk]; ring
      _ = -(ψ₀ ^ 2) * (sin (ψ₀ * flatStep s) / ψ₀) * deriv flatStep s := by ring

end BoussinesqBlowup.Num
