/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Elementary

public import BoussinesqBlowup.ReducedSystem.LandingWindows
import BoussinesqBlowup.ReducedSystem.Dressed.Parking
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Analytic facts about the over-tilt window

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `otH1`: The left edge of the window, `flatStep (u / u0)`, rising from `0` to `1` over the first
  fifth.
* `otH2`: The right edge of the window, `flatStep ((u - D + u0) / u0)`, rising from `0` to `1` over
  the last fifth before `u = D`.
* `otBeta`: The target over-tilt in the window: `C T (1 - H1) + (1 + σ u (1 - u/D)² (1 - H2)) H1`
  with `T = tan ψ₀ / ψ₀`.
* `otDenNF`: The window field's denominator `√(C² + e β²)`, with `e = ψ₀²`.
* `otPhiDot`: The window equation for `Φ`: `Φ' = β / √(C² + e β²)`.
* `otRDot`: The window equation for `r = V / Θ`: `r' = C (1 - β) / √(C² + e β²) - r² / (e + C²)`.
* `u0_div`: The edge width is `1/5`: `u / u0 = 5u` and `(u - D + u0) / u0 = 5 (u - D) + 1`.
* `flatBeta_eq_otBeta`: The manuscript's target `flatBeta` is `otBeta` with `T = tan ψ₀ / ψ₀` and
  the two edges.
* `otDen_flat`: The stage field's denominator at `β` is `otDenNF`.
* `otH_hasDerivAt`: Derivatives of the two edges in `u`, and of the right edge in `D`.
-/

public section

noncomputable section
open Real Set Filter Topology

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The left edge of the window, `flatStep (u / u0)`, rising from `0` to `1` over the first fifth.
-/
@[expose] def otH1 (u : ℝ) : ℝ := flatStep (u / u0)

/-- The right edge of the window, `flatStep ((u - D + u0) / u0)`, rising from `0` to `1` over the
last fifth before `u = D`. -/
@[expose] def otH2 (D u : ℝ) : ℝ := flatStep ((u - D + u0) / u0)

/-- The target over-tilt in the window: `C T (1 - H1) + (1 + σ u (1 - u/D)² (1 - H2)) H1` with
`T = tan ψ₀ / ψ₀`. -/
@[expose] def otBeta (T σv D u C H1 H2 : ℝ) : ℝ :=
  C * T * (1 - H1) + (1 + σv * u * (1 - u / D) ^ 2 * (1 - H2)) * H1

/-- The window field's denominator `√(C² + e β²)`, with `e = ψ₀²`. -/
@[expose] def otDenNF (e C β : ℝ) : ℝ := Real.sqrt (C ^ 2 + e * β ^ 2)

/-- The window equation for `Φ`: `Φ' = β / √(C² + e β²)`. -/
@[expose] def otPhiDot (e T σv D u C H1 H2 : ℝ) : ℝ :=
  otBeta T σv D u C H1 H2 / otDenNF e C (otBeta T σv D u C H1 H2)

/-- The window equation for `r = V / Θ`: `r' = C (1 - β) / √(C² + e β²) - r² / (e + C²)`. -/
@[expose] def otRDot (e T σv D u C r H1 H2 : ℝ) : ℝ :=
  C * (1 - otBeta T σv D u C H1 H2) / otDenNF e C (otBeta T σv D u C H1 H2) - r ^ 2 / (e + C ^ 2)

/-- The edge width is `1/5`: `u / u0 = 5u` and `(u - D + u0) / u0 = 5 (u - D) + 1`. -/
theorem u0_div (u D : ℝ) : u / u0 = 5 * u ∧ (u - D + u0) / u0 = 5 * (u - D) + 1 := by
  unfold u0
  constructor
  · rw [div_div_eq_mul_div, div_one]
    ring
  · rw [div_div_eq_mul_div, div_one]
    ring

/-- The manuscript's target `flatBeta` is `otBeta` with `T = tan ψ₀ / ψ₀` and the two edges. -/
theorem flatBeta_eq_otBeta (ψ₀ σv D u C : ℝ) :
    flatBeta ψ₀ σv D u C = otBeta (tan ψ₀ / ψ₀) σv D u C (otH1 u) (otH2 D u) := by
  unfold flatBeta flatHump bProfile otBeta otH1 otH2
  ring

/-- The stage field's denominator at `β` is `otDenNF`. -/
theorem otDen_flat (ψ₀ β C : ℝ) : otDen ψ₀ (β - 1) C = otDenNF (ψ₀ ^ 2) C β := by
  unfold otDenNF
  rw [(flatOverTiltField_lipschitz_den_aux ψ₀ β C).1, mul_pow]

/-- Derivatives of the two edges in `u`, and of the right edge in `D`. -/
theorem otH_hasDerivAt (D u : ℝ) :
    HasDerivAt otH1 (deriv flatStep (u / u0) / u0) u ∧
    HasDerivAt (otH2 D) (deriv flatStep ((u - D + u0) / u0) / u0) u ∧
    HasDerivAt (fun D' ↦ otH2 D' u) (-(deriv flatStep ((u - D + u0) / u0) / u0)) D := by
  have hH : ∀ x, HasDerivAt flatStep (deriv flatStep x) x :=
    fun x ↦ (flatStep_hasDerivAt_aux x).differentiableAt.hasDerivAt
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun v : ℝ ↦ v / u0) (1 / u0) u := (hasDerivAt_id u).div_const u0
    have h := (hH (u / u0)).comp u h1
    refine (h.congr_deriv ?_)
    ring
  · have h1 : HasDerivAt (fun v : ℝ ↦ (v - D + u0) / u0) (1 / u0) u :=
      (((hasDerivAt_id u).sub_const D).add_const u0).div_const u0
    have h := (hH ((u - D + u0) / u0)).comp u h1
    refine (h.congr_deriv ?_)
    ring
  · have h1 : HasDerivAt (fun D' : ℝ ↦ (u - D' + u0) / u0) (-1 / u0) D :=
      (((hasDerivAt_id D).const_sub u).add_const u0).div_const u0
    have h := (hH ((u - D + u0) / u0)).comp D h1
    refine (h.congr_deriv ?_)
    ring

end BoussinesqBlowup.Num
