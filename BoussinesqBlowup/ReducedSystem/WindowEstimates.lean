/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.ReducedSystem.Prufer
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
# Lemma E.1: a bracket on the ratio and small-angle bounds

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `cos_le_taylor_four`: The fourth-order Taylor polynomial is a global upper bound for cosine.
* `lemmaE1_k_sin_small`: For `x ≥ 0`, `x (1 - x^2 / 6) ≤ sin x ≤ x (1 - x^2 / 6 + x^4 / 120)`.
* `lemmaE1_k_tan_small`: For `0 ≤ x ≤ 0.02`, `x (1 + x^2 / 3) ≤ tan x ≤ x (1 + x^2 / 3 + 0.14 x^4)`.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.WindowEstimates

/-- The fourth-order Taylor polynomial is a global upper bound for cosine. -/
theorem cos_le_taylor_four (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  wlog hx : 0 ≤ x generalizing x
  · simpa [Even.neg_pow (⟨2, rfl⟩ : Even 4)] using this (-x) (by linarith)
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    have hderiv : deriv f t = -t + t ^ 3 / 6 + sin t := by
      simp (disch := fun_prop) [f]
      ring
    rw [hderiv]
    linarith [sin_ge_sub_cube (interior_subset ht : t ∈ Ici 0)]
  simpa [f] using hmono (by simp) hx hx

/-- The fifth-order Taylor polynomial is an upper bound for sine on the nonnegative axis. -/
private theorem sin_le_taylor_five {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - sin t
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t _
    have hderiv : deriv f t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t := by
      simp (disch := fun_prop) [f]
      ring
    rw [hderiv]
    linarith [cos_le_taylor_four t]
  simpa [f] using hmono (by simp) hx hx

/-- The sixth-order Taylor polynomial is a global lower bound for cosine. -/
private theorem taylor_six_le_cos (x : ℝ) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  wlog hx : 0 ≤ x generalizing x
  · simpa [Even.neg_pow (⟨2, rfl⟩ : Even 4), Even.neg_pow (⟨3, rfl⟩ : Even 6)] using
      this (-x) (by linarith)
  let f : ℝ → ℝ := fun t ↦ cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    have hderiv : deriv f t = -sin t + t - t ^ 3 / 6 + t ^ 5 / 120 := by
      simp (disch := fun_prop) [f]
      ring
    rw [hderiv]
    linarith [sin_le_taylor_five (interior_subset ht : t ∈ Ici 0)]
  simpa [f] using hmono (by simp) hx hx

/-- For `x ≥ 0`, `x (1 - x^2 / 6) ≤ sin x ≤ x (1 - x^2 / 6 + x^4 / 120)`. -/
theorem lemmaE1_k_sin_small {x : ℝ} (hx0 : 0 ≤ x) :
    x * (1 - x ^ 2 / 6) ≤ sin x ∧ sin x ≤ x * (1 - x ^ 2 / 6 + x ^ 4 / 120) := by
  constructor
  · have := Real.sin_ge_sub_cube hx0
    nlinarith
  · nlinarith [sin_le_taylor_five hx0]

/-- For `0 ≤ x ≤ 0.02`, `x (1 + x^2 / 3) ≤ tan x ≤ x (1 + x^2 / 3 + 0.14 x^4)`. -/
theorem lemmaE1_k_tan_small {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 0.02) :
    x * (1 + x ^ 2 / 3) ≤ tan x ∧ tan x ≤ x * (1 + x ^ 2 / 3 + 0.14 * x ^ 4) := by
  have h4 := cos_le_taylor_four x
  have h5 := sin_le_taylor_five hx0
  have h6 := taylor_six_le_cos x
  have h3 := Real.sin_ge_sub_cube hx0
  have hcos : 0 < cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hx2 : x ^ 2 ≤ 0.0004 := by nlinarith
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos, div_le_iff₀ hcos]
  constructor
  · have hA : 0 ≤ x * (1 + x ^ 2 / 3) := by positivity
    have hk : 0 ≤ x ^ 5 * (1 / 8 - x ^ 2 / 72) := mul_nonneg (pow_nonneg hx0 5) (by nlinarith)
    calc x * (1 + x ^ 2 / 3) * cos x ≤ x * (1 + x ^ 2 / 3) * (1 - x ^ 2 / 2 + x ^ 4 / 24) :=
          mul_le_mul_of_nonneg_left (by linarith) hA
      _ ≤ sin x := by linarith
  · have hA : 0 ≤ x * (1 + x ^ 2 / 3 + 0.14 * x ^ 4) := by positivity
    have h64 : x ^ 6 ≤ x ^ 4 := by nlinarith [pow_nonneg hx0 4]
    have hk : 0 ≤ 1 / 150 - 23 / 400 * x ^ 2 + 29 / 5400 * x ^ 4 - 7 / 36000 * x ^ 6 := by linarith
    have hk' := mul_nonneg (pow_nonneg hx0 5) hk
    calc sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by linarith
      _ ≤ x * (1 + x ^ 2 / 3 + 0.14 * x ^ 4) * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := by
          linarith
      _ ≤ x * (1 + x ^ 2 / 3 + 0.14 * x ^ 4) * cos x := mul_le_mul_of_nonneg_left (by linarith) hA

end BoussinesqBlowup.WindowEstimates
