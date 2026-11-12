/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import CAS.CEGA
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Elementary real bounds

`x - x^3 / 3 ≤ arctan x` for `x ≥ 0`, and with Mathlib's `Real.arctan_le_self` the two-sided bound
`tilt_from_stretch` on the hold control `arctan(ψ₀ / G) / ψ₀`, which the certified rows of the
over-tilt phase use. Also `tan x ≤ 2 x` on `[0, 1]` (`tan_le_two_mul`), and the two facts behind
the energy estimates for negative parts: the derivative of `(min y 0)²`
(`hasDerivAt_min_zero_sq`) and `2 min θ 0 · w ≤ (min θ 0)² + (min w 0)²`
(`two_mul_min_zero_mul_le_add_sq`).
-/

public section

noncomputable section
open Real Set Filter Topology

namespace BoussinesqBlowup

/-- `x - x^3 / 3 ≤ arctan x` for `x ≥ 0`. -/
theorem self_sub_cube_le_arctan {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ arctan x := by
  have hmono : Monotone (fun x : ℝ ↦ arctan x - (x - x ^ 3 / 3)) := by
    apply monotone_of_deriv_nonneg
    · exact differentiable_arctan.sub (by fun_prop)
    · intro y
      have hd : deriv (fun x : ℝ ↦ arctan x - (x - x ^ 3 / 3)) y =
          1 / (1 + y ^ 2) - (1 - y ^ 2) := by
        cas
      rw [hd]
      have h1 : 0 < 1 + y ^ 2 := by positivity
      rw [sub_nonneg, le_div_iff₀ h1]
      nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  have h := hmono hx
  simp only [arctan_zero] at h
  norm_num at h
  linarith

/-- The hold control is close to `1 / G`: `1 / G - ψ₀^2 / (3 G^3) ≤ arctan(ψ₀ / G) / ψ₀ ≤ 1 / G` for
positive `ψ₀` and `G`. -/
theorem tilt_from_stretch {ψ₀ G : ℝ} (hψ : 0 < ψ₀) (hG : 0 < G) :
    1 / G - ψ₀ ^ 2 / (3 * G ^ 3) ≤ arctan (ψ₀ / G) / ψ₀ ∧ arctan (ψ₀ / G) / ψ₀ ≤ 1 / G := by
  have hx : 0 ≤ ψ₀ / G := by positivity
  constructor
  · rw [le_div_iff₀ hψ]
    have h := self_sub_cube_le_arctan hx
    calc (1 / G - ψ₀ ^ 2 / (3 * G ^ 3)) * ψ₀ = ψ₀ / G - (ψ₀ / G) ^ 3 / 3 := by ring
      _ ≤ arctan (ψ₀ / G) := h
  · rw [div_le_iff₀ hψ]
    have h := arctan_le_self hx
    calc arctan (ψ₀ / G) ≤ ψ₀ / G := h
      _ = 1 / G * ψ₀ := by field_simp

/-- `tan x ≤ 2 x` for `0 ≤ x ≤ 1`. -/
theorem tan_le_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : tan x ≤ 2 * x := by
  have hcos : (1 : ℝ) / 2 ≤ cos x := by cas
  have hcpos : 0 < cos x := by linarith
  have hsin : sin x ≤ x := sin_le h0
  rw [tan_eq_sin_div_cos, div_le_iff₀ hcpos]
  nlinarith

/-- The derivative of `y ↦ (min y 0)²` is `2 min x 0`. Energy estimates for negative parts use
it. -/
theorem hasDerivAt_min_zero_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (min y 0) ^ 2) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h : (fun y : ℝ ↦ (min y 0) ^ 2) =ᶠ[𝓝 x] fun y ↦ y ^ 2 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [min_eq_left (le_of_lt hy)]
    rw [min_eq_left hx.le]
    have := (hasDerivAt_pow 2 x)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
    exact this.congr_of_eventuallyEq h
  · subst hx
    rw [min_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 (fun c hc ↦ ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have e1 : (min (0 + h) 0) ^ 2 - (min (0 : ℝ) 0) ^ 2 - h • (0 : ℝ) = (min h 0) ^ 2 := by simp
    rw [e1, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    have h1 : |min h 0| ≤ |h| := by grind
    calc |min h 0| ^ 2 ≤ |h| ^ 2 := by gcongr
      _ = |h| * |h| := sq _
      _ ≤ c * |h| := by gcongr
  · have h : (fun y : ℝ ↦ (min y 0) ^ 2) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [min_eq_right (le_of_lt hy)]; ring
    rw [min_eq_right hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h

/-- `2 min θ 0 · w ≤ (min θ 0)² + (min w 0)²`, the step that closes the energy estimate for the
negative parts. -/
theorem two_mul_min_zero_mul_le_add_sq (θ w : ℝ) :
    2 * min θ 0 * w ≤ (min θ 0) ^ 2 + (min w 0) ^ 2 := by
  have h1 : min θ 0 ≤ 0 := min_le_right _ _
  have h2 : min w 0 ≤ w := min_le_left _ _
  have h3 : min θ 0 * (w - min w 0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (by linarith)
  nlinarith [sq_nonneg (min θ 0 - min w 0)]

end BoussinesqBlowup
