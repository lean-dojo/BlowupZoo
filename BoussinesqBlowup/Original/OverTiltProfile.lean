/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Reduced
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
import Mathlib.Topology.Sheaves.Init

/-!
# The hump profile

Bounds on the hump profile `bProfile σ D u = σ u (1 - u / D)^2` of the over-tilt phase: it is
nonnegative, positive inside `(0, D)`, and at most its peak value `4 σ D / 27`.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup

/-- The hump profile is nonnegative for `σ, u ≥ 0`. -/
theorem bProfile_nonneg {σv D u : ℝ} (hσ : 0 ≤ σv) (hu : 0 ≤ u) : 0 ≤ bProfile σv D u := by
  unfold bProfile
  positivity

/-- The hump profile is positive for `σ > 0` and `0 < u < D`. -/
theorem bProfile_pos {σv D u : ℝ} (hσ : 0 < σv) (hu : 0 < u) (huD : u < D) :
    0 < bProfile σv D u := by
  unfold bProfile
  have hD : 0 < D := lt_trans hu huD
  have h1 : 0 < 1 - u / D := by
    rw [sub_pos, div_lt_one hD]; exact huD
  positivity

/-- The hump profile is at most its peak `4 σ D / 27` on `[0, D]`. -/
theorem bProfile_le_bhat {σv D u : ℝ} (hσ : 0 ≤ σv) (hD : 0 < D) (hu0 : 0 ≤ u) (huD : u ≤ D) :
    bProfile σv D u ≤ 4 * σv * D / 27 := by
  unfold bProfile
  have hτ0 : 0 ≤ u / D := div_nonneg hu0 hD.le
  have hτ1 : u / D ≤ 1 := (div_le_one hD).mpr huD
  have key : (u / D) * (1 - u / D) ^ 2 ≤ 4 / 27 := by
    nlinarith [sq_nonneg (u / D - 1 / 3), hτ0, hτ1, mul_nonneg hτ0 (sq_nonneg (u / D - 1/3))]
  calc σv * u * (1 - u / D) ^ 2 = σv * D * ((u / D) * (1 - u / D) ^ 2) := by grind
    _ ≤ σv * D * (4 / 27) := by
        apply mul_le_mul_of_nonneg_left key; positivity
    _ = 4 * σv * D / 27 := by ring

end BoussinesqBlowup
