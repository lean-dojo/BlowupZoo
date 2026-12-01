/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Main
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
# The initial datum of Theorem 1

The data of Theorem 1 of Alpöge–Buckmaster over the plane `R2` of the shared Boussinesq library:
the frequency `datumN0 A₀ = ⌈√A₀ / 2⌉`, the radial cutoffs `IsRadialCutoff`, the layered initial
temperature `thetaIn` and the zero initial velocity `uIn`. These are the twins of the definitions
in `AffineCore.External` that the trusted statement uses, and the construction starts from them.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

/-- The frequency `N₀ = ⌈√A₀ / 2⌉` of the initial sine layering, a natural number. -/
@[expose] def datumN0 (A₀ : ℝ) : ℕ := ⌈Real.sqrt A₀ / 2⌉₊

/-- Admissible cutoffs of the datum: `χ₀` is smooth, compactly supported, a function of `|x|` only,
and equal to `1` on the disc `|x| < 2`. -/
@[expose] def IsRadialCutoff (χ₀ : R2 → ℝ) : Prop :=
  ContDiff ℝ ∞ χ₀ ∧ HasCompactSupport χ₀ ∧ (∀ x y : R2, ‖x‖ = ‖y‖ → χ₀ x = χ₀ y) ∧
    ∀ x : R2, ‖x‖ < 2 → χ₀ x = 1

/-- The initial temperature `θ_in(x) = -(A₀ / N₀) sin(N₀ x₁) χ₀(x)`, a sine layering in the
vertical coordinate `x 1` cut off by `χ₀`. For `A₀ ≥ 1` and an admissible cutoff its gradient at
the origin is `-A₀ e₁`, warm fluid under cold. -/
@[expose] def thetaIn (A₀ : ℝ) (χ₀ : R2 → ℝ) (x : R2) : ℝ :=
  -(A₀ / (datumN0 A₀ : ℝ)) * Real.sin ((datumN0 A₀ : ℝ) * x 1) * χ₀ x

/-- The initial velocity, identically zero: the fluid starts at rest. -/
@[expose] def uIn : R2 → R2 := fun _ ↦ 0

end AffineCore
