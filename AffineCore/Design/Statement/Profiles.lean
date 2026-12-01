/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Schedule
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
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
# Derivative bounds for the six profiles

`ProfileBounds` holds a bound for the derivative of every order of each of the six profiles of a
design: the time step `η`, the kick bump `η₂`, the wave profile `F`, the envelope bump `f`, the
mass one bump `φ₀` and the stream function `H`. `ProfileBounds.Holds` says the bounds are valid,
increasing in the order and nonnegative, and `ProfileBounds.HoldsInhabited` is the leaf that every
admissible design has such bounds. Its proof uses only smoothness and the shape of each profile,
and no bound is computed.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

/-- One bound for each order of derivative of each of the six profiles of a design. -/
structure ProfileBounds where

  /-- Bound on the `n`-th derivative of the smooth time step `η`. -/
  etaN : ℕ → ℝ

  /-- Bound on the `n`-th derivative of the kick bump `η₂`. -/
  eta2N : ℕ → ℝ

  /-- Bound on the `n`-th derivative of the periodic wave profile `F`. -/
  FN : ℕ → ℝ

  /-- Bound on the `n`-th derivative of the envelope bump `f`. -/
  fN : ℕ → ℝ

  /-- Bound on the `n`-th derivative of the radial bump `φ₀` of mass one. -/
  phi0N : ℕ → ℝ

  /-- Bound on the `n`-th derivative of the stream function profile `H` of the base rotation. -/
  HN : ℕ → ℝ

namespace ProfileBounds

/-- The bounds hold for the profiles of the design `P`: for every order `n` the `n`-th derivative
of each profile is bounded everywhere by the matching entry, and each sequence of bounds is
monotone in `n` and nonnegative. -/
@[expose] def Holds (P : DesignParams) (B : ProfileBounds) : Prop :=
  (∀ n : ℕ, ∀ t : ℝ, ‖iteratedDeriv n P.eta t‖ ≤ B.etaN n) ∧
  (∀ n : ℕ, ∀ t : ℝ, ‖iteratedDeriv n P.eta2 t‖ ≤ B.eta2N n) ∧
  (∀ n : ℕ, ∀ s : ℝ, ‖iteratedDeriv n P.F s‖ ≤ B.FN n) ∧
  (∀ n : ℕ, ∀ x : R2, ‖iteratedFDeriv ℝ n P.fBump x‖ ≤ B.fN n) ∧
  (∀ n : ℕ, ∀ x : R2, ‖iteratedFDeriv ℝ n P.phi0 x‖ ≤ B.phi0N n) ∧
  (∀ n : ℕ, ∀ x : R2, ‖iteratedFDeriv ℝ n P.H x‖ ≤ B.HN n) ∧
  Monotone B.etaN ∧ Monotone B.eta2N ∧ Monotone B.FN ∧ Monotone B.fN ∧ Monotone B.phi0N ∧
    Monotone B.HN ∧
  (∀ n : ℕ, 0 ≤ B.etaN n ∧ 0 ≤ B.eta2N n ∧ 0 ≤ B.FN n ∧ 0 ≤ B.fN n ∧ 0 ≤ B.phi0N n ∧ 0 ≤ B.HN n)

/-- Leaf: every admissible design has a family of profile bounds that holds. -/
@[expose]
def HoldsInhabited : Prop := ∀ P : DesignParams, P.Admissible → ∃ B : ProfileBounds, B.Holds P

end ProfileBounds

end AffineCore
