/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Hypotheses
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The quarter turn

The planar objects in which a child layer is described relative to its parent: the quarter turn
`rotJ` with `J(a, b) = (-b, a)`, its matrix `Jmat`, and the linear velocity field `linVel D` of a
constant gradient `D`.

`rotJ_eq_Jrot` checks that the quarter turn agrees with `Jrot` of the Biot-Savart law and with the
linear flow of `Jmat`. Chapter 03 of the book derives the child's equations for `k`, `c`, `Θ` and
`Ω` in the frame that turns with the parent.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff

namespace BoussinesqBlowup.Frame

/-- The quarter turn counterclockwise, `J ξ = (-ξ 1, ξ 0)`. -/
@[expose] def rotJ (ξ : R2) : R2 := !₂[-(ξ 1), ξ 0]

/-- The matrix of the quarter turn, with rows `(0, -1)` and `(1, 0)`. -/
def Jmat : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- The linear velocity field `x ↦ D x` of a constant velocity gradient `D`. -/
def linVel (D : Matrix (Fin 2) (Fin 2) ℝ) (x : R2) : R2 := Matrix.toEuclideanLin D x

/-- The quarter turn `rotJ` is the same map as `Jrot`, and it is the linear flow of the matrix
`Jmat`. -/
theorem rotJ_eq_Jrot (ξ : R2) : rotJ ξ = Jrot ξ ∧ linVel Jmat ξ = rotJ ξ := by
  constructor
  · ext i; fin_cases i <;> simp [Jrot, rotJ, e]
  · ext i; fin_cases i <;> simp [linVel, Jmat, rotJ, Matrix.toEuclideanLin, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]

end BoussinesqBlowup.Frame
