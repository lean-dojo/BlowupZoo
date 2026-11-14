/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.CascadeClasses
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
# Operators of the two-scale expansion

The operators that appear when the transport and the Laplacian of a two-scale field are written in
the variables `(t, s, a)`: the slow derivative `dperp` along `p^⊥ = Mat2.perp p`, the
fast-slow Jacobian `Js`, the slow Jacobian `brA`, the mixed term `D1` and the slow Laplacian
`DeltaM` of a metric, and `natural`, which evaluates a function of `(t, s, a)` at the phase
`s = N ⟨ζ(t), x⟩` and the slow variable `a = M⁻¹(t) x`. The level sources of
`AffineCore.Cascade.Statement.LevelOps` are built from them.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.CascadeClasses

/-- The direction of `P3` that moves only the slow variable, by `v`. -/
@[expose] def dirA (v : EuclideanSpace ℝ (Fin 2)) : P3 := ((0 : ℝ), (0 : ℝ), v)

/-- The slow derivative of `φ` along `p^⊥`. -/
@[expose]
def dperp (p : EuclideanSpace ℝ (Fin 2)) (φ : P3 → ℝ) : P3 → ℝ := dd (dirA (Mat2.perp p)) φ

/-- The fast-slow Jacobian `∂_s Ψ ∂_{p⊥} Φ - ∂_s Φ ∂_{p⊥} Ψ`. -/
@[expose] def Js (p : EuclideanSpace ℝ (Fin 2)) (Ψ Φ : P3 → ℝ) : P3 → ℝ :=
  fun x ↦ dd Ltr.s.vec Ψ x * dperp p Φ x - dd Ltr.s.vec Φ x * dperp p Ψ x

/-- The slow Jacobian `∇_a^⊥ Ψ · ∇_a Φ = -∂_{a₁} Ψ ∂_{a₀} Φ + ∂_{a₀} Ψ ∂_{a₁} Φ`. -/
@[expose] def brA (Ψ Φ : P3 → ℝ) : P3 → ℝ :=
  fun x ↦ -(dd (Ltr.a 1).vec Ψ x * dd (Ltr.a 0).vec Φ x) + dd (Ltr.a 0).vec Ψ x *
    dd (Ltr.a 1).vec Φ x

/-- The mixed part `2 (c₀(t) ∂_{a₀} ∂_s Ψ + c₁(t) ∂_{a₁} ∂_s Ψ)` of the Laplacian, with
coefficients `cp`. -/
@[expose] def D1 (cp : Fin 2 → ℝ → ℝ) (Ψ : P3 → ℝ) : P3 → ℝ :=
  fun x ↦ 2 * (cp 0 x.1 * dd (Ltr.a 0).vec (dd Ltr.s.vec Ψ) x
    + cp 1 x.1 * dd (Ltr.a 1).vec (dd Ltr.s.vec Ψ) x)

/-- The slow Laplacian `∑ₖₗ C_kl(t) ∂_{a_k} ∂_{a_l} Ψ` with metric coefficients `Cm`. -/
@[expose] def DeltaM (Cm : Fin 2 → Fin 2 → ℝ → ℝ) (Ψ : P3 → ℝ) : P3 → ℝ :=
  fun x ↦ ∑ k : Fin 2, ∑ l : Fin 2, Cm k l x.1 * dd (Ltr.a k).vec (dd (Ltr.a l).vec Ψ) x

/-- The function `x ↦ Φ(t, N ⟨ζ(t), x⟩, M⁻¹(t) x)` of time and space read off a function of
`(t, s, a)`. -/
@[expose] def natural (N : ℝ) (zeta : ℝ → EuclideanSpace ℝ (Fin 2))
    (Minv : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) (Φ : P3 → ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun z ↦ Φ (z.1, N * inner ℝ (zeta z.1) z.2, Minv z.1 z.2)

end AffineCore.CascadeClasses
