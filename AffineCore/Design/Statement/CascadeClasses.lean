/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Mat2
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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
# Function classes for the cascade

We set up the variables and function classes in which the levels of a layer live. A point of `P3` is
`(t, s, a)`: time, the fast phase `s` and the slow variable `a = M⁻¹ x` in the plane. Derivatives
are taken along words of letters `Ltr`, and a `Frame` prices a word by `wcost`, a factor `Π` for
each time letter and `ℓ⁻¹` for each slow letter, with phase letters free.

`YBnd`, `YMem` and `Y0Mem` are the classes of smooth level functions, `2π` periodic in the phase,
whose derivatives obey these weighted bounds, supported in the tube `|a| ≤ ℓ`, zero before the
planting time and, for `Y0Mem`, of zero mean in the phase. `TMem` is the matching class of time
coefficients, `Scales` adds the frequency and the rate scale of a layer, and `PrePropagator`
describes the propagator of a linear system `y' = A(t) y`. The phase operators `smean`, `Pne` and
`sAnti` take the mean in the phase, remove it, and invert `∂_s` on functions of zero mean.
-/

public section

noncomputable section
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff Topology

namespace AffineCore.CascadeClasses

/-- Points `(t, s, a)` of the cascade variables: time, the fast phase and the slow position in the
plane. -/
abbrev P3 := ℝ × ℝ × EuclideanSpace ℝ (Fin 2)

/-- Letters of a derivative word: `t` for time, `s` for the phase and `a k` for the slow
direction `k`. -/
inductive Ltr where
  /-- The time letter. -/
  | t : Ltr
  /-- The phase letter. -/
  | s : Ltr
  /-- The slow letter in direction `k`. -/
  | a : Fin 2 → Ltr
deriving DecidableEq

namespace Ltr

/-- The unit direction of `P3` along which a letter differentiates. -/
@[expose] def vec : Ltr → P3
  | t => ((1 : ℝ), (0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
  | s => ((0 : ℝ), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
  | a k => ((0 : ℝ), (0 : ℝ), BoussinesqBlowup.e k)

/-- Whether a letter is the time letter. -/
@[expose] def isT : Ltr → Bool
  | t => true
  | _ => false

/-- Whether a letter is a slow letter `a k`. -/
@[expose] def isA : Ltr → Bool
  | a _ => true
  | _ => false

end Ltr

/-- The number of time letters in a word. -/
@[expose] def nt (w : List Ltr) : ℕ := w.countP (fun l ↦ l.isT)

/-- The number of slow letters in a word. -/
@[expose] def na (w : List Ltr) : ℕ := w.countP (fun l ↦ l.isA)

/-- The derivative of `φ` at `x` in the direction `v`. -/
@[expose]
def dd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : P3) (φ : P3 → E) (x : P3) : E :=
  fderiv ℝ φ x v

/-- The iterated directional derivative of `φ` along a word, the first letter taken last. -/
@[expose]
def iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] : List Ltr → (P3 → E) → (P3 → E)
  | [], φ => φ
  | l :: w, φ => dd l.vec (iter w φ)

/-- The shift by one period `2π` in the phase. -/
@[expose] def sPer : P3 := ((0 : ℝ), 2 * π, (0 : EuclideanSpace ℝ (Fin 2)))

/-- The point `x` with its phase replaced by `σ`. -/
@[expose] def sAt (x : P3) (σ : ℝ) : P3 := (x.1, σ, x.2.2)

/-- `φ` is `2π` periodic in the phase. -/
@[expose] def SPeriodic {E : Type} (φ : P3 → E) : Prop :=
  ∀ x, φ (x + sPer) = φ x

/-- `φ` does not depend on the phase. -/
@[expose] def SIndep {E : Type} (φ : P3 → E) : Prop :=
  ∀ x σ, φ (sAt x σ) = φ x

/-- The mean of `φ` over one period of the phase, at fixed time and slow variable. -/
@[expose] def smean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : P3 → E)
    (x : P3) : E :=
  (2 * π)⁻¹ • ∫ σ in (0 : ℝ)..2 * π, φ (sAt x σ)

/-- The part of `φ` with zero phase mean, `φ - smean φ`. -/
@[expose] def Pne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : P3 → E)
    (x : P3) : E :=
  φ x - smean φ x

/-- The average `(2π)⁻¹ ∫₀^{2π} (π - u) φ(x - u e_s) du`. For `φ` smooth and `2π` periodic in
the phase this is the antiderivative in `s` of `φ - smean φ` with zero mean. -/
@[expose] def sAnti {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : P3 → E)
    (x : P3) : E :=
  (2 * π)⁻¹ • ∫ u in (0 : ℝ)..2 * π, (π - u) • φ (x - u • Ltr.s.vec)

/-- The time frame of one layer: the start `t0` of the time domain, the planting time `tin`, the
end `Tstar`, the tube radius `ell`, the gauge `piL` paid for each time derivative, and a weight
`wt` in `(0, 1]` on `[tin, Tstar)`. -/
structure Frame where

  /-- Start of the open time domain `(t0, Tstar)`. -/
  t0 : ℝ

  /-- Planting time of the layer. -/
  tin : ℝ

  /-- End of the time interval. -/
  Tstar : ℝ

  /-- Radius `ℓ` of the tube in the slow variable. -/
  ell : ℝ

  /-- The gauge `Π` paid for each time derivative. -/
  piL : ℝ

  /-- Weight in time of the amplitude bounds. -/
  wt : ℝ → ℝ

  /-- The time domain starts before the planting time. -/
  t0_lt_tin : t0 < tin

  /-- The planting time is before `Tstar`. -/
  tin_lt_Tstar : tin < Tstar

  /-- The tube radius is positive. -/
  ell_pos : 0 < ell

  /-- The gauge is at least one. -/
  one_le_piL : 1 ≤ piL

  /-- A slow derivative costs at most a time derivative, `ℓ⁻¹ ≤ Π`. -/
  ellInv_le_piL : ell⁻¹ ≤ piL

  /-- The interval `[tin, Tstar)` has length at most `Π`. -/
  length_le_piL : Tstar - tin ≤ piL

  /-- The weight is positive on `[tin, Tstar)`. -/
  wt_pos : ∀ t ∈ Set.Ico tin Tstar, 0 < wt t

  /-- The weight is at most one on `[tin, Tstar)`. -/
  wt_le_one : ∀ t ∈ Set.Ico tin Tstar, wt t ≤ 1

namespace Frame

/-- The time interval `[tin, Tstar)` on which the bounds are asked. -/
@[expose] def I (D : Frame) : Set ℝ := Ico D.tin D.Tstar

/-- The open time domain `(t0, Tstar)` on which smoothness is asked. -/
@[expose] def cdom (D : Frame) : Set ℝ := Ioo D.t0 D.Tstar

/-- The points of `P3` whose time lies in `(t0, Tstar)`. -/
@[expose] def slab (D : Frame) : Set P3 := {x | D.t0 < x.1 ∧ x.1 < D.Tstar}

/-- The price of a derivative word: `Π` for each time letter and `ℓ⁻¹` for each slow letter. -/
@[expose] def wcost (D : Frame) (w : List Ltr) : ℝ := D.piL ^ nt w * D.ell⁻¹ ^ na w

end Frame

/-- `φ` is smooth on the slab and `2π` periodic in the phase, and for `t ∈ [tin, Tstar)` and
`|a| ≤ ℓ` every derivative word `w` of length at most `n` gives `|∂_w φ| ≤ A ρ(t) wcost w`. -/
structure YBnd (D : Frame) (ρ : ℝ → ℝ) (A : ℝ) (n : ℕ) (φ : P3 → ℝ) : Prop where
  /-- Smooth on the slab. -/
  smooth : ContDiffOn ℝ ∞ φ D.slab
  /-- `2π` periodic in the phase. -/
  periodic : SPeriodic φ
  /-- The weighted derivative bounds up to order `n` on the tube. -/
  bound : ∀ w : List Ltr, w.length ≤ n → ∀ x : P3, x.1 ∈ D.I → ‖x.2.2‖ ≤ D.ell →
    |iter w φ x| ≤ A * ρ x.1 * D.wcost w

/-- The level class: `YBnd` together with support in the tube `|a| ≤ ℓ` and vanishing up to the
planting time. -/
structure YMem (D : Frame) (ρ : ℝ → ℝ) (A : ℝ) (n : ℕ) (φ : P3 → ℝ) : Prop
    extends YBnd D ρ A n φ where
  /-- `φ` vanishes outside the tube `|a| ≤ ℓ`. -/
  suppA : ∀ x : P3, D.ell < ‖x.2.2‖ → φ x = 0
  /-- `φ` vanishes for `t ≤ tin`. -/
  vanish : ∀ x : P3, x.1 ≤ D.tin → φ x = 0

/-- `YMem` with zero phase mean on the slab, the class of the stream levels. -/
structure Y0Mem (D : Frame) (ρ : ℝ → ℝ) (A : ℝ) (n : ℕ) (φ : P3 → ℝ) : Prop
    extends YMem D ρ A n φ where
  /-- The phase mean of `φ` vanishes on the slab. -/
  mean_zero : ∀ x ∈ D.slab, smean φ x = 0

/-- The class of time coefficients: `c` is smooth on `(t0, Tstar)` and its `b`-th derivative is at
most `A ρ(t) Π^b` on `[tin, Tstar)` for every `b ≤ n`. -/
structure TMem (D : Frame) (ρ : ℝ → ℝ) (A : ℝ) (n : ℕ) (c : ℝ → ℝ) : Prop where
  /-- Smooth on the time domain. -/
  smooth : ContDiffOn ℝ ∞ c D.cdom
  /-- The derivative bounds up to order `n`. -/
  bound : ∀ b : ℕ, b ≤ n → ∀ t ∈ D.I, |iteratedDeriv b c t| ≤ A * ρ t * D.piL ^ b

/-- `φ` vanishes on the slab wherever `|a| < ℓ / 2`, the flat core of the envelope. -/
@[expose] def FlatCore (D : Frame) {E : Type} [Zero E] (φ : P3 → E) : Prop :=
  ∀ x ∈ D.slab, ‖x.2.2‖ < D.ell / 2 → φ x = 0

/-- A `Frame` together with the frequency `N`, the rate scale `sigma`, the tower exponent `Q`, an
amplitude bound `Ystar` and a unit vector `p`, under the size relations the cascade uses:
`1 ≤ σ ≤ Π ≤ N^(5/Q)`, `201 ≤ Q` and `ℓ N + 1 ≤ N`. -/
structure Scales extends Frame where

  /-- The frequency of the layer. -/
  N : ℝ

  /-- The rate scale `σ`, the square root of the gradient of the ramp the layer grows on. -/
  sigma : ℝ

  /-- The tower exponent. -/
  Q : ℝ

  /-- The bound on the amplitude of the layer. -/
  Ystar : ℝ

  /-- The unit vector `p` that gives the covector of the layer, `ζ = M⁻ᵀ p`. -/
  p : EuclideanSpace ℝ (Fin 2)

  /-- `p` is a unit vector. -/
  norm_p : ‖p‖ = 1

  /-- `N > 1`. -/
  one_lt_N : 1 < N

  /-- `σ ≥ 1`. -/
  one_le_sigma : 1 ≤ sigma

  /-- `σ ≤ Π`. -/
  sigma_le_piL : sigma ≤ piL

  /-- The gauge is a small power of the frequency. -/
  piL_le_N_rpow : piL ≤ N ^ ((5 : ℝ) / Q)

  /-- `Q ≥ 201`. -/
  Q_ge : (201 : ℝ) ≤ Q

  /-- `Y* > 0`. -/
  Ystar_pos : 0 < Ystar

  /-- `ℓ N + 1 ≤ N`. -/
  ell_N : ell * N + 1 ≤ N

/-- `R t τ` is the propagator of `y' = A(t) y` on `(t0, Tstar)`: jointly smooth, the identity at
`t = τ`, a solution in `t`, and composing as `R t u ∘ R u τ = R t τ`. -/
structure PrePropagator (D : Frame) (Acoef : ℝ → Mat2) (R : ℝ → ℝ → Mat2) : Prop where
  /-- `R` is jointly smooth. -/
  smoothR : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R p.1 p.2) (D.cdom ×ˢ D.cdom)
  /-- `R(τ, τ)` is the identity. -/
  init : ∀ τ ∈ D.cdom, R τ τ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  /-- `∂_t R(t, τ) = A(t) R(t, τ)`. -/
  eqn : ∀ τ ∈ D.cdom, ∀ t ∈ D.cdom, HasDerivAt (fun t' ↦ R t' τ) ((Acoef t).comp (R t τ)) t
  /-- The cocycle law. -/
  cocycle : ∀ τ ∈ D.cdom, ∀ u ∈ D.cdom, ∀ t ∈ D.cdom, (R t u).comp (R u τ) = R t τ

end AffineCore.CascadeClasses
