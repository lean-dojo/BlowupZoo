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
# The statement of the axisymmetric Euler blowup

The definitions in which the main theorem of the Euler proof is stated: the coordinates and partial
derivatives of `ℝ³` (`e3`, `pd3`, `pdt3`), divergence, advection and curl, the cylindrical radius,
the angular momentum, rotations about the vertical axis and axisymmetry, smooth compactly supported
forces `SmoothForce`, classical solutions of the forced Euler equations `ClassicalEuler`, the
Lipschitz solution class `InLipschitzClass3`, and the statement `Theorem01primeStatement`. The
Comparator challenge `ComparatorChallenges/EulerBlowup.lean` restates the definitions that its
theorem `euler_smooth_force_blowup` uses: `SmoothForce`, `R3`, the derivatives, the divergence,
advection and curl, `ClassicalEuler` and `InLipschitzClass3`. It does not restate the cylindrical
radius, the angular momentum, axisymmetry or `Theorem01primeStatement`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup
open BoussinesqBlowup

/-- An admissible force on `[0, T)`: `F` is smooth on `[0, T) × E`, vanishes outside a fixed ball at
all times, and each of its iterated derivatives is bounded there. -/
structure SmoothForce {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (F : ℝ × E → ℝ) : Prop where
  /-- The force is jointly smooth on [0,T) × E, with within derivatives at time zero. -/
  smooth : ContDiffOn ℝ ∞ F (Ico 0 T ×ˢ univ)
  /-- One spatial radius contains the support of every force slice for 0 ≤ t < T. -/
  support : ∃ Rball : ℝ, ∀ t ∈ Ico 0 T, ∀ x : E, Rball < ‖x‖ → F (t, x) = 0
  /-- For each order k, one finite constant bounds the k-th joint derivative within [0,T) × E
  uniformly in space and time. -/
  bounded : ∀ k : ℕ, ∃ M : ℝ, ∀ z ∈ Ico 0 T ×ˢ (univ : Set E),
    ‖iteratedFDerivWithin ℝ k F (Ico 0 T ×ˢ univ) z‖ ≤ M

/-- The Euclidean space `ℝ³`, as `EuclideanSpace ℝ (Fin 3)`. The coordinate `x 2` runs along the
axis of symmetry. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector `e3 i` of `R3`. -/
@[expose] def e3 (i : Fin 3) : R3 := EuclideanSpace.single i (1 : ℝ)
/-- The partial derivative `pd3 i g x` of `g` at `x` in the direction of the basis vector `e3 i`,
which is `0` where `g` is not differentiable. -/
@[expose] def pd3 (i : Fin 3) (g : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ g x (e3 i)
/-- The time derivative of `g` at `(t, x)`: the derivative of `τ ↦ g τ x` within `[0, ∞)`, one-sided
at `t = 0`. -/
@[expose] def pdt3 (g : ℝ → R3 → ℝ) (t : ℝ) (x : R3) : ℝ := derivWithin (fun τ ↦ g τ x) (Ici 0) t
/-- The divergence `∑ i, ∂ᵢuᵢ` of a vector field `u` on `R3` at `x`. -/
@[expose] def div3 (u : R3 → R3) (x : R3) : ℝ := ∑ i, pd3 i (fun y ↦ (u y) i) x
/-- The advective derivative `(u · ∇) g` of `g` along `u` at `x`. -/
@[expose] def advect3 (u : R3 → R3) (g : R3 → ℝ) (x : R3) : ℝ := ∑ i, (u x) i * pd3 i g x

/-- The curl of a vector field `u` on `R3` at `x`. -/
@[expose] def curl3 (u : R3 → R3) (x : R3) : R3 :=
  (pd3 1 (fun y ↦ (u y) 2) x - pd3 2 (fun y ↦ (u y) 1) x) • e3 0 +
  (pd3 2 (fun y ↦ (u y) 0) x - pd3 0 (fun y ↦ (u y) 2) x) • e3 1 +
  (pd3 0 (fun y ↦ (u y) 1) x - pd3 1 (fun y ↦ (u y) 0) x) • e3 2

/-- The distance `√(x₀² + x₁²)` of `x` from the axis of symmetry. -/
@[expose] def cylR (x : R3) : ℝ := Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2)

/-- The angular momentum `x₀ u₁(x) - x₁ u₀(x)` of `u` about the axis of symmetry at `x`. -/
@[expose] def angMom (u : R3 → R3) (x : R3) : ℝ := (x 0) * (u x) 1 - (x 1) * (u x) 0

/-- The rotation of `R3` by the angle `φ` about the axis of the coordinate `x 2`. -/
@[expose] def rotZ (φ : ℝ) (x : R3) : R3 :=
  (cos φ * x 0 - sin φ * x 1) • e3 0 + (sin φ * x 0 + cos φ * x 1) • e3 1 + (x 2) • e3 2

/-- A vector field is axisymmetric when it commutes with every rotation `rotZ φ` about the axis. -/
@[expose] def Axisymmetric (u : R3 → R3) : Prop := ∀ φ x, u (rotZ φ x) = rotZ φ (u x)

/-- A classical solution `(u, p)` on `[0, T)` of the forced incompressible Euler equations with
force `f`: smooth velocity and pressure, a divergence-free velocity of finite energy, and the
momentum equation at every point. -/
structure ClassicalEuler (T : ℝ) (u f : ℝ → R3 → R3) (p : ℝ → R3 → ℝ) : Prop where
  /-- Velocity is jointly smooth on [0,T) × ℝ³, with within regularity at time zero. -/
  smoothu : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ u z.1 z.2) (Ico 0 T ×ˢ univ)
  /-- Pressure is jointly smooth on [0,T) × ℝ³, with within regularity at time zero. -/
  smoothp : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ p z.1 z.2) (Ico 0 T ×ˢ univ)
  /-- The spatial velocity divergence vanishes pointwise for every 0 ≤ t < T. -/
  divFree : ∀ t ∈ Ico 0 T, ∀ x, div3 (u t) x = 0
  /-- The velocity has finite spatial L² energy at each time 0 ≤ t < T. -/
  finiteEnergy : ∀ t ∈ Ico 0 T, MemLp (u t) 2 volume
  /-- Each component satisfies the forced Euler momentum equation ∂t u + u·∇u + ∇p = f pointwise
  on [0,T) × ℝ³. -/
  equ : ∀ t ∈ Ico 0 T, ∀ x, ∀ i : Fin 3,
    pdt3 (fun τ y ↦ (u τ y) i) t x + advect3 (u t) (fun y ↦ (u t y) i) x + pd3 i (p t) x
      = (f t x) i

/-- The Lipschitz class on `[0, T']` for the forced Euler equations: `u` is locally Lipschitz with
bounded energy and gradient, divergence free almost everywhere, and a weak solution against
divergence-free test fields. -/
structure InLipschitzClass3 (T' : ℝ) (u f : ℝ → R3 → R3) : Prop where
  /-- Velocity is jointly locally Lipschitz on the closed strip [0,T′] × ℝ³. -/
  lip : LocallyLipschitzOn (Icc 0 T' ×ˢ univ) (fun z : ℝ × R3 ↦ u z.1 z.2)
  /-- One finite constant bounds the spatial velocity L² norm and its derivative norm uniformly
  for all times in [0,T′]. -/
  energyGrad : ∃ M, ∀ t ∈ Icc 0 T', MemLp (u t) 2 volume ∧
    (eLpNorm (u t) 2 volume).toReal ≤ M ∧ ∀ x, ‖fderiv ℝ (u t) x‖ ≤ M
  /-- At each time in [0,T′], the spatial velocity divergence vanishes almost everywhere. -/
  divFree : ∀ t ∈ Icc 0 T', ∀ᵐ x ∂(volume : Measure R3), div3 (u t) x = 0
  /-- Momentum holds against every smooth compactly supported divergence-free vector test field
  inside (0,T′) × ℝ³, with forcing f and no pressure term. -/
  solvesWeak : ∀ φ : ℝ × R3 → R3, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 T' ×ˢ univ → (∀ z : ℝ × R3, div3 (fun y ↦ φ (z.1, y)) z.2 = 0) →
    ∫ z : ℝ × R3, ∑ i : Fin 3,
      ( (u z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
        + ∑ j : Fin 3, (u z.1 z.2) i * (u z.1 z.2) j * pd3 j (fun y ↦ (φ (z.1, y)) i) z.2
        + (f z.1 z.2) i * (φ z) i ) = 0

/-- Finite-time blowup for the forced axisymmetric Euler equations. For every `r₀ > 0` there are
`T > 0`, a staircase `S` and an axisymmetric classical solution on `[0, T)` with a smooth force and
compactly supported initial velocity vanishing where `cylR x < r₀ / 2`, such that the gradient of
`angMom` reaches `S.A (S.stage τ) / 2` and the vorticity reaches `S.A (S.stage τ) / (2 r₀)` at every
time `τ`, the heights tend to infinity, the vorticity has an unbounded time integral, the change of
`angMom`, the vertical velocity and the radial velocity stay bounded, and the solution is in the
Lipschitz class and unique there up to every `T' < T`. -/
def Theorem01primeStatement : Prop :=
  ∀ r₀ : ℝ, 0 < r₀ →
  ∃ (T : ℝ) (_ : 0 < T) (S : Staircase T) (u f : ℝ → R3 → R3) (p : ℝ → R3 → ℝ),
    ClassicalEuler T u f p ∧ (∀ t ∈ Ico 0 T, Axisymmetric (u t)) ∧
    HasCompactSupport (u 0) ∧ (∀ x, cylR x < r₀ / 2 → u 0 x = 0) ∧
    (∀ i : Fin 3, SmoothForce T (fun z ↦ (f z.1 z.2) i)) ∧
    (∀ τ ∈ Ico 0 T, ∃ x, ‖fderiv ℝ (angMom (u τ)) x‖ ≥ S.A (S.stage τ) / 2) ∧
    (∀ τ ∈ Ico 0 T, ∃ x, ‖curl3 (u τ) x‖ ≥ S.A (S.stage τ) / (2 * r₀)) ∧
    Tendsto (fun τ ↦ S.A (S.stage τ)) (𝓝[<] T) atTop ∧
    (∀ M : ℝ, ∃ T' ∈ Ico 0 T, ∃ g : ℝ → ℝ, (∀ τ ∈ Icc 0 T', 0 ≤ g τ ∧ ∃ x, ‖curl3 (u τ) x‖ ≥ g τ) ∧
        IntervalIntegrable g volume 0 T' ∧ ∫ τ in (0 : ℝ)..T', g τ ≥ M) ∧
    (∃ M, ∀ τ ∈ Ico 0 T, ∀ x, |angMom (u τ) x - angMom (u 0) x| ≤ M ∧ |(u τ x) 2| ≤ M ∧
        |((x 0) * (u τ x) 0 + (x 1) * (u τ x) 1)| ≤ M * cylR x) ∧
    (∀ T' < T, 0 < T' → InLipschitzClass3 T' u f) ∧
    (∀ T' < T, 0 < T' → ∀ u', InLipschitzClass3 T' u' f → u' 0 = u 0 →
        ∀ t ∈ Icc 0 T', u' t = u t)

/-- The `k`-th component of `∑ a i • e3 i` is `a k`. -/
theorem sum_smul_e3_apply (a : Fin 3 → ℝ) (k : Fin 3) : (∑ i : Fin 3, a i • e3 i : R3) k = a k := by
  fin_cases k <;> simp [e3, Fin.sum_univ_three]

end EulerBlowup
