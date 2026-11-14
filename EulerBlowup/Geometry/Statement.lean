/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Ring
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
# The strengthened ring theorem

`Theorem01primeStatement'` is the form of the Euler blowup theorem that the ring construction
proves for every ring radius `r₀ > 0`. It contains every clause of `Theorem01primeStatement`
together with support clauses: the initial velocity and the flow outside the torus of tube radius
`r₀ / 4 + r₀ / 10 ^ 7`, a nonzero initial angular momentum, a force that vanishes near the axis and
outside a larger torus, and readout points inside the torus. The Comparator theorem
`euler_smooth_force_blowup` is read off it at `r₀ = 1`. Book chapter 14, "The Euler theorem",
reads it clause by clause.

## The step: the ring, the meridional half-plane and the statement

The first step of the ring construction fixes the objects that every later step uses: the ring and
its meridional coordinates, the axisymmetric lift to space, the interface of the velocity laws, the
force ledger of the layers, and the statement that the construction proves.

### Main definitions of the step

* `EulerBlowup.Ring.RingGeom`: a circle of radius `r₀` at height `z₀`, with a core disc of radius
  `R₀` in the meridional half-plane.
* `EulerBlowup.Ring.merid` and `EulerBlowup.Ring.liftAxi`: the meridional coordinates of a point of
  space (slot 0 axial, slot 1 radial), and the axisymmetric field on `R3` of a swirl and a stream
  function.
* `EulerBlowup.Ring.kappaEff`: the effective buoyancy `2 Γ̄ / r³` of a background swirl `Γ̄`.
* `EulerBlowup.Ring3D.KaxiFacts`: the interface of a velocity law `K` on the half-plane: `K f` has
  vorticity `f` and divergence `-(K f)_r / r`.
* `EulerBlowup.Ring.Theorem01primeStatement'`: the Euler blowup theorem at a ring radius `r₀ > 0`,
  with support clauses for the initial velocity, the flow and the force, a nonzero initial angular
  momentum and readout points inside the torus.

### Main results of the step

* `EulerBlowup.Ring.Tower.sum_fGamma_eq` and `EulerBlowup.Ring.Tower.sum_fOmega_eq`: the swirl and
  vorticity leftovers of the layers add up to the residual of the whole swirl and of the whole
  vorticity, with the torque of the whole swirl.

### How the step works

An axisymmetric flow with swirl is read on the meridional half-plane around the ring, in the
coordinates `(z - z₀, r - r₀)`. There the swirl `Γ` is transported by the flow and acts on the
vorticity through the torque `r⁻³ ∂_z Γ²`, as the temperature acts on the vorticity of the planar
Boussinesq system; over a background swirl `Γ̄` the coefficient is the effective buoyancy
`kappaEff`. The vorticity also carries the stretching term `(v_r / r) ω`. So the planar layers of
`BoussinesqBlowup` are placed in the half-plane, and the residuals of the designed fields are
charged to the layers one at a time.

`EulerBlowup.Geometry.Objects` holds the ring, the coordinates, the lift and the effective buoyancy;
`EulerBlowup.Geometry.Merid` the half-plane operators, the residuals of a pair `(Γ, ω)` and
`KaxiFacts`; `EulerBlowup.Geometry.Statement` the statement; and `EulerBlowup.Geometry.Ledger` the
force ledger `fGamma`, `fOmega` and `rSteer`.

### Earlier and later steps

Geometry takes the definitions of the statement from `EulerBlowup.Ring` and the planar objects of
`BoussinesqBlowup`. Every later step uses its objects. `EulerBlowup/Ring3D/` proves
`Theorem01primeStatement'` and gives `KaxiFacts` the velocity law `EulerBlowup.Ring3D.Kaxi`
(`EulerBlowup.Ring3D.kaxiFacts`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup

/-- For every ring radius `r₀ > 0` there are a time `T > 0`, a staircase `S` of heights `A` tending
to infinity before `T`, and an axisymmetric classical Euler solution `u` with smooth axisymmetric
force `f` and pressure `p` on `[0, T)`, such that: `u 0` has compact support and vanishes where
`r < r₀ / 2` and outside the torus of tube radius `r₀ / 4 + r₀ / 10 ^ 7` around the circle of radius
`r₀`, where the angular momentum and vorticity of `u t` vanish at all times. The initial angular
momentum is somewhere nonzero, `f` vanishes near the axis and outside the torus of tube radius
`3 r₀ / 4 + r₀ / 10 ^ 7`. At every time some point of the inner torus has angular-momentum
gradient at least `A / 2`, and some point of it has vorticity at least `A / (2 r₀)`.

The vorticity has an unbounded time integral: for every `M` there are `T' < T` and a nonnegative
integrable `g` on `[0, T']`, below `|curl u τ|` at some point at each time, with integral at least
`M`. The change of the angular momentum, the axial velocity and the radial velocity stay bounded,
and on every `[0, T']` with `T' < T` the solution lies in the Lipschitz class and is the only field
in that class with its force and initial value. -/
@[expose] def Theorem01primeStatement' : Prop :=
  ∀ r₀ : ℝ, 0 < r₀ →
  ∃ (T : ℝ) (_ : 0 < T) (S : Staircase T) (u f : ℝ → R3 → R3) (p : ℝ → R3 → ℝ),
    ClassicalEuler T u f p ∧ (∀ t ∈ Ico 0 T, Axisymmetric (u t)) ∧
    HasCompactSupport (u 0) ∧ (∀ x, cylR x < r₀ / 2 → u 0 x = 0) ∧
    (∀ x, (r₀ / 4 + r₀ / 10 ^ 7) ^ 2 < (cylR x - r₀) ^ 2 + (x 2) ^ 2 → u 0 x = 0) ∧
    (∀ t ∈ Ico 0 T, ∀ x, (r₀ / 4 + r₀ / 10 ^ 7) ^ 2 < (cylR x - r₀) ^ 2 + (x 2) ^ 2 →
      angMom (u t) x = 0 ∧ curl3 (u t) x = 0) ∧
    (∃ x, angMom (u 0) x ≠ 0) ∧
    (∀ i : Fin 3, SmoothForce T (fun z ↦ (f z.1 z.2) i)) ∧
    (∃ δ > 0, ∀ t ∈ Ico 0 T, ∀ x, cylR x < δ → f t x = 0) ∧
    (∀ t ∈ Ico 0 T, Axisymmetric (f t)) ∧
    (∀ t ∈ Ico 0 T, ∀ x, (3 * r₀ / 4 + r₀ / 10 ^ 7) ^ 2 < (cylR x - r₀) ^ 2 +
      (x 2) ^ 2 → f t x = 0) ∧
    (∀ τ ∈ Ico 0 T, ∃ x, (cylR x - r₀) ^ 2 + (x 2) ^ 2 ≤ (r₀ / 4 + r₀ / 10 ^ 7) ^ 2 ∧
      ‖fderiv ℝ (angMom (u τ)) x‖ ≥ S.A (S.stage τ) / 2) ∧
    (∀ τ ∈ Ico 0 T, ∃ x, (cylR x - r₀) ^ 2 + (x 2) ^ 2 ≤ (r₀ / 4 + r₀ / 10 ^ 7) ^ 2 ∧
      ‖curl3 (u τ) x‖ ≥ S.A (S.stage τ) / (2 * r₀)) ∧
    Tendsto (fun τ ↦ S.A (S.stage τ)) (𝓝[<] T) atTop ∧
    (∀ M : ℝ, ∃ T' ∈ Ico 0 T, ∃ g : ℝ → ℝ, (∀ τ ∈ Icc 0 T', 0 ≤ g τ ∧ ∃ x, ‖curl3 (u τ) x‖ ≥ g τ) ∧
        IntervalIntegrable g volume 0 T' ∧ ∫ τ in (0 : ℝ)..T', g τ ≥ M) ∧
    (∃ M, ∀ τ ∈ Ico 0 T, ∀ x, |angMom (u τ) x - angMom (u 0) x| ≤ M ∧ |(u τ x) 2| ≤ M ∧
        |((x 0) * (u τ x) 0 + (x 1) * (u τ x) 1)| ≤ M * cylR x) ∧
    (∀ T' < T, 0 < T' → InLipschitzClass3 T' u f) ∧
    (∀ T' < T, 0 < T' → ∀ u', InLipschitzClass3 T' u' f → u' 0 = u 0 →
        ∀ t ∈ Icc 0 T', u' t = u t)

end EulerBlowup.Ring
