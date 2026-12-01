/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.R3.ProblemStatement
import NavierStokes.Analysis.Periodic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Order.Field
import Questions.NavierStokes

/-!
# Velocities that are linear in space: unforced flows that blow up, without finite energy

## Motivation

Question `unforced` (from Hou's second question): what must be given up to get a blowup without
a force? Theorem 1.1 asks for compact support and finite energy. This module gives up both and
shows what the unforced equations allow without them: smooth flows from rest whose speed is
unbounded at the time `1`, at every viscosity. The thought experiment is `relax`, with the
option of infinite energy.

## The idea

A velocity that is linear in space, `u(t, x) = M(t) x`, has zero Laplacian, so the viscosity
does not act on it. Its acceleration along the flow is linear in space as well, with the matrix
`M' + M²`, and a linear field is a gradient exactly when its matrix is symmetric. So if
`M' + M²` is symmetric, a quadratic pressure balances the acceleration, and if `M` has trace
zero the field is divergence free. Then the unforced equations hold exactly, for every
viscosity. A family `M(t) = λ(t) A` with a fixed symmetric matrix `A` of trace zero is of this
kind for every amplitude `λ`, in particular for an amplitude that vanishes at the time `0` and
tends to infinity at the time `1`. The price: where it does not vanish, such a field is not
square integrable and has no compact support, and its pressure is a quadratic polynomial in
space.

In Lean: for every family of matrices `M` that is differentiable at `t`, the pair
`u(t, x) = M(t) x`, `p(t, x) = -(1/2) ⟪x, (M'(t) + M(t)²) x⟫` has, for every real `ν` (`ν = 0`,
the Euler equations, included), the residual `(1/2) (B - Bᵀ) x` with `B = M'(t) + M(t)²`, in the
sense of `NavierStokesR3.ProblemStatement.navierStokesResidual ν`, and the divergence
`tr M(t)`. So if `M` has trace zero and `M' + M²` is symmetric, the unforced equations hold
exactly, at every viscosity. The symmetry condition holds for every differentiable family of
symmetric matrices (every history of an irrotational strain) and for every constant `M` with
`M²` symmetric. For `M` of trace zero, in terms of the symmetric part `S` of `M` and of the
vorticity `ω`, it is the vorticity equation `ω' = S ω`; this reading is not formalized.

The field `M(t) x` is square integrable at time `t` only if `M(t) = 0`. Three kinds of flows of
the family are written out, with `λ(t) = λ₀ / (1 - λ₀ t)`:

* `M(t) = λ(t) B` for a matrix `B` with `B + B² = 2` (`miller B lam0`): radial pressure
  `-λ(t)² ‖x‖²` for `t ≠ 1 / λ₀`, and, if `B` has trace zero and `λ₀ > 0`, a smooth solution on
  `[0, 1 / λ₀) × ℝ³` whose speed tends to infinity at every `x ≠ 0` as `t ↑ 1 / λ₀`.
* `M(t) = B` for `B` symmetric of trace zero: a stationary solution with the same initial
  velocity as the flow `B / (1 - t)`, and with the pressure `-(1/2) ‖B x‖²`.
* `M(t) = t A / (1 - t)` for a symmetric matrix `A ≠ 0` of trace zero (`fromRest A`): smooth on
  `[0, 1) × ℝ³`, at rest at time `0`, with a speed that tends to infinity as `t ↑ 1` at every
  `x` with `A x ≠ 0`. At time `0` its pressure is the harmonic polynomial `-(1/2) ⟪x, A x⟫`, for
  `A = diag(-2, 1, 1)` the polynomial `x₁² - x₂² / 2 - x₃² / 2`.

With trace zero, all of them solve the unforced equations for every viscosity. With force zero,
the flows from rest satisfy the clauses of `CandidateProperties` on the smoothness of the
velocity and of the pressure, the divergence, the equation, the initial velocity and the speed
(`fromRest_blowup`). The clauses on the supports of the velocity and of the pressure and the
clause on the energy fail for every compact set (`fromRest_fails`).

## Main results

The linear fields `M(t) x` are a family of flows with the parameter `M`, a matrix that depends
on time. The scope word **family** below says that a statement covers every member of this
family with the stated properties, and no other flow.

* **definition** `NavierStokesR3.LinearFlow.velocity M`: the field `u(t, x) = M(t) x`.
  `NavierStokesR3.LinearFlow.acceleration M t`: the matrix `M'(t) + M(t)²`, with
  `M' = deriv M`. `NavierStokesR3.LinearFlow.pressure M`: the pressure
  `p(t, x) = -(1/2) ⟪x, (M'(t) + M(t)²) x⟫`.
* **definition** `NavierStokesR3.LinearFlow.Unforced ν T u p`: `u` and `p` are smooth on
  `[0, T) × ℝ³`, `u` has zero divergence there and the residual at viscosity `ν` vanishes for
  `0 < t < T`. For `T = 1` these are the clauses of `CandidateProperties ν u p 0 K` other than
  the two clauses on the force, the clauses on the supports in `K`, the energy, the initial
  velocity and the speed.
* **definition** `NavierStokesR3.LinearFlow.amplitude lam0`: the function
  `λ(t) = λ₀ / (1 - λ₀ t)`, the solution of `λ' = λ²` with `λ(0) = λ₀` away from the pole
  `λ₀ t = 1`, where its Lean value is `0`. `NavierStokesR3.LinearFlow.ramp`: the function
  `1 / (1 - t) - 1`, which is `t / (1 - t)` for `t ≠ 1`; its Lean value at `t = 1` is `-1`.
* **definition** `NavierStokesR3.LinearFlow.miller B lam0`: the family `M(t) = λ(t) B`.
  `NavierStokesR3.LinearFlow.fromRest A`: the family `M(t) = ramp t • A`, which is
  `t A / (1 - t)` for `t ≠ 1`.
* **definition** `NavierStokesR3.LinearFlow.strain`: the matrix `D = diag(-2, 1, 1)`. It is
  `shape 1 0`, where `shape r k` is the matrix of formula (2.8) of Miller's paper; only this
  case is used.

For every matrix `M` that depends on time:

* **family** `NavierStokesR3.LinearFlow.residual_eq`: for every `ν` and every `M`
  differentiable at `t`, the residual of `(velocity M, pressure M)` at `(t, x)` is
  `(1/2) (B - Bᵀ) x`, `B = acceleration M t`. `NavierStokesR3.LinearFlow.residual_eq_zero`: it
  vanishes if `B` is symmetric.
* **family** `NavierStokesR3.LinearFlow.spatialDivergence_velocity`: the divergence of
  `velocity M` at time `t` is the trace of `M t`.
* **family** `NavierStokesR3.LinearFlow.squareIntegrableAtTime_velocity_iff`: `velocity M` is
  square integrable at time `t` if and only if `M t = 0`.
  `NavierStokesR3.LinearFlow.not_tsupport_subset`,
  `NavierStokesR3.LinearFlow.not_tsupport_pressure_subset`: the time slices of the velocity and
  of the pressure have no compact support, at a time at which they do not vanish identically.
* **family** `NavierStokesR3.LinearFlow.unforced`,
  `NavierStokesR3.LinearFlow.unforced_of_symmetric`, `NavierStokesR3.LinearFlow.unforced_const`,
  `NavierStokesR3.LinearFlow.unforced_smul`: the matrices `M` that are smooth near `[0, T)`, of
  trace zero and with symmetric acceleration matrix satisfy `Unforced ν T` for every `ν`; so
  do, if they have trace zero, the symmetric `M`, the constant `M = A` with `A²` symmetric, and
  `λ(t) A` for `A` symmetric and every smooth `λ`.

For the matrices `B` with `B + B² = 2`:

* **family** `NavierStokesR3.LinearFlow.pressure_miller`,
  `NavierStokesR3.LinearFlow.tendsto_norm_miller`: for every `λ₀`, the flow `λ(t) B x` has the
  pressure `-λ(t)² ‖x‖²` away from the time `1 / λ₀`, and for `λ₀ > 0` its speed tends to
  infinity at every `x ≠ 0` as `t ↑ 1 / λ₀`.
* **family** `NavierStokesR3.LinearFlow.miller_blowup`: for `B` of trace zero, every `λ₀ > 0`
  and every `ν`: `Unforced ν (1 / λ₀)`, the initial velocity `λ₀ B x`, a speed that tends to
  infinity as `t ↑ 1 / λ₀` at every `x ≠ 0`, no square integrability on `[0, 1 / λ₀)`, and the
  pressure `-λ(t)² ‖x‖²`. `NavierStokesR3.LinearFlow.unforced_miller`: `Unforced ν T` for every
  `λ₀` and every `T` with no singular time in `[0, T)`.

For symmetric matrices:

* **family** `NavierStokesR3.LinearFlow.not_unique`: for every `ν` and every symmetric `B` of
  trace zero with `B + B² = 2` there are two smooth solutions of the unforced equations on
  `[0, 1) × ℝ³` with the same initial velocity `B x`, one stationary and one whose speed tends
  to infinity as `t ↑ 1` at every `x ≠ 0`. Both pressures are unbounded.
* **family** `NavierStokesR3.LinearFlow.fromRest_blowup`: for every `ν` and every symmetric
  `A ≠ 0` of trace zero, `t A x / (1 - t)` is a smooth solution of the unforced equations on
  `[0, 1) × ℝ³`, at rest at time `0` and of infinite energy for `0 < t < 1`, whose speed tends
  to infinity as `t ↑ 1` at every `x` with `A x ≠ 0`.
* **family** `NavierStokesR3.LinearFlow.fromRest_fails`: the clauses of Theorem 1.1 that fail
  for these flows from rest, for every symmetric `A ≠ 0`: the energy and the supports of the
  velocity and of the pressure. `NavierStokesR3.LinearFlow.pressure_fromRest_zero`: the
  pressure at time `0`.
* **one example** `NavierStokesR3.LinearFlow.strain_instance`: the matrix `D = diag(-2, 1, 1)`
  is not zero, is symmetric, has trace zero and satisfies `D + D² = 2`. So the hypotheses on
  `A` and on `B` have an instance.

## Relations

* Uses the definitions of the statement of Theorem 1.1 in `NavierStokes.R3.ProblemStatement`
  (`NavierStokesR3.ProblemStatement.CandidateProperties`,
  `NavierStokesR3.ProblemStatement.navierStokesResidual`,
  `NavierStokesR3.ProblemStatement.UniformFiniteEnergy`) and
  `NavierStokes.PeriodicUniqueness.inner_pressureGradient` for the gradient of the pressure.
* Inside the module: `residual_eq_zero` is the corollary of `residual_eq` for a symmetric
  acceleration matrix. `unforced_of_symmetric`, `unforced_const` and `unforced_miller` are cases
  of `unforced`, and `unforced_smul` is a case of `unforced_of_symmetric`. `miller_blowup`
  collects `unforced_miller`, `tendsto_norm_miller` and `pressure_miller`. `not_unique` takes
  the flows of `unforced_const` and of `unforced_miller` at `λ₀ = 1`. `fromRest_blowup` is
  `unforced_smul` for the amplitude `ramp`, with `tendsto_norm_fromRest`. `fromRest_fails` uses
  `squareIntegrableAtTime_velocity_iff`, `not_tsupport_subset` and
  `not_tsupport_pressure_subset`.
* Here the velocity gradient is `M(t)` (`spatialDerivative_velocity`). In the companion module
  `NavierStokes.Relax.UniformFlow` the velocity is constant in space, its gradient is zero and
  only the speed grows. That module uses `Unforced`, `ramp` with its lemmas and
  `speedUnboundedAtOne_of_tendsto` for `NavierStokesR3.UniformFlow.ramp_blowup`.
* This is known mathematics and is elementary once the definitions are fixed. The solutions
  `(1/2) ω × x + S x` with a quadratic pressure are in the textbook of Majda and Bertozzi. The
  matrix equation `M' + M² = -Hess p` with an isotropic Hessian is the restricted Euler equation
  of Vieillefosse, solved by Cantwell. The flows `λ(t) A` and the two solutions from one initial
  velocity are Theorem 2.1, Remark 2.2 and Remark 2.11 of Miller.
* For a flow with the properties of Theorem 1.1 at a viscosity `ν ≥ 0` the force is not zero:
  `NavierStokesR3.ProblemStatement.CandidateProperties.exists_inner_pos` of
  `NavierStokes.Relax.Work` gives a point at which it does positive work. The flows of this
  module have force zero and fail other clauses of Theorem 1.1.
* The tag `answers` on `fromRest_blowup` names the question `unforced` of
  `Questions.NavierStokes`.

## What stays open

Nothing here concerns a flow of finite energy. Every flow `M(t) x` fails to be square integrable
at every time at which it does not vanish, and its velocity then has no compact support, so
every such flow with a nonzero velocity slice before the singular time is excluded by the energy
clause of Theorem 1.1 and of the Clay problem. A bound on the growth of the pressure excludes
less. The pressure `pressure M` grows quadratically along every ray on which it does not
vanish. For the flows `λ(t) B x` with `λ₀ ≠ 0` this is every ray, at every time other than the
singular time, since the pressure is `-λ(t)² ‖x‖²` (`pressure_miller`); for the flows from rest
it is proved only that the pressure at time `0` does not vanish identically (`fromRest_fails`).
Velocities that are constant in space, `u = g(t)` with the pressure `-⟪g'(t), x⟫`, are a
further unforced family without finite energy, with a velocity that is bounded in space at each
time and a pressure of at most linear growth; they are in `NavierStokes.Relax.UniformFlow`.

The blowup depends on the choice of the pressure. The velocity at one time does not determine
the pressure at that time: for a symmetric matrix `A` of trace zero every smooth amplitude `λ`
gives a flow `λ(t) A x` (`unforced_smul`), so the initial velocity `A x` has many continuations
(`not_unique` gives two of them if `A + A² = 2`). That decay at infinity removes this freedom is
not proved in this module, which proves no uniqueness statement in any class.

Also not proved in this module: that no field at all has the properties of Theorem 1.1 with
force zero (for `ν ≥ 0` this follows from the energy identity, see the section "Relations");
the description of all matrices with `B + B² = 2`; the stability theorems and the Lagrangian
description of Miller's paper. `Unforced` and `miller_blowup` have the singular time as a
parameter; the clause `SpeedUnboundedAtOne` is tied to the time `1` of Theorem 1.1. The
parameter `λ₀` of this file (`lam0`) is any real number, and the statements on the growth of
the speed assume `lam0 > 0`.

## Implementation notes

The clause `SpeedUnboundedAtOne` of Theorem 1.1 takes the supremum of the speed over all of
space. For the fields of compact support of Theorem 1.1 this is growth in time. The growth in
time of the flows of this file is proved pointwise, as the limit of the speed at each fixed
point `x` with `B x ≠ 0`, respectively `A x ≠ 0` (`tendsto_norm_miller`,
`tendsto_norm_miller_one`, `tendsto_norm_fromRest`; for `B + B² = 2` these are all `x ≠ 0`),
and for the flows from rest the clause is derived from it.

Infinite energy is stated as the failure of `SquareIntegrableAtTime`. The `kineticEnergy` of
this repository is a Bochner integral, which is zero for a field that is not square integrable.
Every failure of `UniformFiniteEnergy` in this file is proved from its integrability part, so
that value plays no part.

The pressure `pressure M` is defined with `deriv M`, which is zero where `M` is not
differentiable; every statement about the residual assumes that `M` is differentiable at the time
in question. `amplitude lam0 t` is zero at the singular time `1 / λ₀` (a division by zero); the
statements about the residual, the pressure, the smoothness and the growth of the speed exclude
that time. The gradient of the pressure is identified with
`NavierStokes.PeriodicUniqueness.inner_pressureGradient`.

In the arXiv version 1 of Miller's paper, formula (2.38) has `1 - t` where its Proposition 1.2
gives `(1 - t)²`, and the term of (2.41) with `A²` is printed without the factor `λ²`. The
pressure of `miller_blowup` is that of Proposition 1.2. The pressure of `unforced_smul` has
the factor `λ²`, and the residual vanishes with it.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press, 2002. Chapter 1: the exact solutions with a velocity that is linear in space.
* P. Vieillefosse, *Local interaction between vorticity and shear in a perfect incompressible
  fluid*, J. Physique 43 (1982), 837–842. The restricted Euler equation.
* B. J. Cantwell, *Exact solution of a restricted Euler equation for the velocity gradient
  tensor*, Phys. Fluids A 4 (1992), 782–793.
* E. Miller, *Finite-time blowup for smooth solutions of the Navier–Stokes equations on the whole
  space with linear growth at infinity*, arXiv:2103.12237. Proposition 1.2, Proposition 1.6,
  Theorem 2.1, Remark 2.2, Remark 2.11.
* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1: the clauses that the flows of this file satisfy and those that they do not.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace NavierStokesR3

open ProblemStatement
open NavierStokes.ProblemStatement (temporalDerivative spatialDerivative advection
  spatialDivergence spatialLaplacian pressureGradient coordinateVector)

namespace LinearFlow

/-! ## Linear velocity fields and their quadratic pressure -/

/-- The velocity field `u(t, x) = M(t) x` of a family of matrices `M`. -/
def velocity (M : ℝ → Space →L[ℝ] Space) : VelocityField := fun z ↦ M z.1 z.2

/-- The matrix `M'(t) + M(t)²` of the material acceleration `∂ₜu + (u · ∇)u = (M' + M²) x` of the
field `u(t, x) = M(t) x`, where `M'` is `deriv M`. -/
def acceleration (M : ℝ → Space →L[ℝ] Space) (t : ℝ) : Space →L[ℝ] Space :=
  deriv M t + M t ∘L M t

/-- The quadratic pressure `p(t, x) = -(1/2) ⟪x, (M'(t) + M(t)²) x⟫` attached to the field
`u(t, x) = M(t) x`. -/
def pressure (M : ℝ → Space →L[ℝ] Space) : PressureField :=
  fun z ↦ -(1 / 2 : ℝ) * ⟪z.2, acceleration M z.1 z.2⟫_ℝ

/-- The value of `velocity M` at `(t, x)` is `M t x`. -/
@[simp]
theorem velocity_apply (M : ℝ → Space →L[ℝ] Space) (t : ℝ) (x : Space) :
    velocity M (t, x) = M t x := rfl

/-- The value of `pressure M` at `(t, x)` is `-(1/2) ⟪x, acceleration M t x⟫`. -/
theorem pressure_apply (M : ℝ → Space →L[ℝ] Space) (t : ℝ) (x : Space) :
    pressure M (t, x) = -(1 / 2 : ℝ) * ⟪x, acceleration M t x⟫_ℝ := rfl

/-- The acceleration matrix of a constant family `A` is `A²`. -/
theorem acceleration_const (A : Space →L[ℝ] Space) (t : ℝ) :
    acceleration (fun _ ↦ A) t = A ∘L A := by
  rw [acceleration, deriv_const, zero_add]

/-- If `M` has the derivative `M'` at `t`, then `s ↦ M(s) x` has the derivative `M' x` at `t`. -/
private theorem hasDerivAt_apply {M : ℝ → Space →L[ℝ] Space} {M' : Space →L[ℝ] Space} {t : ℝ}
    (hM : HasDerivAt M M' t) (x : Space) : HasDerivAt (fun s ↦ M s x) (M' x) t := by
  simpa using hM.clm_apply (hasDerivAt_const t x)

/-! ## The operators of the equation on a linear field -/

/-- The spatial derivative of `u(t, x) = M(t) x` is `M(t)`, at every point. -/
theorem spatialDerivative_velocity (M : ℝ → Space →L[ℝ] Space) (t : ℝ) (x : Space) :
    spatialDerivative (velocity M) t x = M t :=
  (M t).fderiv

/-- The time derivative of `u(t, x) = M(t) x` is `M' x`, if `M` has the derivative `M'` at
`t`. -/
theorem temporalDerivative_velocity {M : ℝ → Space →L[ℝ] Space} {M' : Space →L[ℝ] Space}
    {t : ℝ} (hM : HasDerivAt M M' t) (x : Space) :
    temporalDerivative (velocity M) t x = M' x :=
  (hasDerivAt_apply hM x).deriv

/-- The advection term of `u(t, x) = M(t) x` is `M(t)² x`. -/
theorem advection_velocity (M : ℝ → Space →L[ℝ] Space) (t : ℝ) (x : Space) :
    advection (velocity M) t x = M t (M t x) := by
  rw [advection, spatialDerivative_velocity, velocity_apply]

/-- The Laplacian of `u(t, x) = M(t) x` is zero: the viscosity does not act on a linear field. -/
theorem spatialLaplacian_velocity (M : ℝ → Space →L[ℝ] Space) (t : ℝ) (x : Space) :
    spatialLaplacian (velocity M) t x = 0 := by
  have h : ∀ i : Fin 3,
      fderiv ℝ (fun y : Space ↦ spatialDerivative (velocity M) t y (coordinateVector i)) x = 0 := by
    intro i
    simp only [spatialDerivative_velocity]
    exact (hasFDerivAt_const (M t (coordinateVector i)) x).fderiv
  simp [spatialLaplacian, h]

/-- The divergence of `u(t, x) = M(t) x` is the trace of `M(t)`, at every point.

Why it matters: a linear field is divergence free exactly when its matrix has trace zero; this
is the divergence clause of `unforced`.
Proof idea: the spatial derivative of the field is `M(t)`, and the divergence is the sum of its
diagonal entries in the standard basis. -/
theorem spatialDivergence_velocity (M : ℝ → Space →L[ℝ] Space) (t : ℝ) (x : Space) :
    spatialDivergence (velocity M) t x = LinearMap.trace ℝ Space (M t) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [EuclideanSpace.basisFun_inner]
  simp only [spatialDivergence, spatialDerivative_velocity, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe]
  rfl

/-- The derivative in space of the pressure `-(1/2) ⟪x, B x⟫`, `B = acceleration M t`, at every
point `x`. -/
private theorem hasFDerivAt_pressure (M : ℝ → Space →L[ℝ] Space) (t : ℝ) (x : Space) :
    HasFDerivAt (fun y : Space ↦ pressure M (t, y))
      ((-(1 / 2 : ℝ)) • (fderivInnerCLM ℝ (x, acceleration M t x)).comp
        ((ContinuousLinearMap.id ℝ Space).prod (acceleration M t))) x :=
  ((hasFDerivAt_id x).inner ℝ (acceleration M t).hasFDerivAt).const_mul (-(1 / 2 : ℝ))

/-- The derivative of the pressure `-(1/2) ⟪x, B x⟫` at `x` in the direction `w` is
`-(1/2) (⟪x, B w⟫ + ⟪w, B x⟫)`. -/
private theorem fderiv_pressure (M : ℝ → Space →L[ℝ] Space) (t : ℝ) (x w : Space) :
    fderiv ℝ (fun y : Space ↦ pressure M (t, y)) x w =
      -(1 / 2 : ℝ) * (⟪x, acceleration M t w⟫_ℝ + ⟪w, acceleration M t x⟫_ℝ) := by
  rw [(hasFDerivAt_pressure M t x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_eq_mul]

/-- The gradient of the pressure `-(1/2) ⟪x, B x⟫`, `B = acceleration M t`, is
`-(1/2) (B + Bᵀ) x`, for every family `M`. -/
theorem pressureGradient_pressure (M : ℝ → Space →L[ℝ] Space) (t : ℝ) (x : Space) :
    pressureGradient (pressure M) t x =
      -(1 / 2 : ℝ) •
        (acceleration M t x + ContinuousLinearMap.adjoint (acceleration M t) x) := by
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [NavierStokes.PeriodicUniqueness.inner_pressureGradient, fderiv_pressure,
    real_inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm x (acceleration M t w)]
  ring

/-! ## The residual -/

/-- **The residual of a linear field.** For every viscosity `ν` (zero and negative values
included) and every family of matrices `M` that is differentiable at `t`, the Navier–Stokes
residual of `u(t, x) = M(t) x` with the pressure `-(1/2) ⟪x, B x⟫`, `B = M'(t) + M(t)²`, is
`(1/2) (B - Bᵀ) x` at every point `x`. The viscosity does not appear.

Why it matters: the residual of a linear field is the antisymmetric part of `M' + M²`, for all
viscosities at once. So the unforced equations hold exactly when that matrix is symmetric.
Proof idea: the time derivative is `M' x`, the advection term is `M² x`, the Laplacian
vanishes, and the gradient of the quadratic pressure is `-(1/2) (B + Bᵀ) x`. -/
theorem residual_eq (ν : ℝ) {M : ℝ → Space →L[ℝ] Space} {t : ℝ} (hM : DifferentiableAt ℝ M t)
    (x : Space) :
    navierStokesResidual ν (velocity M) (pressure M) t x =
      (1 / 2 : ℝ) •
        (acceleration M t x - ContinuousLinearMap.adjoint (acceleration M t) x) := by
  have hB : deriv M t x + M t (M t x) = acceleration M t x := rfl
  rw [navierStokesResidual, temporalDerivative_velocity hM.hasDerivAt, advection_velocity,
    spatialLaplacian_velocity, pressureGradient_pressure, hB, smul_zero, sub_zero]
  module

/-- **The momentum equation of a linear field, at every viscosity.** If the family of matrices
`M` is differentiable at `t` and `M'(t) + M(t)²` is symmetric, then for every `ν` the residual of
`u(t, x) = M(t) x` with the pressure `-(1/2) ⟪x, (M'(t) + M(t)²) x⟫` vanishes at every `x`. This
covers every such family. The divergence is the trace of `M(t)` (`spatialDivergence_velocity`);
it does not enter this statement.

Why it matters: it is the momentum equation of `unforced`, for every viscosity.
Proof idea: `residual_eq`, and `B = Bᵀ` for a symmetric matrix `B`. -/
theorem residual_eq_zero (ν : ℝ) {M : ℝ → Space →L[ℝ] Space} {t : ℝ}
    (hM : DifferentiableAt ℝ M t) (hS : (acceleration M t).IsSymmetric) (x : Space) :
    navierStokesResidual ν (velocity M) (pressure M) t x = 0 := by
  rw [residual_eq ν hM, hS.clm_adjoint_eq, sub_self, smul_zero]

/-! ## Families of symmetric matrices -/

/-- The derivative at `t` of a family of matrices that is symmetric at the times near `t` is
symmetric. -/
private theorem isSymmetric_deriv {M : ℝ → Space →L[ℝ] Space} {M' : Space →L[ℝ] Space} {t : ℝ}
    (hM : HasDerivAt M M' t) (hsymm : ∀ᶠ s in 𝓝 t, (M s).IsSymmetric) : M'.IsSymmetric := by
  intro x y
  have h1 : HasDerivAt (fun s ↦ ⟪M s x, y⟫_ℝ) ⟪M' x, y⟫_ℝ t := by
    simpa using (hasDerivAt_apply hM x).inner ℝ (hasDerivAt_const t y)
  have h2 : HasDerivAt (fun s ↦ ⟪x, M s y⟫_ℝ) ⟪x, M' y⟫_ℝ t := by
    simpa using (hasDerivAt_const t x).inner ℝ (hasDerivAt_apply hM y)
  have heq : (fun s ↦ ⟪M s x, y⟫_ℝ) =ᶠ[𝓝 t] fun s ↦ ⟪x, M s y⟫_ℝ :=
    hsymm.mono fun s hs ↦ hs x y
  exact h1.unique (h2.congr_of_eventuallyEq heq)

/-- The acceleration matrix `M'(t) + M(t)²` of a family of matrices that is differentiable at `t`
and symmetric at the times near `t` is symmetric. -/
theorem isSymmetric_acceleration {M : ℝ → Space →L[ℝ] Space} {t : ℝ}
    (hM : DifferentiableAt ℝ M t) (hsymm : ∀ᶠ s in 𝓝 t, (M s).IsSymmetric) :
    (acceleration M t).IsSymmetric := by
  intro x y
  have ht : (M t).IsSymmetric := hsymm.self_of_nhds
  have h1 : ⟪deriv M t x, y⟫_ℝ = ⟪x, deriv M t y⟫_ℝ :=
    isSymmetric_deriv hM.hasDerivAt hsymm x y
  have h2 : ⟪M t (M t x), y⟫_ℝ = ⟪M t x, M t y⟫_ℝ := ht (M t x) y
  have h3 : ⟪M t x, M t y⟫_ℝ = ⟪x, M t (M t y)⟫_ℝ := ht x (M t y)
  change ⟪deriv M t x + M t (M t x), y⟫_ℝ = ⟪x, deriv M t y + M t (M t y)⟫_ℝ
  rw [inner_add_left, inner_add_right, h1, h2, h3]

/-! ## Smoothness -/

/-- The field `u(t, x) = M(t) x` is `C^n` on `T × ℝ³` if `M` is `C^n` on `T`. -/
theorem contDiffOn_velocity {n : WithTop ℕ∞} {T : Set ℝ} {M : ℝ → Space →L[ℝ] Space}
    (hM : ContDiffOn ℝ n M T) : ContDiffOn ℝ n (velocity M) (T ×ˢ univ) := by
  have h1 : ContDiffOn ℝ n (fun z : SpaceTime ↦ M z.1) (T ×ˢ univ) :=
    hM.comp contDiffOn_fst fun _ hz ↦ hz.1
  have h2 : ContDiffOn ℝ n (fun z : SpaceTime ↦ z.2) (T ×ˢ univ) := contDiffOn_snd
  exact h1.clm_apply h2

/-- The pressure `pressure M` is `C^m` on `T × ℝ³` if `T` is open and `M` is `C^n` on `T` with
`m + 1 ≤ n`. -/
theorem contDiffOn_pressure {m n : WithTop ℕ∞} {T : Set ℝ} {M : ℝ → Space →L[ℝ] Space}
    (hM : ContDiffOn ℝ n M T) (hT : IsOpen T) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (pressure M) (T ×ˢ univ) := by
  have hM' : ContDiffOn ℝ m M T := hM.of_le (le_self_add.trans hmn)
  have hB : ContDiffOn ℝ m (acceleration M) T :=
    (hM.deriv_of_isOpen hT hmn).add (hM'.clm_comp hM')
  have h1 : ContDiffOn ℝ m (fun z : SpaceTime ↦ acceleration M z.1) (T ×ˢ univ) :=
    hB.comp contDiffOn_fst fun _ hz ↦ hz.1
  have h2 : ContDiffOn ℝ m (fun z : SpaceTime ↦ z.2) (T ×ˢ univ) := contDiffOn_snd
  have h3 : ContDiffOn ℝ m (fun _ : SpaceTime ↦ (-(1 / 2) : ℝ)) (T ×ˢ univ) := contDiffOn_const
  exact h3.mul (h2.inner ℝ (h1.clm_apply h2))

/-! ## The energy and the size of the pressure -/

/-- On a finite-dimensional real normed space with a Haar measure, the square of the norm of a
continuous linear map is integrable only for the zero map. -/
theorem integrable_norm_sq_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    Integrable (fun x ↦ ‖L x‖ ^ 2) μ ↔ L = 0 := by
  refine ⟨fun hint ↦ ?_, fun h ↦ ?_⟩
  · have hscale := Measure.integral_comp_smul μ (fun x ↦ ‖L x‖ ^ 2) 2
    have h4 : ∫ x, ‖L ((2 : ℝ) • x)‖ ^ 2 ∂μ = 4 * ∫ x, ‖L x‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      norm_num [norm_smul, mul_pow]
    have hd : |((2 : ℝ) ^ Module.finrank ℝ E)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have hnn : 0 ≤ ∫ x, ‖L x‖ ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have hzero : ∫ x, ‖L x‖ ^ 2 ∂μ = 0 := by
      rw [h4, smul_eq_mul] at hscale
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) hnn]
    have hae : (fun x ↦ ‖L x‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hint).mp hzero
    have hcont : Continuous fun x ↦ ‖L x‖ ^ 2 := L.continuous.norm.pow 2
    have hfun := Measure.eq_of_ae_eq hae hcont continuous_zero
    ext x
    simpa using congrFun hfun x
  · rw [h]
    exact (integrable_zero E ℝ μ).congr (Eventually.of_forall fun x ↦ by simp)

/-- **A nonzero linear field has infinite energy.** The field `u(t, x) = M(t) x` is square
integrable over `ℝ³` at time `t` if and only if `M(t) = 0`.

Why it matters: every linear flow has infinite energy at the times at which it moves, so the
energy clause of Theorem 1.1 fails for it.
Proof idea: `integrable_norm_sq_iff`. In dimension `n` the dilation by `2` multiplies the
integral of `‖L x‖²` by `4` on the one hand and by `2 ^ (-n)` on the other, so the integral is
zero and `L = 0`. -/
theorem squareIntegrableAtTime_velocity_iff (M : ℝ → Space →L[ℝ] Space) (t : ℝ) :
    SquareIntegrableAtTime (velocity M) t ↔ M t = 0 :=
  integrable_norm_sq_iff volume (M t)

/-- A linear field that does not vanish at some time of a set of times fails
`UniformFiniteEnergy` on that set, because it is not square integrable at that time (the
totalized `kineticEnergy` of a field that is not square integrable is `0`). -/
theorem not_uniformFiniteEnergy {M : ℝ → Space →L[ℝ] Space} {times : Set ℝ} {t : ℝ}
    (ht : t ∈ times) (h : M t ≠ 0) : ¬ UniformFiniteEnergy times (velocity M) := by
  rintro ⟨E, -, hE⟩
  exact h ((squareIntegrableAtTime_velocity_iff M t).mp (hE t ht).1)

/-- The time slice of a linear field that does not vanish at time `t` is supported in no compact
set.

Why it matters: the clause of Theorem 1.1 on the support of the velocity fails for every linear
flow at the times at which it moves.
Proof idea: a continuous field with compact support is square integrable; apply
`squareIntegrableAtTime_velocity_iff`. -/
theorem not_tsupport_subset {M : ℝ → Space →L[ℝ] Space} {t : ℝ} (h : M t ≠ 0) {K : Set Space}
    (hK : IsCompact K) : ¬ tsupport (fun x : Space ↦ velocity M (t, x)) ⊆ K := by
  intro hsub
  have hc : HasCompactSupport fun x : Space ↦ velocity M (t, x) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hsub
  have hc2 : HasCompactSupport fun x : Space ↦ ‖velocity M (t, x)‖ ^ 2 :=
    hc.comp_left (g := fun v : Space ↦ ‖v‖ ^ 2) (by simp)
  have hcont : Continuous fun x : Space ↦ ‖velocity M (t, x)‖ ^ 2 :=
    (M t).continuous.norm.pow 2
  exact h ((squareIntegrableAtTime_velocity_iff M t).mp
    (hcont.integrable_of_hasCompactSupport hc2))

/-- The pressure `pressure M` is homogeneous of degree two in space: `p(t, c x) = c² p(t, x)`. -/
private theorem pressure_smul (M : ℝ → Space →L[ℝ] Space) (t c : ℝ) (x : Space) :
    pressure M (t, c • x) = c ^ 2 * pressure M (t, x) := by
  rw [pressure_apply, pressure_apply, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The time slice of the pressure `pressure M` at a time at which it does not vanish
identically is supported in no compact set.

Why it matters: the clause of Theorem 1.1 on the support of the pressure fails as soon as the
quadratic pressure is not identically zero.
Proof idea: the pressure is homogeneous of degree two in `x`. So it does not vanish along the
ray through a point where it is not zero, and that ray leaves every bounded set. -/
theorem not_tsupport_pressure_subset {M : ℝ → Space →L[ℝ] Space} {t : ℝ} {x₀ : Space}
    (h : pressure M (t, x₀) ≠ 0) {K : Set Space} (hK : IsCompact K) :
    ¬ tsupport (fun x : Space ↦ pressure M (t, x)) ⊆ K := by
  intro hsub
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hx₀ : x₀ ≠ 0 := by
    rintro rfl
    exact h (by simp [pressure_apply])
  have hpos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hne : ‖x₀‖ ≠ 0 := hpos.ne'
  have hc : 0 < (|R| + 1) / ‖x₀‖ := by positivity
  have hcx : (|R| + 1) / ‖x₀‖ * ‖x₀‖ = |R| + 1 := by field
  have hmem : ((|R| + 1) / ‖x₀‖) • x₀ ∈ K := by
    refine hsub (subset_tsupport _ ?_)
    change pressure M (t, ((|R| + 1) / ‖x₀‖) • x₀) ≠ 0
    rw [pressure_smul]
    exact mul_ne_zero (pow_ne_zero 2 hc.ne') h
  have hnorm := hR _ hmem
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, hcx] at hnorm
  linarith [le_abs_self R]

/-! ## The clauses of Theorem 1.1 with force zero -/

/-- A smooth solution of the unforced Navier–Stokes equations at viscosity `ν` on `[0, T) × ℝ³`:
`u` and `p` are smooth there, `u` has zero divergence, and the residual vanishes for
`0 < t < T`. For `T = 1` these are the clauses of `CandidateProperties ν u p 0 K` other than the
two clauses on the force, the clauses on the supports of the velocity and of the pressure in the
compact set `K`, and the clauses on the energy, the initial velocity and the speed. -/
structure Unforced (ν T : ℝ) (u : VelocityField) (p : PressureField) : Prop where
  /-- The velocity is smooth on `[0, T) × ℝ³`. -/
  velocity_smooth : ContDiffOn ℝ ∞ u (Ico (0 : ℝ) T ×ˢ univ)
  /-- The pressure is smooth on `[0, T) × ℝ³`. -/
  pressure_smooth : ContDiffOn ℝ ∞ p (Ico (0 : ℝ) T ×ˢ univ)
  /-- The velocity is divergence free at the times of `[0, T)`. -/
  divergence_free : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : Space, spatialDivergence u t x = 0
  /-- The residual at viscosity `ν` vanishes for `0 < t < T`: the unforced equations hold. -/
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, navierStokesResidual ν u p t x = 0

/-- A family of matrices that is smooth on an open set of times is differentiable at every time
of the set. -/
private theorem differentiableAt_of_mem {M : ℝ → Space →L[ℝ] Space} {U : Set ℝ} (hU : IsOpen U)
    (hM : ContDiffOn ℝ ∞ M U) {t : ℝ} (ht : t ∈ U) : DifferentiableAt ℝ M t :=
  (hM.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)

/-- **The family of linear unforced solutions.** Let `M` be smooth on an open set `U` of times
that contains `[0, T)`, with trace zero on `[0, T)` and with `M' + M²` symmetric on `(0, T)`.
Then, for every viscosity `ν`, the fields `u(t, x) = M(t) x` and
`p(t, x) = -(1/2) ⟪x, (M'(t) + M(t)²) x⟫` are a smooth solution of the unforced equations on
`[0, T) × ℝ³`.

Why it matters: it is the general member of the family; the flows of Miller and the flows from
rest are cases of it.
Proof idea: the smoothness is that of `M`, the divergence is `spatialDivergence_velocity`, and
the equation is `residual_eq_zero`. -/
theorem unforced (ν : ℝ) {M : ℝ → Space →L[ℝ] Space} {U : Set ℝ} {T : ℝ} (hU : IsOpen U)
    (hsub : Ico (0 : ℝ) T ⊆ U) (hM : ContDiffOn ℝ ∞ M U)
    (htr : ∀ t ∈ Ico (0 : ℝ) T, LinearMap.trace ℝ Space (M t) = 0)
    (hS : ∀ t ∈ Ioo (0 : ℝ) T, (acceleration M t).IsSymmetric) :
    Unforced ν T (velocity M) (pressure M) where
  velocity_smooth := (contDiffOn_velocity hM).mono (prod_mono hsub Subset.rfl)
  pressure_smooth :=
    (contDiffOn_pressure hM hU (by rfl : (∞ : WithTop ℕ∞) + 1 = ∞).le).mono
      (prod_mono hsub Subset.rfl)
  divergence_free t ht x := by rw [spatialDivergence_velocity, htr t ht]
  navier_stokes t ht x :=
    residual_eq_zero ν (differentiableAt_of_mem hU hM (hsub ⟨ht.1.le, ht.2⟩)) (hS t ht) x

/-- For every viscosity, every family of symmetric matrices that is smooth on an open set `U` of
times containing `[0, T)` and has trace zero on `[0, T)` gives a smooth solution of the unforced
equations on `[0, T) × ℝ³`.

Why it matters: every smooth history of a strain, that is of a symmetric matrix of trace zero,
is an unforced flow at every viscosity.
Proof idea: for symmetric matrices `M' + M²` is symmetric (`isSymmetric_acceleration`); apply
`unforced`. -/
theorem unforced_of_symmetric (ν : ℝ) {M : ℝ → Space →L[ℝ] Space} {U : Set ℝ} {T : ℝ}
    (hU : IsOpen U) (hsub : Ico (0 : ℝ) T ⊆ U) (hM : ContDiffOn ℝ ∞ M U)
    (htr : ∀ t ∈ Ico (0 : ℝ) T, LinearMap.trace ℝ Space (M t) = 0)
    (hsymm : ∀ s ∈ U, (M s).IsSymmetric) : Unforced ν T (velocity M) (pressure M) :=
  unforced ν hU hsub hM htr fun _ ht ↦
    isSymmetric_acceleration (differentiableAt_of_mem hU hM (hsub ⟨ht.1.le, ht.2⟩))
      (Filter.eventually_of_mem (hU.mem_nhds (hsub ⟨ht.1.le, ht.2⟩)) hsymm)

/-- For every viscosity and every `T`, every matrix `A` of trace zero with `A²` symmetric gives
the stationary solution `u(x) = A x`, `p(x) = -(1/2) ⟪x, A² x⟫` of the unforced equations on
`[0, T) × ℝ³`. This covers the symmetric matrices (strains) and the antisymmetric ones (rigid
rotations).

Why it matters: it gives the stationary solution of `not_unique`.
Proof idea: `unforced` for a constant family, whose acceleration matrix is `A²`. -/
theorem unforced_const (ν T : ℝ) {A : Space →L[ℝ] Space}
    (htr : LinearMap.trace ℝ Space A = 0) (hA : (A ∘L A).IsSymmetric) :
    Unforced ν T (velocity fun _ ↦ A) (pressure fun _ ↦ A) :=
  unforced ν isOpen_univ (subset_univ _) contDiffOn_const (fun _ _ ↦ htr) fun t _ ↦ by
    rw [acceleration_const]
    exact hA

/-! ## Scalar multiples of one matrix -/

/-- A real multiple of a symmetric matrix is symmetric. -/
private theorem isSymmetric_smul {A : Space →L[ℝ] Space} (hA : A.IsSymmetric) (c : ℝ) :
    (c • A).IsSymmetric :=
  hA.smul (conj_trivial c)

/-- A real multiple of the identity is symmetric. -/
private theorem isSymmetric_smul_id (c : ℝ) :
    (c • ContinuousLinearMap.id ℝ Space).IsSymmetric :=
  isSymmetric_smul (fun _ _ ↦ rfl) c

/-- The acceleration matrix of the family `λ(t) A` is `λ' A + λ² A²`, where `λ` has the
derivative `λ'` at `t`. -/
private theorem acceleration_smul {lam : ℝ → ℝ} {lam' t : ℝ} (hlam : HasDerivAt lam lam' t)
    (A : Space →L[ℝ] Space) :
    acceleration (fun s ↦ lam s • A) t = lam' • A + lam t ^ 2 • (A ∘L A) := by
  rw [acceleration, (hlam.smul_const A).deriv]
  congr 1
  ext x
  simp [smul_smul, sq]

/-- The speed of the field `λ(t) A x` at `(t, x)` is `|λ(t)| ‖A x‖`. -/
private theorem norm_velocity_smul (lam : ℝ → ℝ) (A : Space →L[ℝ] Space) (t : ℝ) (x : Space) :
    ‖velocity (fun s ↦ lam s • A) (t, x)‖ = |lam t| * ‖A x‖ := by
  simp [norm_smul]

/-- If `|λ|` tends to infinity along a filter of times, so does the speed of the field
`u(t, x) = λ(t) A x` at every point `x` with `A x ≠ 0`. -/
theorem tendsto_norm_velocity_smul {lam : ℝ → ℝ} {A : Space →L[ℝ] Space} {l : Filter ℝ}
    {x : Space} (hx : A x ≠ 0) (hlam : Tendsto (fun t ↦ |lam t|) l atTop) :
    Tendsto (fun t ↦ ‖velocity (fun s ↦ lam s • A) (t, x)‖) l atTop := by
  simp only [norm_velocity_smul]
  exact hlam.atTop_mul_const (norm_pos_iff.mpr hx)

/-- A velocity field whose speed at one point tends to infinity as `t ↑ 1` has unbounded speed
as `t ↑ 1` in the sense of Theorem 1.1. -/
theorem speedUnboundedAtOne_of_tendsto {u : VelocityField} {x : Space}
    (h : Tendsto (fun t : ℝ ↦ ‖u (t, x)‖) (𝓝[<] 1) atTop) : SpeedUnboundedAtOne u := by
  intro C _ δ hδ
  have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (max 0 (1 - δ)) 1 :=
    Ioo_mem_nhdsLT (max_lt one_pos (by linarith))
  obtain ⟨t, ht, hC⟩ := (h1.and (h.eventually_gt_atTop C)).exists
  exact ⟨t, x, ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2⟩,
    lt_of_le_of_lt (le_max_right _ _) ht.1, hC⟩

/-- For every viscosity, every amplitude `λ` that is smooth on an open set `U` of times
containing `[0, T)` and every symmetric matrix `A` of trace zero give the smooth solution
`u(t, x) = λ(t) A x` of the unforced equations on `[0, T) × ℝ³`, with the pressure
`-(1/2) ⟪x, (λ' A + λ² A²) x⟫`. The amplitude is arbitrary: the flow follows any prescribed
history. For `A = diag(-2, 1, 1)` this is (2.41) and (2.42) of Remark 2.11 of Miller's paper; in
(2.41) of its arXiv version 1 the term with `A²` is printed without the factor `λ²`.

Why it matters: the amplitude is free. The choice `λ(t) = t / (1 - t)` gives the blowup from
rest `fromRest_blowup`.
Proof idea: `unforced_of_symmetric` for the family `λ(t) A`, which is symmetric of trace zero. -/
theorem unforced_smul (ν : ℝ) {lam : ℝ → ℝ} {A : Space →L[ℝ] Space} {U : Set ℝ} {T : ℝ}
    (hU : IsOpen U) (hsub : Ico (0 : ℝ) T ⊆ U) (hlam : ContDiffOn ℝ ∞ lam U)
    (hA : A.IsSymmetric) (htr : LinearMap.trace ℝ Space A = 0) :
    Unforced ν T (velocity fun t ↦ lam t • A) (pressure fun t ↦ lam t • A) :=
  unforced_of_symmetric ν hU hsub (hlam.fun_smul contDiffOn_const)
    (fun t _ ↦ by simp [htr]) fun s _ ↦ isSymmetric_smul hA (lam s)

/-! ## The amplitudes `λ₀ / (1 - λ₀ t)` and `t / (1 - t)` -/

/-- The amplitude `λ(t) = λ₀ / (1 - λ₀ t)`: the solution of `λ' = λ²` with `λ(0) = λ₀`, away
from the pole `λ₀ t = 1` (`hasDerivAt_amplitude`), where its Lean value is `0`. For `λ₀ > 0` it
tends to infinity as `t ↑ 1 / λ₀`. -/
def amplitude (lam0 t : ℝ) : ℝ := lam0 / (1 - lam0 * t)

/-- The amplitude at time `0` is `λ₀`. -/
@[simp]
theorem amplitude_zero (lam0 : ℝ) : amplitude lam0 0 = lam0 := by
  simp [amplitude]

/-- For `λ₀ = 1` the amplitude is `1 / (1 - t)`. -/
theorem amplitude_one (t : ℝ) : amplitude 1 t = 1 / (1 - t) := by
  simp [amplitude]

/-- For `λ₀ ≠ 0` the amplitude `λ₀ / (1 - λ₀ t)` is not zero away from the singular time. -/
private theorem amplitude_ne_zero {lam0 t : ℝ} (h0 : lam0 ≠ 0) (h : lam0 * t ≠ 1) :
    amplitude lam0 t ≠ 0 :=
  div_ne_zero h0 (sub_ne_zero.mpr (Ne.symm h))

/-- The amplitude solves `λ' = λ²` at every time other than the singular time `1 / λ₀`. -/
theorem hasDerivAt_amplitude {lam0 t : ℝ} (h : lam0 * t ≠ 1) :
    HasDerivAt (amplitude lam0) (amplitude lam0 t ^ 2) t := by
  have hne : 1 - lam0 * t ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - lam0 * s) (-lam0) t := by
    simpa using ((hasDerivAt_id t).const_mul lam0).const_sub 1
  refine ((hasDerivAt_const t lam0).fun_div h1 hne).congr_deriv ?_
  rw [amplitude, div_pow]
  congr 1
  ring

/-- The amplitude is smooth away from the singular time. -/
theorem contDiffOn_amplitude (lam0 : ℝ) :
    ContDiffOn ℝ ∞ (amplitude lam0) {t | lam0 * t ≠ 1} := by
  have h1 : ContDiffOn ℝ ∞ (fun t : ℝ ↦ 1 - lam0 * t) {t | lam0 * t ≠ 1} := by fun_prop
  have h2 : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ lam0) {t | lam0 * t ≠ 1} := contDiffOn_const
  exact h2.div h1 fun t ht ↦ sub_ne_zero.mpr (Ne.symm ht)

/-- For `λ₀ > 0` the amplitude tends to infinity as `t ↑ 1 / λ₀`. -/
theorem tendsto_amplitude {lam0 : ℝ} (h : 0 < lam0) :
    Tendsto (amplitude lam0) (𝓝[<] (1 / lam0)) atTop := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 - lam0 * t) (𝓝[<] (1 / lam0)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun t : ℝ ↦ 1 - lam0 * t := by fun_prop
      exact (hc.tendsto' (1 / lam0) 0 (by simp [h.ne'])).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ((lt_div_iff₀' h).mp ht)
  exact ((tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop h).congr fun t ↦
    (div_eq_mul_inv _ _).symm

/-- The amplitude `1 / (1 - t) - 1`, which is `t / (1 - t)` for `t ≠ 1`; at `t = 1` its Lean
value is `-1` (a division by zero), not the value `0` of that quotient. It vanishes at time `0`
and tends to infinity as `t ↑ 1`. It is the amplitude of the flows from rest of this file and of
`NavierStokes.Relax.UniformFlow`. -/
def ramp (t : ℝ) : ℝ := amplitude 1 t - 1

/-- The amplitude `t / (1 - t)` vanishes at time `0`. -/
@[simp]
theorem ramp_zero : ramp 0 = 0 := by
  simp [ramp]

/-- The amplitude `t / (1 - t)` is positive for `0 < t < 1`. -/
theorem ramp_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < ramp t := by
  have h1 : 1 < amplitude 1 t := by
    rw [amplitude_one]
    exact one_lt_one_div (sub_pos.mpr ht.2) (by linarith [ht.1])
  exact sub_pos.mpr h1

/-- The derivative of `t / (1 - t)` is `1 / (1 - t)²`, for `t ≠ 1`. -/
theorem hasDerivAt_ramp {t : ℝ} (ht : t ≠ 1) : HasDerivAt ramp (amplitude 1 t ^ 2) t :=
  (hasDerivAt_amplitude (by rwa [one_mul])).sub_const 1

/-- The amplitude `t / (1 - t)` is smooth for `t < 1`. -/
theorem contDiffOn_ramp : ContDiffOn ℝ ∞ ramp (Iio 1) := by
  have h1 : ContDiffOn ℝ ∞ (amplitude 1) (Iio 1) :=
    (contDiffOn_amplitude 1).mono fun t ht ↦ by
      rw [mem_ofPred_eq, one_mul]
      exact ne_of_lt ht
  exact h1.sub contDiffOn_const

/-- The amplitude `t / (1 - t)` tends to infinity as `t ↑ 1`. -/
theorem tendsto_ramp : Tendsto ramp (𝓝[<] 1) atTop := by
  have h := tendsto_amplitude one_pos
  rw [div_one] at h
  exact (tendsto_atTop_add_const_right (𝓝[<] (1 : ℝ)) (-1) h).congr fun t ↦
    (sub_eq_add_neg _ _).symm

/-! ## The flows `λ(t) B` with `B + B² = 2`: blowup at the time `1 / λ₀` -/

/-- The family `M(t) = λ(t) B` with `λ(t) = λ₀ / (1 - λ₀ t)`. The condition `B + B² = 2`, under
which the statements below are proved, makes the pressure radial. -/
def miller (B : Space →L[ℝ] Space) (lam0 : ℝ) : ℝ → Space →L[ℝ] Space :=
  fun t ↦ amplitude lam0 t • B

/-- If `B + B² = 2`, then `B x ≠ 0` for every `x ≠ 0`. -/
private theorem apply_ne_zero_of_add_sq {B : Space →L[ℝ] Space}
    (hB : B + B ∘L B = (2 : ℝ) • ContinuousLinearMap.id ℝ Space) {x : Space} (hx : x ≠ 0) :
    B x ≠ 0 := by
  intro h
  have h2 : B x + B (B x) = (2 : ℝ) • x := by
    simpa using congrArg (fun L : Space →L[ℝ] Space ↦ L x) hB
  rw [h, map_zero, add_zero] at h2
  exact hx ((smul_eq_zero.mp h2.symm).resolve_left two_ne_zero)

/-- A matrix `B` with `B + B² = 2` is not zero. -/
private theorem ne_zero_of_add_sq {B : Space →L[ℝ] Space}
    (hB : B + B ∘L B = (2 : ℝ) • ContinuousLinearMap.id ℝ Space) : B ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : Space)
  exact fun h ↦ apply_ne_zero_of_add_sq hB hx (by simp [h])

/-- If `B + B² = 2`, the acceleration matrix of the family `λ(t) B`, `λ(t) = λ₀ / (1 - λ₀ t)`, is
`2 λ(t)²` times the identity, away from the singular time. -/
private theorem acceleration_miller {B : Space →L[ℝ] Space}
    (hB : B + B ∘L B = (2 : ℝ) • ContinuousLinearMap.id ℝ Space) {lam0 t : ℝ}
    (h : lam0 * t ≠ 1) :
    acceleration (miller B lam0) t =
      (2 * amplitude lam0 t ^ 2) • ContinuousLinearMap.id ℝ Space := by
  have h2 : B ∘L B = (2 : ℝ) • ContinuousLinearMap.id ℝ Space - B := by
    rw [← hB]
    abel
  refine (acceleration_smul (hasDerivAt_amplitude h) B).trans ?_
  rw [h2]
  module

/-- If `B + B² = 2`, the pressure of the flow `λ(t) B x` is the radial function `-λ(t)² ‖x‖²`,
away from the singular time, for every `λ₀`.

Why it matters: for these matrices the pressure is explicit and radial. It is not zero on any
ray when `λ₀ ≠ 0`, so it is unbounded in space.
Proof idea: with `B + B² = 2` and `λ' = λ²` the acceleration matrix `λ' B + λ² B²` is `2 λ²`
times the identity. -/
theorem pressure_miller {B : Space →L[ℝ] Space}
    (hB : B + B ∘L B = (2 : ℝ) • ContinuousLinearMap.id ℝ Space) {lam0 t : ℝ}
    (h : lam0 * t ≠ 1) (x : Space) :
    pressure (miller B lam0) (t, x) = -(amplitude lam0 t ^ 2 * ‖x‖ ^ 2) := by
  rw [pressure_apply, acceleration_miller hB h, smul_apply, ContinuousLinearMap.id_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- If `B + B² = 2`, the acceleration matrix of the family `λ(t) B` is symmetric, away from the
singular time. -/
private theorem isSymmetric_acceleration_miller {B : Space →L[ℝ] Space}
    (hB : B + B ∘L B = (2 : ℝ) • ContinuousLinearMap.id ℝ Space) {lam0 t : ℝ}
    (h : lam0 * t ≠ 1) : (acceleration (miller B lam0) t).IsSymmetric := by
  rw [acceleration_miller hB h]
  exact isSymmetric_smul_id _

/-- **Blowup at the time `1 / λ₀`.** If `B + B² = 2` and `λ₀ > 0`, the speed of the flow
`u(t, x) = λ(t) B x` tends to infinity as `t ↑ 1 / λ₀`, at every point `x ≠ 0`.

Why it matters: the speed blows up at every point other than the origin, not only in the
supremum over space.
Proof idea: the speed is `|λ(t)| ‖B x‖`. Here `B x ≠ 0` for `x ≠ 0`, because `B + B² = 2`, and
`λ(t) → ∞` as `t ↑ 1 / λ₀`. -/
theorem tendsto_norm_miller {B : Space →L[ℝ] Space}
    (hB : B + B ∘L B = (2 : ℝ) • ContinuousLinearMap.id ℝ Space) {lam0 : ℝ} (h : 0 < lam0)
    {x : Space} (hx : x ≠ 0) :
    Tendsto (fun t ↦ ‖velocity (miller B lam0) (t, x)‖) (𝓝[<] (1 / lam0)) atTop :=
  tendsto_norm_velocity_smul (lam := amplitude lam0) (apply_ne_zero_of_add_sq hB hx)
    (tendsto_abs_atTop_atTop.comp (tendsto_amplitude h))

/-- For every viscosity, every matrix `B` of trace zero with `B + B² = 2`, every `λ₀` and every
`T` such that the singular time `1 / λ₀` is not in `[0, T)`, the flow `u(t, x) = λ(t) B x` is a
smooth solution of the unforced equations on `[0, T) × ℝ³`. For `λ₀ ≤ 0` every `T` is allowed.

Why it matters: it gives the equations for the flows of Miller on every interval of time that
ends before the singular time.
Proof idea: `unforced`. The trace is zero, and by `B + B² = 2` the acceleration matrix is a
multiple of the identity, which is symmetric. -/
theorem unforced_miller (ν : ℝ) {B : Space →L[ℝ] Space}
    (hB : B + B ∘L B = (2 : ℝ) • ContinuousLinearMap.id ℝ Space)
    (htr : LinearMap.trace ℝ Space B = 0) {lam0 T : ℝ}
    (h : ∀ t ∈ Ico (0 : ℝ) T, lam0 * t ≠ 1) :
    Unforced ν T (velocity (miller B lam0)) (pressure (miller B lam0)) :=
  unforced ν (isOpen_ne_fun (by fun_prop) continuous_const) (fun t ht ↦ h t ht)
    ((contDiffOn_amplitude lam0).fun_smul contDiffOn_const)
    (fun t _ ↦ by simp [miller, htr]) fun t ht ↦
      isSymmetric_acceleration_miller hB (h t ⟨ht.1.le, ht.2⟩)

/-- **Unforced flows that blow up at a prescribed time, for every viscosity** (Miller's family).
Let `B` be a matrix of trace zero with `B + B² = 2`, for instance `D = diag(-2, 1, 1)`, and let
`λ₀ > 0`. The fields `u(t, x) = λ(t) B x` and `p(t, x) = -λ(t)² ‖x‖²`, with
`λ(t) = λ₀ / (1 - λ₀ t)`, are smooth on `[0, 1 / λ₀) × ℝ³`, have zero divergence and zero
residual at every viscosity `ν`; the initial velocity is `λ₀ B x`; the speed tends to infinity
as `t ↑ 1 / λ₀` at every point `x ≠ 0`; and the velocity is not square integrable at any time of
`[0, 1 / λ₀)`.

Why it matters: once infinite energy is allowed, the unforced equations have smooth solutions
that blow up at any prescribed time `1 / λ₀`, for every viscosity. This is the family of the
paper of Miller.
Proof idea: collect `unforced_miller`, `tendsto_norm_miller`,
`squareIntegrableAtTime_velocity_iff` and `pressure_miller`. -/
theorem miller_blowup (ν : ℝ) {B : Space →L[ℝ] Space}
    (hB : B + B ∘L B = (2 : ℝ) • ContinuousLinearMap.id ℝ Space)
    (htr : LinearMap.trace ℝ Space B = 0) {lam0 : ℝ} (h0 : 0 < lam0) :
    Unforced ν (1 / lam0) (velocity (miller B lam0)) (pressure (miller B lam0)) ∧
      (∀ x : Space, velocity (miller B lam0) (0, x) = lam0 • B x) ∧
      (∀ x : Space, x ≠ 0 →
        Tendsto (fun t ↦ ‖velocity (miller B lam0) (t, x)‖) (𝓝[<] (1 / lam0)) atTop) ∧
      (∀ t ∈ Ico (0 : ℝ) (1 / lam0), ¬ SquareIntegrableAtTime (velocity (miller B lam0)) t) ∧
      ∀ t ∈ Ico (0 : ℝ) (1 / lam0), ∀ x : Space,
        pressure (miller B lam0) (t, x) = -(amplitude lam0 t ^ 2 * ‖x‖ ^ 2) := by
  have hne : ∀ t ∈ Ico (0 : ℝ) (1 / lam0), lam0 * t ≠ 1 := fun t ht ↦
    ((lt_div_iff₀' h0).mp ht.2).ne
  refine ⟨unforced_miller ν hB htr hne, fun x ↦ by simp [miller],
    fun x hx ↦ tendsto_norm_miller hB h0 hx, fun t ht ↦ ?_,
    fun t ht x ↦ pressure_miller hB (hne t ht) x⟩
  rw [squareIntegrableAtTime_velocity_iff]
  exact smul_ne_zero (amplitude_ne_zero h0.ne' (hne t ht)) (ne_zero_of_add_sq hB)

/-- If `B + B² = 2`, the speed of the flow `u(t, x) = B x / (1 - t)` tends to infinity as
`t ↑ 1`, at every point `x ≠ 0`. This is `tendsto_norm_miller` at `λ₀ = 1`. -/
theorem tendsto_norm_miller_one {B : Space →L[ℝ] Space}
    (hB : B + B ∘L B = (2 : ℝ) • ContinuousLinearMap.id ℝ Space) {x : Space} (hx : x ≠ 0) :
    Tendsto (fun t ↦ ‖velocity (miller B 1) (t, x)‖) (𝓝[<] 1) atTop := by
  have h := tendsto_norm_miller hB one_pos hx
  rwa [div_one] at h

/-- If `B + B² = 2`, the pressure of the flow `u(t, x) = B x / (1 - t)` is
`-‖x‖² / (1 - t)²`, for `t ≠ 1`. This is `pressure_miller` at `λ₀ = 1`. -/
theorem pressure_miller_one {B : Space →L[ℝ] Space}
    (hB : B + B ∘L B = (2 : ℝ) • ContinuousLinearMap.id ℝ Space) {t : ℝ} (ht : t ≠ 1)
    (x : Space) : pressure (miller B 1) (t, x) = -(‖x‖ ^ 2 / (1 - t) ^ 2) := by
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  rw [pressure_miller hB (by rwa [one_mul]), amplitude_one]
  field

/-! ## Miller's matrices -/

/-- Two vectors of `ℝ³` with the same three coordinates are equal. -/
private theorem ext3 {x y : Space} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Miller's matrix `A = [[-(1 + r), 0, k], [0, r, 0], [-k, 0, 1]]` (formula (2.8) of the
paper): the strain `diag(-(1 + r), r, 1)` plus a rotation about the second axis, with vorticity
`(0, 2 k, 0)`. For `r = 1` and `k = 0` it is `diag(-2, 1, 1)`. -/
def shape (r k : ℝ) : Space →L[ℝ] Space :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) !![-(1 + r), 0, k; 0, r, 0; -k, 0, 1]

/-- The first coordinate of `shape r k x`. -/
private theorem shape_apply_zero (r k : ℝ) (x : Space) :
    shape r k x 0 = -(1 + r) * x 0 + k * x 2 := by
  simp [shape, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The second coordinate of `shape r k x`. -/
private theorem shape_apply_one (r k : ℝ) (x : Space) : shape r k x 1 = r * x 1 := by
  simp [shape, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The third coordinate of `shape r k x`. -/
private theorem shape_apply_two (r k : ℝ) (x : Space) : shape r k x 2 = -k * x 0 + x 2 := by
  simp [shape, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Miller's matrix `shape r k` has trace zero. -/
private theorem trace_shape (r k : ℝ) : LinearMap.trace ℝ Space (shape r k) = 0 := by
  rw [shape, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq,
    Matrix.trace_fin_three_of]
  ring

/-- Miller's matrix satisfies `A² = 2 r² - r A` if `k² = 1 + r - 2 r²`. -/
theorem shape_sq_apply {r k : ℝ} (hk : k ^ 2 = 1 + r - 2 * r ^ 2) (x : Space) :
    shape r k (shape r k x) = (2 * r ^ 2) • x - r • shape r k x := by
  refine ext3 ?_ ?_ ?_
  · simp only [shape_apply_zero, shape_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(x 0)) * hk
  · simp only [shape_apply_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [shape_apply_zero, shape_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(x 2)) * hk

/-! ## The strain `diag(-2, 1, 1)` -/

/-- The strain matrix `D = diag(-2, 1, 1)` of the axisymmetric flow that compresses along the
first axis and stretches in the plane of the other two: Miller's matrix at `r = 1`, `k = 0`. -/
def strain : Space →L[ℝ] Space := shape 1 0

/-- The strain `D` is symmetric. -/
theorem isSymmetric_strain : strain.IsSymmetric := by
  intro x y
  change ⟪shape 1 0 x, y⟫_ℝ = ⟪x, shape 1 0 y⟫_ℝ
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, shape_apply_zero,
    shape_apply_one, shape_apply_two]
  ring

/-- The strain `D` has trace zero. -/
theorem trace_strain : LinearMap.trace ℝ Space strain = 0 :=
  trace_shape 1 0

/-- The strain `D = diag(-2, 1, 1)` satisfies `D + D² = 2`. -/
theorem strain_add_sq :
    strain + strain ∘L strain = (2 : ℝ) • ContinuousLinearMap.id ℝ Space := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h : strain (strain x) = (2 * 1 ^ 2 : ℝ) • x - (1 : ℝ) • strain x :=
    shape_sq_apply (r := 1) (k := 0) (by norm_num) x
  rw [add_apply, ContinuousLinearMap.comp_apply, h, smul_apply, ContinuousLinearMap.id_apply]
  module

/-- **The hypotheses of `fromRest_blowup`, `miller_blowup` and `not_unique` have an instance.**
The strain `D = diag(-2, 1, 1)` is not zero, is symmetric, has trace zero and satisfies
`D + D² = 2`.

Why it matters: the hypotheses of the three theorems can be met, so the theorems are not
empty. This is one example.
Proof idea: a computation with the entries of the matrix `diag(-2, 1, 1)`. -/
theorem strain_instance :
    strain ≠ 0 ∧ strain.IsSymmetric ∧ LinearMap.trace ℝ Space strain = 0 ∧
      strain + strain ∘L strain = (2 : ℝ) • ContinuousLinearMap.id ℝ Space := by
  refine ⟨fun h ↦ ?_, isSymmetric_strain, trace_strain, strain_add_sq⟩
  have h1 := congrArg (fun A : Space →L[ℝ] Space ↦ A (EuclideanSpace.single 1 1) 1) h
  simp [strain, shape_apply_one] at h1

/-! ## Two solutions from one initial velocity, and a blowup from rest -/

/-- The pressure of the stationary flow `u(x) = A x` of a symmetric matrix `A` is
`-(1/2) ‖A x‖² = -(1/2) ‖u‖²`. For `A = D = diag(-2, 1, 1)` this is
`-2 x₁² - x₂² / 2 - x₃² / 2`, formula (2.39) of Miller's paper. -/
theorem pressure_const_of_symmetric {A : Space →L[ℝ] Space} (hA : A.IsSymmetric) (t : ℝ)
    (x : Space) : pressure (fun _ ↦ A) (t, x) = -(1 / 2 : ℝ) * ‖A x‖ ^ 2 := by
  rw [pressure_apply, acceleration_const, ContinuousLinearMap.comp_apply,
    ← hA.apply_clm x (A x), real_inner_self_eq_norm_sq]

/-- **Two solutions from one initial velocity, with pressures that are unbounded** (Remark 2.11
of Miller's paper, there for `B = diag(-2, 1, 1)`). Let `B` be a symmetric matrix of trace zero
with `B + B² = 2`. For every viscosity `ν` there are two smooth solutions `(u₁, p₁)` and
`(u₂, p₂)` of the unforced equations on `[0, 1) × ℝ³` with the same initial velocity `B x`:
`u₁ = B x` is stationary, with the pressure `p₁ = -(1/2) ‖B x‖²`; the speed of `u₂` tends to
infinity as `t ↑ 1` at every point `x ≠ 0`, and its pressure is `p₂ = -‖x‖² / (1 - t)²`. The two
velocities differ: `u₁ (t, x) ≠ u₂ (t, x)` for some time `0 < t < 1` and some point `x`.

Both pressures grow quadratically in space. At time `0` they differ by the harmonic polynomial
`p₂ - p₁ = -(1/2) ⟪x, B x⟫`. So this is the freedom to add a harmonic polynomial to a pressure
that is unbounded; it is not a statement about solutions of finite energy and is unrelated to
`NavierStokes.nonuniqueness`. By the spectral theorem a symmetric `B` of trace zero with
`B + B² = 2` is `diag(-2, 1, 1)` in an orthonormal frame (not formalized), so up to a rotation
this is one example; the hypotheses hold for `diag(-2, 1, 1)` (`strain_instance`).
The pressure `p₂` is the one of Proposition 1.2 of the paper; formula
(2.38) of its arXiv version 1 has `1 - t` in place of `(1 - t)²`.

Why it matters: without a condition at infinity an initial velocity does not determine the
flow: one continuation is stationary and another blows up at the time `1`.
Proof idea: the stationary flow of `unforced_const` and the flow of `unforced_miller` at
`λ₀ = 1` have the initial velocity `B x`. At the time `1/2` the second one is `2 B x`, which
differs from `B x` at every `x ≠ 0`. -/
theorem not_unique (ν : ℝ) {B : Space →L[ℝ] Space}
    (hB : B + B ∘L B = (2 : ℝ) • ContinuousLinearMap.id ℝ Space)
    (htr : LinearMap.trace ℝ Space B = 0) (hsymm : B.IsSymmetric) :
    ∃ (u₁ u₂ : VelocityField) (p₁ p₂ : PressureField),
      Unforced ν 1 u₁ p₁ ∧ Unforced ν 1 u₂ p₂ ∧ (∀ x : Space, u₁ (0, x) = u₂ (0, x)) ∧
        (∀ t : ℝ, ∀ x : Space, u₁ (t, x) = B x) ∧
        (∀ x : Space, x ≠ 0 → Tendsto (fun t ↦ ‖u₂ (t, x)‖) (𝓝[<] 1) atTop) ∧
        (∀ t : ℝ, ∀ x : Space, p₁ (t, x) = -(1 / 2 : ℝ) * ‖B x‖ ^ 2) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, p₂ (t, x) = -(‖x‖ ^ 2 / (1 - t) ^ 2)) ∧
        ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x : Space, u₁ (t, x) ≠ u₂ (t, x) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : Space)
  have ha : amplitude 1 (1 / 2) = 2 := by
    rw [amplitude_one]
    norm_num
  refine ⟨velocity fun _ ↦ B, velocity (miller B 1), pressure fun _ ↦ B, pressure (miller B 1),
    unforced_const ν 1 htr fun x y ↦ (hsymm (B x) y).trans (hsymm x (B y)),
    unforced_miller ν hB htr fun t ht ↦ by rw [one_mul]; exact ht.2.ne,
    fun x ↦ by simp [miller], fun _ _ ↦ rfl, fun _ hx ↦ tendsto_norm_miller_one hB hx,
    pressure_const_of_symmetric hsymm, fun _ ht x ↦ pressure_miller_one hB ht.2.ne x,
    1 / 2, ⟨by norm_num, by norm_num⟩, x₀, fun h ↦ apply_ne_zero_of_add_sq hB hx₀ ?_⟩
  simp only [velocity_apply, miller, smul_apply, ha, two_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero (B x₀)).symm)

/-- The family `M(t) = ramp t • A`, which is `t A / (1 - t)` for `t ≠ 1` (its Lean value at
`t = 1` is `-A`): it vanishes at time `0`. -/
def fromRest (A : Space →L[ℝ] Space) : ℝ → Space →L[ℝ] Space :=
  fun t ↦ ramp t • A

/-- The speed of the flow from rest `u(t, x) = t A x / (1 - t)` tends to infinity as `t ↑ 1`, at
every point `x` with `A x ≠ 0`. -/
theorem tendsto_norm_fromRest {A : Space →L[ℝ] Space} {x : Space} (hx : A x ≠ 0) :
    Tendsto (fun t ↦ ‖velocity (fromRest A) (t, x)‖) (𝓝[<] 1) atTop :=
  tendsto_norm_velocity_smul (lam := ramp) hx (tendsto_abs_atTop_atTop.comp tendsto_ramp)

/-- For `A ≠ 0` the matrix `ramp t • A` of the flow from rest is not zero at the times of
`(0, 1)`. -/
private theorem fromRest_ne_zero {A : Space →L[ℝ] Space} (h0 : A ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : fromRest A t ≠ 0 :=
  smul_ne_zero (ramp_pos ht).ne' h0

/-- **Unforced flows of infinite energy from rest that blow up at time one, for every viscosity.**
Let `A ≠ 0` be a symmetric matrix of trace zero, for instance `D = diag(-2, 1, 1)`. The fields
`u(t, x) = t A x / (1 - t)` and `p = pressure (fromRest A)` are smooth on `[0, 1) × ℝ³`, have
zero divergence and zero residual at every viscosity `ν`, the velocity vanishes at time `0`, and
the speed tends to infinity as `t ↑ 1` at every point `x` with `A x ≠ 0`, so the clause
`SpeedUnboundedAtOne` holds. The clauses of `CandidateProperties ν u p 0 K` on the supports of
the velocity and of the pressure in the compact set `K` and the clause on the energy fail, see
`fromRest_fails`; the velocity is not square integrable at any time of `(0, 1)`.

Why it matters: without finite energy and compact support the unforced equations have smooth
flows from rest whose speed is unbounded at the time `1`, at every viscosity. Of the clauses of
Theorem 1.1 with force zero, only those on the energy and on the two supports fail.
Proof idea: `unforced_smul` with the amplitude `ramp t = t / (1 - t)`, which vanishes at the
time `0` and tends to infinity as `t ↑ 1`; the speed at `x` is `|ramp t| ‖A x‖`. -/
@[answers unforced : family]
theorem fromRest_blowup (ν : ℝ) {A : Space →L[ℝ] Space} (hA : A.IsSymmetric)
    (htr : LinearMap.trace ℝ Space A = 0) (h0 : A ≠ 0) :
    Unforced ν 1 (velocity (fromRest A)) (pressure (fromRest A)) ∧
      (∀ x : Space, velocity (fromRest A) (0, x) = 0) ∧
      (∀ x : Space, A x ≠ 0 →
        Tendsto (fun t ↦ ‖velocity (fromRest A) (t, x)‖) (𝓝[<] 1) atTop) ∧
      SpeedUnboundedAtOne (velocity (fromRest A)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ¬ SquareIntegrableAtTime (velocity (fromRest A)) t := by
  refine ⟨?_, fun x ↦ by simp [fromRest], fun x hx ↦ tendsto_norm_fromRest hx, ?_,
    fun t ht ↦ ?_⟩
  · exact unforced_smul ν isOpen_Iio Ico_subset_Iio_self contDiffOn_ramp hA htr
  · obtain ⟨x, hx⟩ := ContinuousLinearMap.exists_ne_zero h0
    exact speedUnboundedAtOne_of_tendsto (tendsto_norm_fromRest hx)
  · rw [squareIntegrableAtTime_velocity_iff]
    exact fromRest_ne_zero h0 ht

/-- The pressure of the flow from rest of a symmetric matrix `A` is
`-(1/2) (⟪x, A x⟫ / (1 - t)² + (t / (1 - t))² ‖A x‖²)`, for `t ≠ 1`. -/
theorem pressure_fromRest {A : Space →L[ℝ] Space} (hA : A.IsSymmetric) {t : ℝ} (ht : t ≠ 1)
    (x : Space) :
    pressure (fromRest A) (t, x) =
      -(1 / 2 : ℝ) * (amplitude 1 t ^ 2 * ⟪x, A x⟫_ℝ + ramp t ^ 2 * ‖A x‖ ^ 2) := by
  have hacc : acceleration (fromRest A) t = amplitude 1 t ^ 2 • A + ramp t ^ 2 • (A ∘L A) :=
    acceleration_smul (hasDerivAt_ramp ht) A
  rw [pressure_apply, hacc, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, ← hA.apply_clm x (A x),
    real_inner_self_eq_norm_sq]

/-- At time `0` the flow from rest of a symmetric matrix `A` has the pressure `-(1/2) ⟪x, A x⟫`.
For `A` of trace zero this is a harmonic polynomial; for `A = diag(-2, 1, 1)` it is
`x₁² - x₂² / 2 - x₃² / 2`. The fluid is at rest and is set in motion by a pressure that grows at
infinity.

Why it matters: at the time `0` the velocity vanishes and the pressure does not. The motion is
started from infinity by the pressure, not by a force.
Proof idea: `pressure_fromRest` at `t = 0`, where `ramp 0 = 0` and `amplitude 1 0 = 1`. -/
theorem pressure_fromRest_zero {A : Space →L[ℝ] Space} (hA : A.IsSymmetric) (x : Space) :
    pressure (fromRest A) (0, x) = -(1 / 2 : ℝ) * ⟪x, A x⟫_ℝ := by
  rw [pressure_fromRest hA zero_ne_one, amplitude_zero, ramp_zero]
  ring

/-- A symmetric matrix `A ≠ 0` has a vector `x` with `⟪x, A x⟫ ≠ 0`. -/
private theorem exists_inner_ne_zero {A : Space →L[ℝ] Space} (hA : A.IsSymmetric)
    (h0 : A ≠ 0) : ∃ x : Space, ⟪x, A x⟫_ℝ ≠ 0 := by
  by_contra h
  have h' : ∀ x : Space, ⟪x, A x⟫_ℝ = 0 := fun x ↦ by_contra fun hx ↦ h ⟨x, hx⟩
  have hz := hA.inner_map_self_eq_zero.mp fun x ↦ (real_inner_comm x (A x)).trans (h' x)
  exact h0 (ContinuousLinearMap.ext fun x ↦ by
    simpa using congrArg (fun T : Space →ₗ[ℝ] Space ↦ T x) hz)

/-- **The clauses of Theorem 1.1 that fail for the flows from rest.** Let `A ≠ 0` be a symmetric
matrix. The flow from rest `u(t, x) = t A x / (1 - t)` fails `UniformFiniteEnergy` on `[0, 1)`
because it is not square integrable at the times of `(0, 1)` (the totalized `kineticEnergy` of
such a field is `0`); at every time of `(0, 1)` its velocity is supported in no compact set; and
at time `0` its pressure is supported in no compact set. So for every compact set `K` the clause
on the energy, the clause on the support of the velocity and the clause on the support of the
pressure of `CandidateProperties ν u p 0 K` all fail.

Why it matters: it names what the flows from rest give up: the energy and the two supports. By
`fromRest_blowup` every other clause of Theorem 1.1 holds with force zero if `A` has trace zero.
Proof idea: the matrix `ramp t • A` is not zero for `0 < t < 1`, so
`squareIntegrableAtTime_velocity_iff` and `not_tsupport_subset` apply. The pressure at the time
`0` is `-(1/2) ⟪x, A x⟫`, which is not identically zero for a symmetric `A ≠ 0`, so
`not_tsupport_pressure_subset` applies. -/
theorem fromRest_fails {A : Space →L[ℝ] Space} (hA : A.IsSymmetric) (h0 : A ≠ 0) :
    ¬ UniformFiniteEnergy (Ico 0 1) (velocity (fromRest A)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ K : Set Space, IsCompact K →
        ¬ tsupport (fun x : Space ↦ velocity (fromRest A) (t, x)) ⊆ K) ∧
      ∀ K : Set Space, IsCompact K →
        ¬ tsupport (fun x : Space ↦ pressure (fromRest A) (0, x)) ⊆ K := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨not_uniformFiniteEnergy (t := 1 / 2) ⟨hhalf.1.le, hhalf.2⟩ (fromRest_ne_zero h0 hhalf),
    fun t ht K hK ↦ not_tsupport_subset (fromRest_ne_zero h0 ht) hK, fun K hK ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_inner_ne_zero hA h0
  refine not_tsupport_pressure_subset (x₀ := x) ?_ hK
  rw [pressure_fromRest_zero hA]
  exact mul_ne_zero (by norm_num) hx

end LinearFlow

end NavierStokesR3
