/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.R3.Comparison.FiniteEnergyComparison
import NavierStokes.R3.Scaling.Viscosity
import NavierStokes.Profiles.Residual.Stress.Regularity
import NavierStokes.Robustness.Theorem
import Questions.NavierStokes

/-!
# A flow of Theorem 1.1 from an intermediate time, and what "the force is switched off" means

## Motivation

Questions `force` (Hou's second question; thought experiment `no-force`), `truncation` (Hou's
fourth question) and `unforced` (from Hou's second question; thought experiment `relax`): what
does "the force could be removed" mean for a flow of Theorem 1.1, from some time on or near the
singular point? Theorem 1.1 gives a forced blowup: a smooth force of compact support, a flow
from rest that is smooth for `0 ≤ t < 1`, and unbounded speed as `t ↑ 1`. The unforced problem
asks for a blowup from a smooth datum of finite energy without a force. This module states the
relations between the two that follow from the uniqueness lemma (Lemma 10.5 of the paper) and
from the definitions. All of it is elementary; it fixes what "the force could be removed"
means.

## The idea

A flow of Theorem 1.1 has compact support in space. By the uniqueness lemma a smooth solution of
bounded energy with the same force and the same velocity at one time equals the flow as long as
both exist. A global smooth solution is bounded on compact sets of space-time, and the flow has
unbounded speed inside one compact set as `t ↑ 1`. So no global solution can continue the flow.
This argument starts from any time before the singular time, and it does not see gradients:
only the part of the force that is not a gradient matters, because a gradient `∇ψ` is absorbed
by the pressure `p - ψ` (`residual_sub_potential`). Near a point at which the speed is
unbounded the same remark is an equivalence: the force is a gradient there exactly when the
velocity, with another pressure, solves the unforced equations there.

**From an intermediate time.** For every flow with the properties of Theorem 1.1 at a viscosity
`ν > 0`, every time `0 ≤ T < 1` and every smooth potential `ψ`: from the velocity at time `T`
and with the remaining force `f - ∇ψ`, read from time `T` on, there is no global smooth solution
of bounded energy (`CandidateProperties.no_solution_later`). The case `T = 0`, `ψ = 0` is the
nonexistence clause of Theorem 1.1 for every flow with these properties and every `ν > 0`
(`CandidateProperties.no_global_solution`, the lemma of `NavierStokes.Robustness.Breakdown`,
which this file does not restate; see "Relations").

**The remaining force is not a gradient.** If the unforced equations have a global smooth
solution of bounded energy from the velocity at time `T`, then on `[T, 1)` the force is not the
gradient of a smooth function (`CandidateProperties.not_gradient_of_solution`). This applies at
every time at which the flow is at rest (`CandidateProperties.not_gradient_of_rest`), in
particular at `T = 0`. Read the other way (`CandidateProperties.no_solution_of_force_eq_gradient`,
`unforced_breakdown_of_force_eq_zero`): if the force were a gradient from a time `T < 1` on, the
velocity at time `T` would be a smooth compactly supported datum without a global smooth solution
of bounded energy for the unforced equations. For `ν > 0` this premise contradicts the compact
support of the flow on paper (see "What stays open"), so that form covers no flow of this
class; it is the formal statement of "switching the force off before the singular time".

**Near a singular point.** Every flow with the properties of Theorem 1.1 has a point `(1, x₀)`
below which the speed is unbounded on every backward parabolic cylinder
(`CandidateProperties.exists_singular_point`). For such a point and `0 < r ≤ 1`: the velocity,
with some pressure, is an unforced local singularity on the cylinder of radius `r` if and only
if the force is the gradient of a smooth function on that cylinder
(`CandidateProperties.localSingularity_iff`).

## Main results

The statements in the namespace `NavierStokesR3.ProblemStatement.CandidateProperties` are about
every flow with the properties of Theorem 1.1, `CandidateProperties ν u p f K`, and use none of
the structure of the constructed flow.

* **definition** `NavierStokesR3.Reduction.potentialForce ψ`: the spatial gradient of a
  potential `ψ`, as a field on space-time.
* **definition** `NavierStokesR3.Reduction.GlobalSolution ν f u₀`: a global smooth solution at
  viscosity `ν` with force `f` from the datum `u₀`, with uniformly bounded kinetic energy. For
  `u₀ = 0` it is `GlobalFiniteEnergySolution ν f` (`nonempty_globalSolution_zero`). It is this
  file's own class: the class of Theorem 1.1 with a datum. It is not connected here to the
  classes of the Clay statement files
  (`NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessRn`) or of PDEAtlas.
* **definition** `NavierStokesR3.Reduction.cylinder z r`: the open backward parabolic cylinder
  `(t - r², t) × B(x, r)` below the point `z = (t, x)`.
* **definition** `NavierStokesR3.Reduction.LocalSingularity ν u p z r`: `(u, p)` is a smooth
  solution of the unforced equations at viscosity `ν` on `cylinder z r`, the kinetic energy in
  the ball of the cylinder is bounded uniformly in time, and `u` is unbounded on `cylinder z ρ`
  for every `ρ > 0`. The fields `u = a(t) e`, `p = -a'(t) ⟨e, x⟩` solve the unforced equations
  for every smooth function `a` and are a change of frame, not a singularity; the energy bound
  excludes those with unbounded `a`. The definition asks less than "singular point of a suitable
  weak solution": nothing on `∫∫ ‖∇u‖²` or on the integrability of the pressure, and the
  viscosity may be any real number.
* **all** `NavierStokesR3.Reduction.eq_on_Icc`: Lemma 10.5 on a closed time interval at every
  viscosity `ν > 0`: two smooth divergence-free flows on `[0, T] × ℝ³` with the same residual and
  the same velocity at time `0`, one with compact support and one of bounded energy, have the same
  velocity. `WholeSpaceUniqueness.classical_uniqueness_on_Icc` is the case `ν = 1`; only the
  viscosity is new.
* **general lemma** `NavierStokesR3.Reduction.residual_affine`: the scaling law of the residual for
  all fields: for `ν' b = a ν` the residual at viscosity `ν'` of
  `(a u (a b t + d, b x), a² p (a b t + d, b x))` is `a² b` times the residual at viscosity `ν`
  of `(u, p)` at `(a b t + d, b x)`.
* **general lemma** `NavierStokesR3.Reduction.residual_sub_potential`: subtracting a potential from
  the pressure subtracts its gradient from the residual at the points where the slices in space of
  both are differentiable, for every viscosity and every velocity.
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.no_solution_later`: for `ν > 0`,
  every `0 ≤ T < 1` and every `ψ` smooth on `[T, 1) × ℝ³`, no global smooth solution of uniformly
  bounded energy exists from the datum `u (T, ·)` for the force `f - ∇ψ` read from time `T` on.
  It does not say that the force cannot stop.
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.not_gradient_of_solution`,
  `NavierStokesR3.ProblemStatement.CandidateProperties.not_gradient_of_rest`,
  `NavierStokesR3.ProblemStatement.CandidateProperties.force_not_gradient`: for `ν > 0` the force
  is not the gradient of a smooth function on `[T, 1) × ℝ³`, if the unforced equations have a
  global smooth solution of bounded energy from `u (T, ·)`; in particular if the flow is at rest
  at the time `T`; in particular on `[0, 1) × ℝ³`.
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.no_solution_of_force_eq_gradient`,
  `NavierStokesR3.ProblemStatement.CandidateProperties.unforced_breakdown_of_force_eq_zero`: the
  formal reduction in time, for `ν > 0`: if the force is a gradient, or zero, on `[T, 1) × ℝ³`,
  the unforced equations have no global smooth solution of bounded energy from `u (T, ·)`. On
  paper no flow of the class satisfies the premise.
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.exists_singular_point`: there is
  a point `x₀` of `K` such that the speed is unbounded on the backward parabolic cylinder of
  every radius below `(1, x₀)`. Every real viscosity.
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.localSingularity_iff`: for a
  point `(1, x₀)` below which the speed is unbounded on every cylinder, and `0 < r ≤ 1`: the
  velocity with some pressure is an unforced local singularity on the cylinder of radius `r` if
  and only if the force is the gradient of a smooth function there. Its two directions are
  `NavierStokesR3.ProblemStatement.CandidateProperties.gradient_of_localSingularity` and
  `NavierStokesR3.ProblemStatement.CandidateProperties.localSingularity_of_gradient`. No instance
  of either side is known.
* **family** `NavierStokesR3.RefinedProperties.unbounded_cylinder`: for every flow with
  `RefinedProperties` the point `(1, 0)` is such a point.

## Relations

* Used here: `NavierStokesR3.WholeSpaceUniqueness.classical_uniqueness_on_Icc` (Lemma 10.5 at
  viscosity one) and the rescaling of `NavierStokes.R3.Scaling.Viscosity`
  (`ViscosityScaling.rescale_residual`) give `Reduction.eq_on_Icc`, which gives
  `CandidateProperties.no_solution_later`. `RefinedProperties.unbounded_cylinder` uses
  `NavierStokesR3.RefinedProperties.typeII` of `NavierStokes.Robustness.Theorem`.
* Inside the module the statements in time are corollaries of
  `CandidateProperties.no_solution_later`: `CandidateProperties.no_solution_of_force_eq_gradient`
  is its case of a force that is a gradient on `[T, 1) × ℝ³`,
  `CandidateProperties.unforced_breakdown_of_force_eq_zero` the case `ψ = 0` of that,
  `CandidateProperties.not_gradient_of_solution` its contrapositive,
  `CandidateProperties.not_gradient_of_rest` the case of a time of rest and
  `CandidateProperties.force_not_gradient` the case `T = 0`. An `example` derives from
  `CandidateProperties.no_solution_later` (`T = 0`, `ψ = 0`) the nonexistence clause of
  Theorem 1.1 at every viscosity `ν > 0`, the statement of
  `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution` in
  `NavierStokes.Robustness.Breakdown`, which this module does not import; the default library
  has it at `ν = 1` and for the rescaled constructed flow.
* Generalized later: `NavierStokes.AnalyticForce.uniqueness_on_Icc` asks, in place of compact
  support, that the reference flow has uniformly bounded energy and is bounded with bounded
  spatial gradient. `NavierStokes/AnalyticForce/Relations.lean` proves the statement of
  `Reduction.eq_on_Icc` again from it.
* Used later: `Reduction.residual_affine` in `NavierStokesR3.dilate_residual`
  (`NavierStokes.Relax.Scaling`); `Reduction.residual_sub_potential` in
  `NavierStokesR3.ProblemStatement.CandidateProperties.gauge` (`NavierStokes.Relax.Work`), in
  `NavierStokesR3.CompactFlow.gauge` (`NavierStokes.Relax.Moments`) and in
  `NavierStokesR3.SmoothBlowup.later` (`NavierStokes.Relax.Gap`); `Reduction.eq_on_Icc` in
  `NavierStokes.Experiments.Axisymmetry.eq_rotate_on_Icc` and
  `NavierStokes.Experiments.Shift.SlabSolution.eq_of_gradient`;
  `CandidateProperties.not_gradient_of_rest`, `CandidateProperties.not_gradient_of_solution`,
  `CandidateProperties.localSingularity_of_gradient` and `RefinedProperties.unbounded_cylinder`
  in `NavierStokes.AnalyticForce.Potential`; `Reduction.cylinder` and
  `Reduction.LocalSingularity` in `NavierStokes.ForceCurl.Gauge`,
  `NavierStokes.ForceCurl.Viscosity`, `NavierStokes.ForceCurl.Truncated` and
  `NavierStokes.AnalyticForce.Gaps`; the shift of time `Reduction.later` in
  `NavierStokes.Relax.Gap`, `NavierStokes.Experiments.Shift`,
  `NavierStokes.Experiments.Dependence` and `NavierStokes.Precision.Depth`.

## What stays open

Known on paper, not formalized: (1) for a force that is a gradient on an open time interval, a
smooth solution with `ν > 0` is real analytic in the space variable at each time of that interval
(C. Kahane, 1969; K. Masuda, 1967); an analytic field of compact support is zero. So the force of
a flow with the support properties of Theorem 1.1 is not a gradient on any time slab on which
the velocity is not zero, in particular on no slab `[T, 1)`. In Lean this is proved here only for
the times `T` at which the flow is at rest. (2) Under all hypotheses of Corollary 2.3 of
Constantin, Ignatova and Vicol, which include suitability (with its assumption on the pressure),
a bound for the force in `C²` in space that is uniform up to the singular time, and the two
structural properties that they record for the construction, the force cannot vanish
identically on a backward cylinder below the singular point. To exclude a gradient there, one
must also check that the change of pressure keeps those hypotheses; that check was not made
here. They derive the two properties from the description of the construction and do not
verify the construction itself. One of the two is a Lean theorem (`RefinedProperties.core`);
the other, the anisotropic bounds for the angular mean, is not. No instance of the right side
of `localSingularity_iff` is known. For the construction, a force that vanishes near the
singular point is excluded on paper, conditionally on that second property; a gradient is
excluded only after the check of the pressure. For the velocities of the schedules with gaps of
`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps`, rescaled to any `ν > 0`, Lean proves for
every pressure that the velocity is no unforced local singularity at `(1, 0)`, and that the
force and its curl vanish on no backward cylinder below that point
(`NavierStokes.ForceCurl.exists_force_ne_zero_of_gaps`); the selected schedule is not covered.

Not formalized here: the localization of an unforced local singularity by a cutoff of the
velocity with a correction of the divergence, a known technique which, under suitable regularity
on a shell around the singular point, gives a forced flow whose force vanishes near the point.
Whether an unforced local singularity implies an unforced blowup from smooth data of finite
energy on the whole space is a different question, open as far as we know.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1 and Lemma 10.5.
* C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation*, Clay Mathematics
  Institute, [PDF](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
  Statements (A) and (C): the unforced problem and the problem with a force.
* P. Constantin, M. Ignatova and V. Vicol, *Regularity of asymptotically axisymmetric solutions
  to the 3D Navier-Stokes equations with analytic forcing*,
  [arXiv:2609.20803v2](https://arxiv.org/abs/2609.20803v2). Corollary 2.3, Remark 2.6.
* C. Kahane, *On the spatial analyticity of solutions of the Navier-Stokes equations*, Arch.
  Rational Mech. Anal. 33 (1969), 386–405; K. Masuda, *On the analyticity and the unique
  continuation theorem for solutions of the Navier-Stokes equation*, Proc. Japan Acad. 43 (1967),
  827–832. Cited for the analyticity in space; not opened.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokesR3.Reduction

open ProblemStatement ViscosityScaling
open NavierStokes.ProblemStatement (temporalDerivative spatialDivergence pressureGradient)

open NavierStokes.ResidualRegularity (contDiffOn_pressureGradient)

/-- The field `g` read from the time `T` on: `(s, x) ↦ g (T + s, x)`. -/
def later {V : Type*} (T : ℝ) (g : SpaceTime → V) : SpaceTime → V :=
  fun z ↦ g (T + z.1, z.2)

/-- The time derivative of the field `(t, x) ↦ a • u (c * t + d, b • x)` is `a * c` times the
time derivative of `u` at `(c * t + d, b • x)`, for all real `a`, `b`, `c`, `d`. The time
derivative is the totalized derivative of the tree (`temporalDerivative`, which is zero where the
field is not differentiable in time), which is why no differentiability is assumed. -/
theorem temporalDerivative_affine (a b c d : ℝ) (u : VelocityField) (t : ℝ) (x : ℝ^3) :
    temporalDerivative (fun z ↦ a • u (c * z.1 + d, b • z.2)) t x =
      (a * c) • temporalDerivative u (c * t + d) (b • x) := by
  set g : ℝ → ℝ^3 := fun s ↦ u (s, b • x)
  change deriv (fun s ↦ a • g (c * s + d)) t = (a * c) • deriv g (c * t + d)
  rw [deriv_fun_const_smul_field, deriv_comp_mul_left c (fun y ↦ g (y + d)) t,
    deriv_comp_add_const, smul_smul]

/-- **The scaling law of the residual.** Let `ν' * b = a * ν`. Then for all fields `u`, `p`, every
real `d` and every point `(t, x)` the residual at viscosity `ν'` of the pair
`(a u (a b t + d, b x), a² p (a b t + d, b x))` at `(t, x)` is `a² b` times the residual at
viscosity `ν` of `(u, p)` at `(a b t + d, b x)`. No differentiability is assumed and `a`, `b` may
vanish. The cases in use: `a = b = 1` is the shift of time (`later_residual`); `a = b = l`,
`d = 0` is the parabolic dilation centred at time zero, at the same viscosity; `a = b = l`,
`d = 1 - l²` is the parabolic compression centred at time one (`ParabolicScaling.pull`); `b = a⁻¹`,
`d = 0` is the change of viscosity `ViscosityScaling.rescale_residual`.

Why it matters: the shift of time, the parabolic dilation, the parabolic compression and the
change of viscosity are cases of this one law.
Proof idea: each of the four terms of the residual is homogeneous under the change of
variables. The hypothesis `ν' b = a ν` gives the viscous term the factor `a² b` of the others. -/
theorem residual_affine {ν ν' a b : ℝ} (h : ν' * b = a * ν) (d : ℝ) (u : VelocityField)
    (p : PressureField) (t : ℝ) (x : ℝ^3) :
    navierStokesResidual ν' (fun z ↦ a • u (a * b * z.1 + d, b • z.2))
        (fun z ↦ a ^ 2 • p (a * b * z.1 + d, b • z.2)) t x =
      (a ^ 2 * b) • navierStokesResidual ν u p (a * b * t + d) (b • x) := by
  have h1 : a * (a * b) = a ^ 2 * b := by ring
  have h3 : ν' * (a * b ^ 2) = a ^ 2 * b * ν := by
    rw [show ν' * (a * b ^ 2) = ν' * b * (a * b) by ring, h]
    ring
  rw [navierStokesResidual, temporalDerivative_affine]
  change _ + NavierStokes.ProblemStatement.advection
      (rescale a b fun z ↦ u (a * b * z.1 + d, z.2)) t x -
    ν' • NavierStokes.ProblemStatement.spatialLaplacian
      (rescale a b fun z ↦ u (a * b * z.1 + d, z.2)) t x +
    pressureGradient (rescale (a ^ 2) b fun z ↦ p (a * b * z.1 + d, z.2)) t x = _
  simp only [rescale_advection, rescale_laplacian, rescale_gradient, navierStokesResidual,
    smul_add, smul_sub, smul_smul, h1, h3]
  rfl

/-- The residual of the fields read from time `T` on, at time `s`, is the residual of the fields
at time `T + s`: the equations do not depend on the origin of time. -/
theorem later_residual (ν T : ℝ) (u : VelocityField) (p : PressureField) (s : ℝ) (x : ℝ^3) :
    navierStokesResidual ν (later T u) (later T p) s x =
      navierStokesResidual ν u p (T + s) x := by
  have h := residual_affine (mul_comm ν 1) T u p s x
  simp only [one_mul, one_pow, one_smul] at h
  have hu : later T u = fun z ↦ u (z.1 + T, z.2) :=
    funext fun z ↦ congrArg (fun r ↦ u (r, z.2)) (add_comm T z.1)
  have hp : later T p = fun z ↦ p (z.1 + T, z.2) :=
    funext fun z ↦ congrArg (fun r ↦ p (r, z.2)) (add_comm T z.1)
  rw [hu, hp, add_comm T s]
  exact h

/-- The spatial gradient of a potential `ψ`, as a field on space-time. -/
def potentialForce (ψ : PressureField) : VelocityField :=
  fun z ↦ pressureGradient ψ z.1 z.2

/-- The gradient of a smooth potential is a smooth field on space-time. -/
theorem potentialForce_contDiff {ψ : PressureField} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (potentialForce ψ) :=
  contDiffOn_univ.1 (contDiffOn_pressureGradient isOpen_univ hψ.contDiffOn)

/-- The gradient of a potential vanishes outside the topological support of the potential. -/
theorem potentialForce_eq_zero {ψ : PressureField} {z : SpaceTime} (hz : z ∉ tsupport ψ) :
    potentialForce ψ z = 0 := by
  have h := NavierStokes.ResidualRegularity.pressureGradient_congr
    (notMem_tsupport_iff_eventuallyEq.1 hz)
  rw [potentialForce, h]
  simp [pressureGradient]

/-- **A gradient force is absorbed by the pressure.** At a point where the spatial slices of `p`
and `ψ` are differentiable, the residual of `(u, p - ψ)` is the residual of `(u, p)` minus the
gradient of `ψ`, for every viscosity and every velocity.

Why it matters: the equations do not see the gradient part of a force. So "the force can be
removed" has to mean "the force is a gradient".
Proof idea: the pressure enters the residual only through its gradient, which is additive. -/
theorem residual_sub_potential (ν : ℝ) (u : VelocityField) {p ψ : PressureField} {t : ℝ}
    {x : ℝ^3} (hp : DifferentiableAt ℝ (fun y : ℝ^3 ↦ p (t, y)) x)
    (hψ : DifferentiableAt ℝ (fun y : ℝ^3 ↦ ψ (t, y)) x) :
    navierStokesResidual ν u (fun z ↦ p z - ψ z) t x =
      navierStokesResidual ν u p t x - potentialForce ψ (t, x) := by
  have h := NavierStokes.ResidualCalculus.pressureGradient_add (fun z ↦ p z - ψ z) ψ t x
    (hp.sub hψ) hψ
  rw [show (fun z : SpaceTime ↦ p z - ψ z + ψ z) = p from funext fun z ↦ sub_add_cancel _ _] at h
  unfold navierStokesResidual potentialForce
  rw [h]
  abel

/-- A global smooth solution at viscosity `ν` with force `f` from the datum `u₀`, with uniformly
bounded kinetic energy on `[0, ∞)`. The equation is imposed at positive times and the datum at
time zero, as in `GlobalFiniteEnergySolution`, which is the case `u₀ = 0`. -/
structure GlobalSolution (ν : ℝ) (f : VelocityField) (u₀ : ℝ^3 → ℝ^3) where
  /-- The velocity of the solution. -/
  velocity : VelocityField
  /-- The pressure of the solution. -/
  pressure : PressureField
  velocity_smooth : ContDiffOn ℝ ∞ velocity futureDomain
  pressure_smooth : ContDiffOn ℝ ∞ pressure futureDomain
  initial_velocity : ∀ x : ℝ^3, velocity (0, x) = u₀ x
  divergence_free : ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ^3, spatialDivergence velocity t x = 0
  navier_stokes : ∀ t ∈ Ioi (0 : ℝ), ∀ x : ℝ^3,
    navierStokesResidual ν velocity pressure t x = f (t, x)
  energy_bounded : UniformFiniteEnergy (Ici 0) velocity

/-- From the zero datum, `GlobalSolution ν f 0` is the class `GlobalFiniteEnergySolution ν f` of
Theorem 1.1.

Why it matters: a statement about `GlobalSolution` from rest is a statement about the class of
solutions of Theorem 1.1.
Proof idea: the two structures have the same fields. -/
theorem nonempty_globalSolution_zero {ν : ℝ} {f : VelocityField} :
    Nonempty (GlobalSolution ν f 0) ↔ Nonempty (GlobalFiniteEnergySolution ν f) :=
  ⟨fun ⟨s⟩ ↦ ⟨⟨s.velocity, s.pressure, s.velocity_smooth, s.pressure_smooth,
      s.initial_velocity, s.divergence_free, s.navier_stokes, s.energy_bounded⟩⟩,
    fun ⟨s⟩ ↦ ⟨⟨s.velocity, s.pressure, s.velocity_smooth, s.pressure_smooth,
      s.zero_initial_velocity, s.divergence_free, s.navier_stokes, s.energy_bounded⟩⟩⟩

/-- From a datum that vanishes, the fluid at rest is a global solution of the unforced equations
at every viscosity. -/
theorem nonempty_globalSolution_of_rest (ν : ℝ) {u₀ : ℝ^3 → ℝ^3} (h : ∀ x, u₀ x = 0) :
    Nonempty (GlobalSolution ν 0 u₀) :=
  ⟨{  velocity := fun _ ↦ 0
      pressure := fun _ ↦ 0
      velocity_smooth := contDiffOn_const
      pressure_smooth := contDiffOn_const
      initial_velocity := fun x ↦ (h x).symm
      divergence_free := fun t _ x ↦ by
        simp [spatialDivergence, NavierStokes.ProblemStatement.spatialDerivative]
      navier_stokes := fun t _ x ↦ by
        simp [navierStokesResidual, temporalDerivative, NavierStokes.ProblemStatement.advection,
          NavierStokes.ProblemStatement.spatialLaplacian,
          NavierStokes.ProblemStatement.spatialDerivative, pressureGradient]
      energy_bounded := ⟨0, le_rfl, fun t _ ↦
        ⟨by simp [SquareIntegrableAtTime], by simp [kineticEnergy]⟩⟩ }⟩

/-- **Lemma 10.5 at every positive viscosity.** For `ν > 0` and `T > 0`, let `(u, p)`, `(v, q)` be
smooth on `[0, T] × ℝ³`, divergence free, with the same Navier–Stokes residual at viscosity `ν`
at every time of `(0, T)` and the same velocity at time `0`. If every spatial slice of `u` is
supported in one compact set and `v` has uniformly bounded kinetic energy, then `u = v` on
`[0, T] × ℝ³`.

Why it matters: it is the uniqueness on which the statements of this file in time rest, at the
viscosity of the flow and not only at viscosity one.
Proof idea: this is `WholeSpaceUniqueness.classical_uniqueness_on_Icc` with the viscosity `ν`
in place of `1`, by the rescaling (10.22) of the paper: the fields `ν^(-1/2) u (t, ν^(1/2) x)`
and `ν⁻¹ p (t, ν^(1/2) x)` solve the equations at viscosity one. -/
theorem eq_on_Icc {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {u v : VelocityField} {p q : PressureField} {K : Set ℝ^3}
    (hu : ContDiffOn ℝ ∞ u (Comparison.slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (Comparison.slab 0 T))
    (hp : ContDiffOn ℝ ∞ p (Comparison.slab 0 T))
    (hq : ContDiffOn ℝ ∞ q (Comparison.slab 0 T))
    (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x ↦ u (t, x)) ⊆ K)
    (hev : UniformFiniteEnergy (Icc (0 : ℝ) T) v)
    (hdu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence v t x = 0)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x,
      navierStokesResidual ν u p t x = navierStokesResidual ν v q t x)
    (hzero : ∀ x, u (0, x) = v (0, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, u (t, x) = v (t, x) := by
  set a : ℝ := (Real.sqrt ν)⁻¹ with ha
  have ha0 : a ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hν).ne'
  have hμ : a ^ 2 * ν = 1 := by
    rw [ha, inv_pow, Real.sq_sqrt hν.le]
    exact inv_mul_cancel₀ hν.ne'
  have hres (w : VelocityField) (r : PressureField) (t : ℝ) (x : ℝ^3) :
      navierStokesResidual 1 (rescale a a⁻¹ w) (rescale (a ^ 2) a⁻¹ r) t x =
        a • navierStokesResidual ν w r t (a⁻¹ • x) := by
    have h := rescale_residual ν a ha0 w r t x
    rwa [hμ] at h
  have hK' : IsCompact ((fun x : ℝ^3 ↦ a • x) '' K) := hK.image (continuous_id.const_smul a)
  have hsupp' : ∀ t ∈ Icc (0 : ℝ) T,
      tsupport (fun x ↦ rescale a a⁻¹ u (t, x)) ⊆ (fun x : ℝ^3 ↦ a • x) '' K := fun t ht ↦ by
    simpa only [rescale, inv_inv] using
      ProblemStatement.tsupport_spatialScale_subset (hsupp t ht) a a⁻¹ (inv_ne_zero ha0)
  have key := WholeSpaceUniqueness.classical_uniqueness_on_Icc hT
    (rescale_smooth_on hu a a⁻¹) (rescale_smooth_on hv a a⁻¹)
    (rescale_smooth_on hp (a ^ 2) a⁻¹) (rescale_smooth_on hq (a ^ 2) a⁻¹) hK' hsupp'
    (hev.spatial_smul a a⁻¹ (inv_ne_zero ha0))
    (fun t ht x ↦ by rw [rescale_divergence, hdu t ht, mul_zero])
    (fun t ht x ↦ by rw [rescale_divergence, hdv t ht, mul_zero])
    (fun t ht x ↦ by rw [hres, hres, hNS t ht])
    (fun x ↦ by simp only [rescale, hzero])
  intro t ht x
  have h := key t ht (a • x)
  simp only [rescale, smul_smul, inv_mul_cancel₀ ha0, one_smul] at h
  exact smul_right_injective _ ha0 h

/-- The open backward parabolic cylinder `(t - r², t) × B(x, r)` below the point `z = (t, x)`. -/
def cylinder (z : SpaceTime) (r : ℝ) : Set SpaceTime :=
  Ioo (z.1 - r ^ 2) z.1 ×ˢ Metric.ball z.2 r

/-- A backward parabolic cylinder is open. -/
theorem isOpen_cylinder (z : SpaceTime) (r : ℝ) : IsOpen (cylinder z r) :=
  isOpen_Ioo.prod Metric.isOpen_ball

/-- An unforced local singularity at the point `z`: on the backward parabolic cylinder of radius
`r` below `z` the fields `(u, p)` are smooth, divergence free and solve the Navier–Stokes
equations at viscosity `ν` without force; the kinetic energy in the ball of the cylinder is
bounded uniformly in time; and the speed is unbounded on the cylinder of every radius `ρ > 0`
below `z`. -/
structure LocalSingularity (ν : ℝ) (u : VelocityField) (p : PressureField) (z : SpaceTime)
    (r : ℝ) : Prop where
  radius_pos : 0 < r
  velocity_smooth : ContDiffOn ℝ ∞ u (cylinder z r)
  pressure_smooth : ContDiffOn ℝ ∞ p (cylinder z r)
  divergence_free : ∀ w ∈ cylinder z r, spatialDivergence u w.1 w.2 = 0
  unforced : ∀ w ∈ cylinder z r, navierStokesResidual ν u p w.1 w.2 = 0
  energy_bounded : ∃ E : ℝ, ∀ t ∈ Ioo (z.1 - r ^ 2) z.1,
    IntegrableOn (fun x : ℝ^3 ↦ ‖u (t, x)‖ ^ 2) (Metric.ball z.2 r) ∧
      ∫ x in Metric.ball z.2 r, ‖u (t, x)‖ ^ 2 ≤ E
  unbounded : ∀ ρ : ℝ, 0 < ρ → ∀ M : ℝ, ∃ w ∈ cylinder z ρ, M < ‖u w‖

/-- A cylinder of radius at most one below a point of time one lies in the open set of times
`0 < t < 1`. -/
theorem cylinder_time_mem (x₀ : ℝ^3) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {w : SpaceTime}
    (hw : w ∈ cylinder ((1 : ℝ), x₀) r) : w.1 ∈ Ioo (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) - r ^ 2 < w.1 := hw.1.1
  exact ⟨by nlinarith, hw.1.2⟩

/-- A cylinder of radius at most one below a point of time one lies before the singular time. -/
theorem cylinder_subset_preSingularDomain (x₀ : ℝ^3) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    cylinder ((1 : ℝ), x₀) r ⊆ preSingularDomain := fun _ hw ↦
  ⟨⟨(cylinder_time_mem x₀ hr hr1 hw).1.le, (cylinder_time_mem x₀ hr hr1 hw).2⟩, mem_univ _⟩

/-- The spatial slice of a field that is smooth on a cylinder is differentiable at every point
of the cylinder. -/
theorem differentiableAt_slice {q : PressureField} {z : SpaceTime} {r : ℝ}
    (hq : ContDiffOn ℝ ∞ q (cylinder z r)) {w : SpaceTime} (hw : w ∈ cylinder z r) :
    DifferentiableAt ℝ (fun y : ℝ^3 ↦ q (w.1, y)) w.2 :=
  ((hq.contDiffAt ((isOpen_cylinder z r).mem_nhds hw)).comp w.2
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

end NavierStokesR3.Reduction

namespace NavierStokesR3

open ProblemStatement Reduction
open NavierStokes.ProblemStatement (spatialDivergence)

variable {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}

/-- A global smooth solution of bounded energy from the velocity at a time `T < 1` of a flow of
Theorem 1.1, for the remaining force `f - ∇ψ` read from time `T` on, equals the flow read from
time `T` on. -/
private theorem ProblemStatement.CandidateProperties.eq_later (hν : 0 < ν)
    (hc : CandidateProperties ν u p f K) {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) {ψ : PressureField}
    (hψ : ContDiffOn ℝ ∞ ψ (Ico T 1 ×ˢ univ)) {g : VelocityField}
    (hg : ∀ s ∈ Ioo (0 : ℝ) (1 - T), ∀ x : ℝ^3,
      g (s, x) = f (T + s, x) - potentialForce ψ (T + s, x))
    (v : GlobalSolution ν g (fun x ↦ u (T, x))) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (1 - T))
    (x : ℝ^3) : u (T + s, x) = v.velocity (s, x) := by
  rcases hs.1.eq_or_lt with rfl | hpos
  · simpa using (v.initial_velocity x).symm
  have hsub : Comparison.slab 0 s ⊆ futureDomain := fun z hz ↦ ⟨hz.1.1, hz.2⟩
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s) : T + t ∈ Ico T 1 :=
    ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩
  have hmem' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s) : T + t ∈ Ico (0 : ℝ) 1 :=
    ⟨hT.1.trans (hmem t ht).1, (hmem t ht).2⟩
  have hmaps : MapsTo (fun z : SpaceTime ↦ (T + z.1, z.2)) (Comparison.slab 0 s)
      (Ico T 1 ×ˢ univ) := fun z hz ↦ ⟨hmem z.1 hz.1, mem_univ _⟩
  have hsubT : Ico T 1 ×ˢ (univ : Set ℝ^3) ⊆ preSingularDomain :=
    fun z hz ↦ ⟨⟨hT.1.trans hz.1.1, hz.1.2⟩, mem_univ _⟩
  have hshift : ContDiff ℝ ∞ (fun z : SpaceTime ↦ (T + z.1, z.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hpψ : ContDiffOn ℝ ∞ (fun z ↦ p z - ψ z) (Ico T 1 ×ˢ univ) :=
    (hc.pressure_smooth.mono hsubT).sub hψ
  exact eq_on_Icc hν hpos (u := later T u) (p := later T (fun z ↦ p z - ψ z))
    ((hc.velocity_smooth.mono hsubT).comp hshift.contDiffOn hmaps) (v.velocity_smooth.mono hsub)
    (hpψ.comp hshift.contDiffOn hmaps) (v.pressure_smooth.mono hsub)
    hc.support_compact (fun t ht ↦ hc.velocity_support (T + t) (hmem' t ht))
    (v.energy_bounded.mono fun _ ht ↦ ht.1)
    (fun t ht x ↦ hc.divergence_free (T + t) (hmem' t ⟨ht.1.le, ht.2.le⟩) x)
    (fun t ht x ↦ v.divergence_free t ht.1.le x)
    (fun t ht x ↦ by
      have h1 : T + t ∈ Ico T 1 := hmem t ⟨ht.1.le, ht.2.le⟩
      have h0 : T + t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hT.1, ht.1], h1.2⟩
      rw [later_residual, residual_sub_potential ν u
          ((hc.pressure_smooth.contDiff_prodMk_right ⟨h0.1.le, h0.2⟩).differentiable
            (by simp) x)
          ((hψ.contDiff_prodMk_right h1).differentiable (by simp) x),
        hc.navier_stokes (T + t) h0, v.navier_stokes t ht.1,
        hg t ⟨ht.1, by linarith [ht.2, hs.2]⟩ x])
    (fun x ↦ by simpa [later] using (v.initial_velocity x).symm)
    s ⟨hs.1, le_rfl⟩ x

/-- **From every intermediate time the remaining force still leads to the breakdown.** Let
`(u, p, f)` have the properties of Theorem 1.1 at a viscosity `ν > 0`, let `0 ≤ T < 1`, let `ψ`
be smooth on `[T, 1) × ℝ³`, and let `g` be a force with `g (s, ·) = f (T + s, ·) - ∇ψ (T + s, ·)`
for `0 < s < 1 - T`. Then there is no global smooth solution of uniformly bounded energy with
force `g` from the datum `u (T, ·)`.

Why it matters: the breakdown of Theorem 1.1 does not depend on the start from rest. From the
state of the flow at any later time, and in every smooth pressure gauge, the rest of the force
still has no global solution. The statement does not say that the force cannot stop before the
singular time.
Proof idea: a global solution would equal the flow read from time `T` on, by the uniqueness
lemma `Reduction.eq_on_Icc` on every interval `[0, s]` with `s < 1 - T`. It is bounded on the
compact set `[0, 1 - T] × K`, and the flow has unbounded speed at points of `K` as `t ↑ 1`. -/
@[answers force truncation : all]
theorem ProblemStatement.CandidateProperties.no_solution_later (hν : 0 < ν)
    (hc : CandidateProperties ν u p f K) {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) {ψ : PressureField}
    (hψ : ContDiffOn ℝ ∞ ψ (Ico T 1 ×ˢ univ)) {g : VelocityField}
    (hg : ∀ s ∈ Ioo (0 : ℝ) (1 - T), ∀ x : ℝ^3,
      g (s, x) = f (T + s, x) - potentialForce ψ (T + s, x)) :
    ¬ Nonempty (GlobalSolution ν g (fun x ↦ u (T, x))) := by
  rintro ⟨v⟩
  have hsubset : Icc (0 : ℝ) (1 - T) ×ˢ K ⊆ futureDomain := fun _ hz ↦ ⟨hz.1.1, mem_univ _⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hc.support_compact).exists_bound_of_continuousOn
    (v.velocity_smooth.continuousOn.mono hsubset)
  have hpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨t, x, ht, hnear, hlarge⟩ :=
    hc.speed_unbounded (max M 1) hpos (1 - T) (by linarith [hT.2])
  have hx : x ∈ K := by
    by_contra hnot
    have hzero : u (t, x) = 0 := by
      by_contra hne
      exact hnot (hc.velocity_support t ⟨ht.1.le, ht.2⟩ (subset_tsupport _ hne))
    rw [hzero, norm_zero] at hlarge
    exact (not_lt_of_ge hpos.le) hlarge
  have hs : t - T ∈ Ico (0 : ℝ) (1 - T) := ⟨by linarith, by linarith [ht.2]⟩
  have heq := hc.eq_later hν hT hψ hg v hs x
  rw [show T + (t - T) = t by ring] at heq
  have hb := hM (t - T, x) ⟨⟨hs.1, hs.2.le⟩, hx⟩
  rw [heq] at hlarge
  exact (not_lt_of_ge (hb.trans (le_max_left M 1))) hlarge

-- The case `T = 0`, `ψ = 0` of `no_solution_later` is the nonexistence clause of Theorem 1.1 at
-- every positive viscosity, the statement of `CandidateProperties.no_global_solution` in
-- `NavierStokes.Robustness.Breakdown` (not imported here).
example (hν : 0 < ν) (hc : CandidateProperties ν u p f K) :
    ¬ Nonempty (GlobalFiniteEnergySolution ν f) := by
  rw [← nonempty_globalSolution_zero]
  have h := hc.no_solution_later hν (T := 0) ⟨le_rfl, zero_lt_one⟩ (ψ := fun _ ↦ 0)
    contDiffOn_const (g := f) fun s _ x ↦ by
      simp [potentialForce, NavierStokes.ProblemStatement.pressureGradient]
  rwa [show (fun x : ℝ^3 ↦ u (0, x)) = 0 from funext hc.zero_initial_velocity] at h

/-- **The formal reduction in time.** Let `(u, p, f)` have the properties of Theorem 1.1 at a
viscosity `ν > 0` and let `0 ≤ T < 1`. If on `[T, 1) × ℝ³` the force is the gradient of a smooth
function `ψ`, then the unforced equations have no global smooth solution of uniformly bounded
energy from the datum `u (T, ·)`. For `ν > 0` the premise contradicts the compact support of the
flow on paper (analyticity in space; see the module docstring), so no flow of this class
satisfies it; `not_gradient_of_solution` is the same statement read the other way.

Why it matters: it is the formal statement of "the force is switched off, up to a gradient,
from the time `T` on": the velocity at time `T` would then be a datum of an unforced breakdown.
Proof idea: `no_solution_later` with the potential `ψ`, for which the remaining force is zero. -/
theorem ProblemStatement.CandidateProperties.no_solution_of_force_eq_gradient (hν : 0 < ν)
    (hc : CandidateProperties ν u p f K) {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) {ψ : PressureField}
    (hψ : ContDiffOn ℝ ∞ ψ (Ico T 1 ×ˢ univ))
    (hgrad : ∀ t ∈ Ico T 1, ∀ x : ℝ^3, f (t, x) = potentialForce ψ (t, x)) :
    ¬ Nonempty (GlobalSolution ν 0 (fun x ↦ u (T, x))) :=
  hc.no_solution_later hν hT hψ fun s hs x ↦ by
    rw [hgrad (T + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x, sub_self]
    rfl

/-- **The formal reduction in time, with the datum.** Let `(u, p, f)` have the properties of
Theorem 1.1 at a viscosity `ν > 0` and let `0 ≤ T < 1`. If `f` vanishes on `[T, 1) × ℝ³`, then
`u (T, ·)` is a smooth divergence-free datum of compact support from which the unforced
equations at viscosity `ν` have no global smooth solution of uniformly bounded energy. For
`ν > 0` the premise contradicts the compact support of the flow on paper; see the module
docstring.

Why it matters: it names what a force that stops at the time `T` would leave behind: a smooth
datum of compact support without a global solution of the unforced equations in the class of
bounded energy.
Proof idea: `no_solution_of_force_eq_gradient` with `ψ = 0`. Smoothness, compact support and
zero divergence of the datum are clauses of the properties of Theorem 1.1. -/
theorem ProblemStatement.CandidateProperties.unforced_breakdown_of_force_eq_zero (hν : 0 < ν)
    (hc : CandidateProperties ν u p f K) {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1)
    (hoff : ∀ t ∈ Ico T 1, ∀ x : ℝ^3, f (t, x) = 0) :
    ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (T, x)) ∧ HasCompactSupport (fun x : ℝ^3 ↦ u (T, x)) ∧
      (∀ x : ℝ^3, spatialDivergence u T x = 0) ∧
      ¬ Nonempty (GlobalSolution ν 0 (fun x ↦ u (T, x))) :=
  ⟨hc.velocity_smooth.contDiff_prodMk_right hT,
    hc.support_compact.of_isClosed_subset (isClosed_tsupport _) (hc.velocity_support T hT),
    hc.divergence_free T hT,
    hc.no_solution_of_force_eq_gradient hν hT (ψ := fun _ ↦ 0) contDiffOn_const
      fun t ht x ↦ by
        simp [hoff t ht x, potentialForce, NavierStokes.ProblemStatement.pressureGradient]⟩

/-- **The force must act, and not as a gradient, after every time from which the unforced
equations are solvable.** Let `(u, p, f)` have the properties of Theorem 1.1 at a viscosity
`ν > 0` and let `0 ≤ T < 1`. If the unforced equations have a global smooth solution of
uniformly bounded energy from the datum `u (T, ·)`, then on `[T, 1) × ℝ³` the force is not the
gradient of a smooth function; in particular it does not vanish there.

Why it matters: after every time from which the unforced equations are solvable the force is
needed, and it is needed as more than a gradient.
Proof idea: the contrapositive of `no_solution_of_force_eq_gradient`. -/
theorem ProblemStatement.CandidateProperties.not_gradient_of_solution (hν : 0 < ν)
    (hc : CandidateProperties ν u p f K) {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1)
    (hs : Nonempty (GlobalSolution ν 0 (fun x ↦ u (T, x)))) :
    ¬ ∃ ψ : PressureField, ContDiffOn ℝ ∞ ψ (Ico T 1 ×ˢ univ) ∧
      ∀ t ∈ Ico T 1, ∀ x : ℝ^3, f (t, x) = potentialForce ψ (t, x) :=
  fun ⟨_, hψ, hgrad⟩ ↦ hc.no_solution_of_force_eq_gradient hν hT hψ hgrad hs

/-- **After a time of rest the force is not a gradient.** Let `(u, p, f)` have the properties of
Theorem 1.1 at a viscosity `ν > 0`. If the flow is at rest at a time `0 ≤ T < 1`, then on
`[T, 1) × ℝ³` the force is not the gradient of a smooth function.

Why it matters: a time of rest is the case in which the hypothesis of
`not_gradient_of_solution` is known to hold.
Proof idea: the fluid at rest solves the unforced equations (`nonempty_globalSolution_of_rest`),
so `not_gradient_of_solution` applies. -/
theorem ProblemStatement.CandidateProperties.not_gradient_of_rest (hν : 0 < ν)
    (hc : CandidateProperties ν u p f K) {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1)
    (hrest : ∀ x : ℝ^3, u (T, x) = 0) :
    ¬ ∃ ψ : PressureField, ContDiffOn ℝ ∞ ψ (Ico T 1 ×ˢ univ) ∧
      ∀ t ∈ Ico T 1, ∀ x : ℝ^3, f (t, x) = potentialForce ψ (t, x) :=
  hc.not_gradient_of_solution hν hT (nonempty_globalSolution_of_rest ν hrest)

/-- **The force is not a gradient.** For a flow with the properties of Theorem 1.1 at a viscosity
`ν > 0`, the force is not the gradient of a smooth function on `[0, 1) × ℝ³`. No support or decay
of the potential is assumed.

Why it matters: no change of the pressure removes the force of a flow of Theorem 1.1 on the
whole interval before the singular time. That the force is a gradient on no time slab on which
the flow moves is an argument on paper (analyticity in space) and is not proved in Lean.
Proof idea: `not_gradient_of_rest` at the time `T = 0`, at which the flow is at rest. -/
@[answers force : all]
theorem ProblemStatement.CandidateProperties.force_not_gradient (hν : 0 < ν)
    (hc : CandidateProperties ν u p f K) :
    ¬ ∃ ψ : PressureField, ContDiffOn ℝ ∞ ψ (Ico (0 : ℝ) 1 ×ˢ univ) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3, f (t, x) = potentialForce ψ (t, x) :=
  hc.not_gradient_of_rest hν ⟨le_rfl, zero_lt_one⟩ hc.zero_initial_velocity

/-- **Every flow of Theorem 1.1 has a singular point.** For a flow with the properties of
Theorem 1.1 there is a point `x₀` of the compact set `K` such that the speed is unbounded on the
backward parabolic cylinder of every radius below `(1, x₀)`. The viscosity is any real number.

Why it matters: the question whether the force is needed near the blowup has a place at which
it can be asked. `localSingularity_iff` is about such a point.
Proof idea: for every `n` there is a point at which the speed exceeds `n + 1` at a time after
`1 - 1 / (n + 1)`. These points lie in the compact set `K`. A subsequence of them converges,
and its limit is `x₀`. -/
@[answers force unforced : all]
theorem ProblemStatement.CandidateProperties.exists_singular_point
    (hc : CandidateProperties ν u p f K) :
    ∃ x₀ ∈ K, ∀ ρ : ℝ, 0 < ρ → ∀ M : ℝ, ∃ w ∈ cylinder ((1 : ℝ), x₀) ρ, M < ‖u w‖ := by
  -- for every `n` a time after `1 - 1 / (n + 1)` and a point with speed above `n + 1`
  have hex : ∀ n : ℕ, ∃ t : ℝ, ∃ x : ℝ^3, t ∈ Ioo (0 : ℝ) 1 ∧
      1 - 1 / ((n : ℝ) + 1) < t ∧ (n : ℝ) + 1 < ‖u (t, x)‖ :=
    fun n ↦ hc.speed_unbounded ((n : ℝ) + 1) (by positivity) (1 / ((n : ℝ) + 1))
      (by positivity)
  choose t x ht hnear hlarge using hex
  -- these points lie in the compact set `K`, outside of which the velocity vanishes
  have hxK : ∀ n, x n ∈ K := by
    intro n
    by_contra hnot
    have hzero : u (t n, x n) = 0 := by
      by_contra hne
      exact hnot (hc.velocity_support (t n) ⟨(ht n).1.le, (ht n).2⟩ (subset_tsupport _ hne))
    have hl := hlarge n
    rw [hzero, norm_zero] at hl
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  -- a subsequence of the points converges to a point `x₀` of `K`
  obtain ⟨x₀, hx₀, φ, hφ, hlim⟩ := hc.support_compact.tendsto_subseq hxK
  refine ⟨x₀, hx₀, fun ρ hρ M ↦ ?_⟩
  -- far along the subsequence the point lies in the cylinder of radius `ρ`, with speed above `M`
  have h1 : ∀ᶠ n in atTop, dist (x (φ n)) x₀ < ρ := (Metric.tendsto_nhds.1 hlim) ρ hρ
  have h2 : ∀ᶠ n : ℕ in atTop, max M (1 / ρ ^ 2) < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop _
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  have hφn : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ.id_le n
  have hk : (1 : ℝ) / ρ ^ 2 < (φ n : ℝ) + 1 := by
    linarith [le_max_right M (1 / ρ ^ 2)]
  have hρ2 : (0 : ℝ) < ρ ^ 2 := by positivity
  have hsmall : 1 / ((φ n : ℝ) + 1) < ρ ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have h := (div_lt_iff₀ hρ2).1 hk
    rw [mul_comm]
    exact h
  refine ⟨(t (φ n), x (φ n)), ⟨⟨?_, (ht (φ n)).2⟩, Metric.mem_ball.2 hn1⟩, ?_⟩
  · change (1 : ℝ) - ρ ^ 2 < t (φ n)
    linarith [hnear (φ n)]
  · have hl := hlarge (φ n)
    linarith [le_max_left M (1 / ρ ^ 2)]

/-- **A gradient force near a singular point gives an unforced local singularity.** Let
`(u, p, f)` have the properties of Theorem 1.1 at a viscosity `ν` (any real number). If on the
backward parabolic cylinder of radius `0 < r ≤ 1` below a point `(1, x₀)` the force is the
gradient of a smooth function `ψ`, and the speed is unbounded on every cylinder below that
point, then `(u, p - ψ)` is an unforced local singularity at `(1, x₀)`.

Why it matters: it is the direction of `localSingularity_iff` that turns a force which is a
gradient near the singular point into an unforced local singularity.
Proof idea: the pressure `p - ψ` absorbs the gradient (`residual_sub_potential`). Smoothness,
zero divergence and the bound for the energy in the ball are clauses of the properties of
Theorem 1.1. -/
theorem ProblemStatement.CandidateProperties.localSingularity_of_gradient
    (hc : CandidateProperties ν u p f K) {x₀ : ℝ^3} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {ψ : PressureField} (hψ : ContDiffOn ℝ ∞ ψ (cylinder ((1 : ℝ), x₀) r))
    (hgrad : ∀ w ∈ cylinder ((1 : ℝ), x₀) r, f w = potentialForce ψ w)
    (hunb : ∀ ρ : ℝ, 0 < ρ → ∀ M : ℝ, ∃ w ∈ cylinder ((1 : ℝ), x₀) ρ, M < ‖u w‖) :
    LocalSingularity ν u (fun z ↦ p z - ψ z) ((1 : ℝ), x₀) r := by
  have hsub := cylinder_subset_preSingularDomain x₀ hr hr1
  have hp := hc.pressure_smooth.mono hsub
  obtain ⟨E, -, hE⟩ := hc.energy_bounded
  refine ⟨hr, hc.velocity_smooth.mono hsub, hp.sub hψ,
    fun w hw ↦ hc.divergence_free w.1 (hsub hw).1 w.2, fun w hw ↦ ?_, ⟨2 * E, fun t ht ↦ ?_⟩,
    hunb⟩
  · rw [residual_sub_potential ν u (differentiableAt_slice hp hw) (differentiableAt_slice hψ hw),
      hc.navier_stokes w.1 (cylinder_time_mem x₀ hr hr1 hw) w.2]
    exact sub_eq_zero.2 (hgrad w hw)
  · have ht1 : t ∈ Ico (0 : ℝ) 1 := by
      have h := cylinder_time_mem x₀ hr hr1 (w := (t, x₀)) ⟨ht, Metric.mem_ball_self hr⟩
      exact ⟨h.1.le, h.2⟩
    obtain ⟨hI, hk⟩ := hE t ht1
    refine ⟨hI.integrableOn, (setIntegral_le_integral hI
      (Eventually.of_forall fun x ↦ sq_nonneg _)).trans ?_⟩
    unfold kineticEnergy at hk
    linarith

/-- **An unforced local singularity near a singular point makes the force a gradient there.** Let
`(u, p, f)` have the properties of Theorem 1.1 at viscosity `ν`. If `u` with some pressure `q` is
an unforced local singularity on the backward parabolic cylinder of radius `0 < r ≤ 1` below
`(1, x₀)`, then on that cylinder `f` is the gradient of the smooth function `p - q`.

Why it matters: it is the other direction of `localSingularity_iff`. An unforced local
singularity of the velocity leaves on the cylinder no part of the force that is not a gradient.
Proof idea: on the cylinder the residual of `(u, p)` is `f` and the residual of `(u, q)` is
zero, and the two differ by the gradient of `p - q` (`residual_sub_potential`). -/
theorem ProblemStatement.CandidateProperties.gradient_of_localSingularity
    (hc : CandidateProperties ν u p f K) {x₀ : ℝ^3} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {q : PressureField} (hq : LocalSingularity ν u q ((1 : ℝ), x₀) r) :
    ContDiffOn ℝ ∞ (fun z ↦ p z - q z) (cylinder ((1 : ℝ), x₀) r) ∧
      ∀ w ∈ cylinder ((1 : ℝ), x₀) r, f w = potentialForce (fun z ↦ p z - q z) w := by
  have hp := hc.pressure_smooth.mono (cylinder_subset_preSingularDomain x₀ hr hr1)
  refine ⟨hp.sub hq.pressure_smooth, fun w hw ↦ ?_⟩
  have h := residual_sub_potential ν u (ψ := fun z ↦ p z - q z) (differentiableAt_slice hp hw)
    (differentiableAt_slice (hp.sub hq.pressure_smooth) hw)
  rw [show (fun z : SpaceTime ↦ p z - (p z - q z)) = q from funext fun z ↦ sub_sub_cancel _ _,
    hq.unforced w hw, hc.navier_stokes w.1 (cylinder_time_mem x₀ hr hr1 hw) w.2] at h
  exact (sub_eq_zero.1 h.symm)

/-- **Near a singular point: an unforced local singularity if and only if the force is a
gradient.** Let `(u, p, f)` have the properties of Theorem 1.1 at viscosity `ν`, and let the
speed be unbounded on every backward parabolic cylinder below `(1, x₀)` (such a point exists:
`exists_singular_point`). For `0 < r ≤ 1`, the velocity with some pressure is an unforced local
singularity on the cylinder of radius `r` below `(1, x₀)` if and only if on that cylinder the
force is the gradient of a smooth function. No instance of either side is known.

Why it matters: it says what "the force is not needed near the blowup point" means. The flow
would then be a local singularity of the unforced equations: smooth velocity and pressure on
the cylinder, bounded energy in the ball, unbounded speed.
Proof idea: the two directions are `gradient_of_localSingularity` and
`localSingularity_of_gradient`. -/
@[answers force unforced : all]
theorem ProblemStatement.CandidateProperties.localSingularity_iff
    (hc : CandidateProperties ν u p f K) {x₀ : ℝ^3} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hunb : ∀ ρ : ℝ, 0 < ρ → ∀ M : ℝ, ∃ w ∈ cylinder ((1 : ℝ), x₀) ρ, M < ‖u w‖) :
    (∃ q : PressureField, LocalSingularity ν u q ((1 : ℝ), x₀) r) ↔
      ∃ ψ : PressureField, ContDiffOn ℝ ∞ ψ (cylinder ((1 : ℝ), x₀) r) ∧
        ∀ w ∈ cylinder ((1 : ℝ), x₀) r, f w = potentialForce ψ w :=
  ⟨fun ⟨_, hq⟩ ↦ ⟨_, hc.gradient_of_localSingularity hr hr1 hq⟩,
    fun ⟨_, hψ, hgrad⟩ ↦ ⟨_, hc.localSingularity_of_gradient hr hr1 hψ hgrad hunb⟩⟩

/-- For fields with `RefinedProperties` the speed is unbounded on every backward parabolic
cylinder below the point `(1, 0)`: it is unbounded at the origin.

Why it matters: for the flows of `NavierStokesR3.breakdown_refined` a singular point of
`localSingularity_iff` is known: the point `(1, 0)`.
Proof idea: `√(1 - t) ‖u (t, 0)‖` tends to infinity as `t ↑ 1` (`RefinedProperties.typeII`), and
`√(1 - t) ≤ 1` for `0 < t < 1`. -/
theorem RefinedProperties.unbounded_cylinder (hr : RefinedProperties u p f) (ρ : ℝ)
    (hρ : 0 < ρ) (M : ℝ) : ∃ w ∈ cylinder ((1 : ℝ), (0 : ℝ^3)) ρ, M < ‖u w‖ := by
  have hlarge : ∀ᶠ t : ℝ in 𝓝[<] 1, M < Real.sqrt (1 - t) * ‖u (t, 0)‖ :=
    hr.typeII.eventually_gt_atTop M
  have hnear : ∀ᶠ t : ℝ in 𝓝[<] 1, max (1 - ρ ^ 2) 0 < t :=
    mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (max_lt (by nlinarith [sq_pos_of_pos hρ]) zero_lt_one))
  obtain ⟨t, ⟨hM, hgt⟩, ht1⟩ := ((hlarge.and hnear).and self_mem_nhdsWithin).exists
  have ht1 : t < 1 := mem_Iio.1 ht1
  have ht0 : 0 < t := (le_max_right _ _).trans_lt hgt
  have hsqrt : Real.sqrt (1 - t) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1 - t ≤ 1 by linarith)
  refine ⟨(t, 0), ⟨⟨(le_max_left _ _).trans_lt hgt, ht1⟩, ?_⟩, hM.trans_le ?_⟩
  · simpa using hρ
  · exact (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)).trans (one_mul _).le

end NavierStokesR3
