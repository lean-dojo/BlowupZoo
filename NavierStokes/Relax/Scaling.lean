/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Relax.MixedNorm
import NavierStokes.Relax.Reduction
import NavierStokes.Relax.Work
import NavierStokes.Outline
import NavierStokes.Periodic.Periodize.Parabolic
import NavierStokes.Robustness.Breakdown
import Questions.NavierStokes

/-!
# The size of the force of a forced blowup under parabolic scaling

## Motivation

Question `unforced` (from Hou's second question; thought experiments `force-size` and `relax`):
how small can the force of a forced blowup be made? Theorem 1.1 gives, for every viscosity
`ν > 0`, a smooth force of compact support and a flow from rest that is smooth for `0 ≤ t < 1`
and has unbounded speed as `t ↑ 1`. This module says how small such a force can be, as far as
the scaling symmetry of the Navier–Stokes equations decides it.

## The idea

If `(u, p)` solves the equations with force `f`, then for every `l > 0` the fields
`l u (l² t, l x)` and `l² p (l² t, l x)` solve them, at the same viscosity, with the force
`l³ f (l² t, l x)`. In the mixed Lebesgue norm of `L^p_t L^q_x` the norm of this force is
exactly `l ^ (3 - 2/p - 3/q)` times that of `f`. So a rescaled copy of one flow with blowup is
again a flow with blowup, and the sign of the exponent decides whether its force is smaller.
In Lean the two laws are `NavierStokesR3.dilate_residual` and
`NavierStokesR3.mixedNorm_dilate_force`. The number
`NavierStokesR3.scalingExponent p q = 3 - 2/p - 3/q` separates three cases, and they are
different statements.

* Supercritical exponents, `2/p + 3/q > 3`, for instance `L^1_t L^1_x`. The copies compressed by
  a large `l`, with the singular time kept at `1`, have a force that is small in these norms, a
  small kinetic energy and a small compact set `K` (the set that contains the supports of the
  velocity and of the pressure before the singular time), and the force vanishes outside the
  same small ball at all times; all at once and for finitely many exponent pairs at once
  (`NavierStokesR3.exists_small_force_supercritical`). The force is not small pointwise: the
  supremum of the compressed force is `l³` times that of the force (the law at `(∞, ∞)`, whose
  exponent is `3`), so it tends to infinity while the supercritical norms tend to zero.
* Critical exponents, `2/p + 3/q = 3`, for instance `L^1_t L^3_x` and `L^2_t L^{3/2}_x`. The
  compression does not change these norms, over all times and over the time interval `(0, 1)`:
  they are finite, positive already over `(0, 1)` when both exponents are nonzero, and the same
  for all the compressed copies, while the supercritical norms, the energy and the compact set
  of the same copies shrink (`NavierStokesR3.exists_force_critical`).
* Subcritical exponents, `2/p + 3/q < 3`, for instance `L^∞_t L^∞_x`, which is the supremum norm
  for continuous fields (`Continuous.mixedNorm_top_top`). The copies dilated with a small `l`
  have a force that is small in these norms and small with its derivatives up to a given order. No
  smallness of these flows is proved: the singular time is `1 / l²`, and the bounds for the
  kinetic energy and for the radius of a ball that contains the compact set and outside which
  the force vanishes are `E / l` and `R / l`, which grow as `l` decreases
  (`NavierStokesR3.exists_small_force_subcritical`).

The time integral of these norms is over all of `ℝ`: they include the force after the singular
time and are at least the norms over the time interval `(0, 1)` (Mathlib's
`MeasureTheory.eLpNorm_mono_measure`). So the smallness is stated for the larger norm. The
positivity and the equality of the critical norms are stated over `(0, 1)` as well, where the
law of the compression is the same, because its clock fixes the time `1`
(`NavierStokesR3.ParabolicScaling.mixedNorm_force_restrict_Iio`). The statements locate the
force in space at all times, also after the singular time: the force of the compressed copies
vanishes outside the closed ball of radius `ε` around the origin, that of the dilated copies
outside the ball of radius `R / l` (`NavierStokesR3.smul_comp_eq_zero_of_lt_norm`). They do not
say when the force acts, beyond the clause of the class that its support is a compact subset of
space-time in positive time.

A flow that blows up at a time `T` other than `1` is described by
`NavierStokesR3.BlowupAt ν T u p f K`, which has the clauses of
`NavierStokesR3.ProblemStatement.CandidateProperties` with `1` replaced by `T`; the structure of
Theorem 1.1 is the case `T = 1` (`NavierStokesR3.blowupAt_one_iff`). For `ν > 0` every `T > 0`
occurs (`NavierStokesR3.exists_blowupAt`), and every such flow has no global smooth solution of
bounded energy for its force (`NavierStokesR3.BlowupAt.no_global_solution`). The dilation
`NavierStokesR3.dilate` is centred at time `0`, so it needs no interval of rest and moves the
singular time to `T / l²`. The compression of Corollary 10.6 of the paper of Theorem 1.1 is
centred at time `1`, needs `l > 1` and a flow whose velocity and pressure vanish for
`|t| ≤ 3/8`, and keeps the singular time; it is used for the supercritical and the critical
case.

## Main results

The mixed norm `MeasureTheory.mixedNorm p q f` of a field `f` on space-time is the `L^p` norm in
time of the `L^q` norm in space of the slice `x ↦ f (t, x)`, both Mathlib's `eLpNorm` for the
Lebesgue measures. It is defined in `NavierStokes.Relax.MixedNorm`, which proves its law under
affine changes of variables for all exponents `p`, `q` in `[0, ∞]` and every function, without a
measurability hypothesis. For exponents in `(0, 1)` it is only a quasinorm (not proved here). At
exponent `0`, `eLpNorm` of an almost everywhere strongly measurable function is `0`. So the
cases `p = 0` and `q = 0` of the statements of this file carry no information; they are not
excluded because the laws hold there as well. The statements on positivity assume nonzero
exponents.

The definitions:

* **definition** `NavierStokesR3.scalingExponent p q`: the real number `3 - 2 / p - 3 / q`,
  where the term of an exponent `∞` or `0` is absent.
* **definition** `NavierStokesR3.SpeedUnboundedAt T u`, `NavierStokesR3.BlowupAt ν T u p f K`:
  unbounded speed as `t ↑ T`, and the properties of Theorem 1.1 with singular time `T`.
* **definition** `NavierStokesR3.dilate a l g`: the field `a • g (l² t, l x)`.
* **definition** `NavierStokesR3.dilateSolution s hl`: the dilation of a global solution of
  bounded energy.

The scaling laws, for every field, in the namespace `NavierStokesR3`:

* **general lemma** `dilate_residual`: the residual of `(l u (l² t, l x), l² p (l² t, l x))` at
  `(t, x)` is `l³` times the residual of `(u, p)` at `(l² t, l x)`, at the same viscosity; a case of
  `Reduction.residual_affine`.
* **general lemma** `mixedNorm_parabolic`: for every field `g` and `l > 0`,
  `‖(t, x) ↦ a • g (l² t + d, l x)‖_{L^p_t L^q_x} = |a| l ^ (-2/p - 3/q) ‖g‖_{L^p_t L^q_x}`.
  `mixedNorm_parabolic_restrict`: the same law for the norms over the times `t` with
  `l² t + d ∈ s` and over the times in `s`, for every measurable set `s` of times.
* **general lemma** `ParabolicScaling.mixedNorm_force`, `mixedNorm_dilate_force`: the compressed and
  the dilated force have mixed norm `l ^ scalingExponent p q` times that of the force.
  `ParabolicScaling.mixedNorm_force_restrict_Iio`, `mixedNorm_dilate_force_restrict_Iio`: the
  same for the norms before the singular time, over `t < 1` for the compressed force, and over
  `t < T / l²` for the dilated force against `t < T` for the force.
* **general lemma** `ParabolicScaling.kineticEnergy_velocity`, `kineticEnergy_dilate`: the kinetic
  energy of the compressed and of the dilated velocity at time `t` is `1 / l` times that of the
  velocity at the rescaled time (for the compression: of its zero extension before time `0`).
* **general lemma** `norm_iteratedFDeriv_dilate_le`: for `0 ≤ l ≤ 1` the `j`-th derivative of a
  dilated field is bounded by `|a| l ^ j` times the bound for that of the field.
* **general lemma** `smul_comp_eq_zero_of_lt_norm`: if `g` vanishes at the points `(t, x)` with
  `‖x‖ > R`, then for `l > 0` the field `(t, x) ↦ a • g (τ t, l x)` vanishes at the points with
  `‖x‖ > R / l`.

Every flow of the class, in the namespace `NavierStokesR3`:

* **all** `blowupAt_dilate`: for every flow with `BlowupAt ν T` and every `l > 0`, the dilated
  fields have `BlowupAt ν (T / l²)`, with the compact set `l⁻¹ K`.
* **all** `nonempty_globalSolution_dilate_iff`: the dilated force has a global smooth solution
  of bounded energy exactly when the force has one.
* **all** `BlowupAt.no_global_solution`: for `ν > 0`, the force of every flow with
  `BlowupAt ν T` has no global smooth solution of bounded energy from rest.
* **all** `mixedNorm_Ioo_pos`: for every flow with `BlowupAt ν T` at a viscosity `ν ≥ 0` (for
  `T = 1`: every flow of Theorem 1.1), the mixed norms of the force over the time interval
  `(0, T)` are positive for nonzero exponents.
* **family** `compressed_family`: at a viscosity `ν > 0`, for every flow of Theorem 1.1 whose
  velocity and pressure vanish for `|t| ≤ 3/8` and every `l > 1`: the compressed copy is a flow
  of Theorem 1.1 without a global solution, with the mixed norms of its force for all
  exponents, over all times and over the time interval `(0, 1)`, with bounds `E / l`, `R / l`
  for its energy and its compact set, and with a force that vanishes outside the ball of radius
  `R / l` at all times.
* **all** `dilated_family`: the same at a viscosity `ν > 0` for every flow with `BlowupAt ν T`
  and every `l > 0`: the dilated copy has `BlowupAt ν (T / l²)`, and the norms before the
  singular time are over `(0, T / l²)` for the copy and over `(0, T)` for the flow.

The copies of a flow of Theorem 1.1, at every viscosity `ν > 0`, in the namespace
`NavierStokesR3`. These are existence statements. Their witnesses are rescaled copies of the
flow of `NavierStokesR3.breakdown_with_initial_rest`; they are not statements about every
flow of Theorem 1.1.

* **construction** `NavierStokesR3.exists_small_force_supercritical`: for every finite set of
  exponent pairs with `scalingExponent p q < 0` (`2/p + 3/q > 3` for nonzero exponents) and
  every `ε > 0` there is a flow with the properties of Theorem 1.1, with singular time `1` and
  without a global solution, whose force is below `ε` in these norms, whose kinetic energy is
  below `ε` before the singular time, and whose compact set and force lie in the ball of
  radius `ε` in space.
* **construction** `NavierStokesR3.exists_force_critical`: the same flows, and for every pair
  with `scalingExponent p q = 0` (`2/p + 3/q = 3` for nonzero exponents) the mixed norm of
  their force equals that of one fixed force `F`, over all times and over `(0, 1)`. The norms
  of `F` are finite, and positive over `(0, 1)` for nonzero exponents. No threshold is proved.
* **construction** `NavierStokesR3.exists_small_force_subcritical`: for every finite set of
  exponent pairs with `scalingExponent p q > 0` (`2/p + 3/q < 3` for nonzero exponents), every
  order `k` and every `ε > 0` there are `0 < l < ε` and a flow with `BlowupAt ν (1 / l²)`,
  without a global solution, whose force is below `ε` in these norms and has its derivatives
  up to the order `k` below `ε` at every point. The singular time `1 / l²` is larger than
  `1 / ε²`.
* **construction** `NavierStokesR3.exists_blowupAt`: a flow with blowup at any prescribed time
  `T > 0`.

## Relations

* Used here: `NavierStokesR3.Reduction.residual_affine` (the law of the residual);
  `MeasureTheory.mixedNorm_restrict_smul_comp_smul_add` of `NavierStokes.Relax.MixedNorm` (the
  law of the mixed norms under affine changes of variables), with `Continuous.mixedNorm_lt_top`
  and `Continuous.mixedNorm_restrict_eq_zero_iff` of that module for the finiteness and the
  positivity of the norms of the force;
  `NavierStokesR3.ParabolicScaling.compressedCandidate` of
  `NavierStokes.Periodic.Periodize.Parabolic` (the compressed fields of Corollary 10.6 have the
  properties of Theorem 1.1); `NavierStokesR3.breakdown_with_initial_rest` of
  `NavierStokes.Outline` (for every `ν > 0` a flow of Theorem 1.1 at rest for `|t| ≤ 3/8`);
  `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution` of
  `NavierStokes.Robustness.Breakdown`; and
  `NavierStokesR3.ProblemStatement.CandidateProperties.exists_inner_pos` of
  `NavierStokes.Relax.Work` (a point at which the force does positive work).
* Inside the module: `exists_small_force_supercritical` is `exists_force_critical` without the
  critical norms, and `exists_force_critical` applies `compressed_family` to the flow of
  `breakdown_with_initial_rest`. `exists_small_force_subcritical` applies `dilated_family`
  and `norm_iteratedFDeriv_dilate_le` to it. `exists_blowupAt` is `blowupAt_dilate` for
  `l = T ^ (-1/2)`. `BlowupAt.no_global_solution` and `mixedNorm_Ioo_pos` are proved at the
  singular time one and moved to every singular time by `blowupAt_dilate` with
  `l = T ^ (1/2)`. `mixedNorm_parabolic` is `mixedNorm_parabolic_restrict` for the set of all
  times, and the laws for the compressed and the dilated force are its cases.
* The statements of the three cases hold for every viscosity `ν > 0` and every exponent pair,
  and the two laws behind them, `compressed_family` and `dilated_family`, hold for every flow of
  the class (for the compression: with velocity and pressure zero for `|t| ≤ 3/8`), not only
  for the constructed one. They are consequences of the scaling symmetry of the equations:
  elementary, and trivial once the definitions are right.
* The law is known. For the copies `ε⁻³ F ((x - x₀)/ε, (t - t_ε)/ε²)` placed in the torus,
  Proposition 3.3 of Cao, Chi and Nie states
  `‖F_ε‖_{L^q_t L^p_x} = ε ^ (-3 + 3/p + 2/q) ‖F‖_{L^q_t L^p_x}` for `1 ≤ p, q ≤ ∞` (norms over
  `(0, ∞)`; `ε = 1 / l`; their `p` is the space exponent) and the factor `ε^{1/2}` for the
  `L^∞_t L^2_x` norm of the velocity, and their Section 4.2 notes the same identities on `ℝ³`.
  Their Corollary 3.10 obtains, with their gluing construction, that on the torus the smooth
  forces with breakdown by a prescribed time are dense among the smooth forces in the
  `L^q_t L^p_x` topology when `3/p + 2/q > 3`. This file formalizes the law, for all exponents
  in `[0, ∞]` and arbitrary fields, and states the three cases; it does not formalize density.
  Their Theorems 3.1 and 4.1 say that for the zero initial velocity these forces are dense in
  the relative `L^1_t H^s_x` topology if `s < 1/2`, by rescaled copies, and not dense if
  `s ≥ 1/2`, by a regularity estimate for small forces in a critical space and not by scaling;
  `1/2` is the zero of the exponent `3 + s - 2 - 3/2` of the homogeneous seminorm.
* Used later: the class `BlowupAt` in `NavierStokes.Relax.Gap` (where
  `NavierStokesR3.exists_smoothBlowup` uses `exists_blowupAt`), `NavierStokes.Experiments.Shift`,
  `NavierStokes.Experiments.Dependence`, `NavierStokes.Experiments.ViscosityLaw`,
  `NavierStokes.Regularity.Lifetime`, `NavierStokes.Precision.Depth` and
  `NavierStokes.AnalyticForce.Companion`; `blowupAt_dilate` in `NavierStokes.Regularity.Lifetime`
  and `NavierStokes.Experiments.ViscosityLaw`; `exists_small_force_supercritical` in
  `NavierStokes.Experiments.Superposition.exists_small_force_at` and
  `NavierStokes.Experiments.ViscosityLaw.threshold_supercritical`; `scalingExponent`,
  `mixedNorm_Ioo_pos` and `mixedNorm_parabolic_restrict` in
  `NavierStokes.Experiments.ViscosityLaw`.

## What stays open

Only mixed Lebesgue norms and supremum norms of derivatives are treated. Nothing is proved about
Sobolev or Besov norms, so the threshold `s = 1/2` of Cao, Chi and Nie is not derived here.
Density of the forces with blowup in a space of forces is not formalized:
`NavierStokesR3.exists_small_force_supercritical` only gives forces with blowup arbitrarily
close to the zero force.

For a critical norm of a force with blowup only positivity is proved here (over the time
interval `(0, 1)`, from the energy balance), and no quantitative lower bound. One example of
such a bound, with its status: for every flow with `BlowupAt ν 1` at
a viscosity `ν > 0` the force satisfies `‖f‖_{L^2(0, 1; L^{3/2})} ≥ c ν^{3/2}` with an absolute
constant `c > 0`. This follows from the estimate of the `Ḣ^{1/2}` norm in the small data theory
that goes back to Fujita and Kato, the embedding `L^{3/2} ⊂ Ḣ^{-1/2}` and a continuation
criterion. It is known mathematics, a consequence of that framework and not a statement of their
paper, and it is not formalized. The nearest written statement that we found is Proposition 4.4
of Cao, Chi and Nie: from rest, `‖f‖_{L^2(0, ∞; H^{-1/2})} < c ν^{3/2} e^{-C ν S}` implies that
the solution is regular beyond the time `S`; with `‖f‖_{H^{-1/2}} ≤ C ‖f‖_{L^{3/2}}` this gives
the bound above with `c ν^{3/2} e^{-C ν}` and the norm over `(0, ∞)`. So, on paper, the force of
no flow of this class is small in the norm `mixedNorm 2 (3/2)`, which is taken over all times
and is at least the norm over `(0, 1)`, while `NavierStokesR3.exists_force_critical` shows only
that the compression does not change it. The bound is for forces that are smooth through the
singular time, as in the class of Theorem 1.1. For forces that are smooth only before the
singular time no lower bound holds on the critical pair `(∞, 1)`: for a smooth divergence-free
profile `U` of compact support, the self-similar field `(1 - t)^{-1/2} U (x / (1 - t)^{1/2})`,
switched on smoothly near `t = 0`, has bounded energy and unbounded speed as `t ↑ 1`, and the
`L^1_x` norm of its residual is bounded for `t < 1` by a constant that tends to zero with the
amplitude of `U`. This remark is not formalized either.

A lower bound for the force in terms of the flow is proved elsewhere in this folder and is
not restated here. For the supercritical pair `(1, 2)` and a viscosity `ν > 0`,
`‖u(T)‖_{L^2} ≤ ∫₀ᵀ ‖f(t)‖_{L^2} dt` for `0 ≤ T < 1`
(`NavierStokesR3.ProblemStatement.CandidateProperties.sqrt_energy_le_cumulativeForceNorm` in
`NavierStokes.Relax.Work`); the right side is an interval integral and is not connected with
`mixedNorm 1 2` here.

Nothing here says that the force could be removed. As `l → ∞` the compressed forces tend to zero
in the supercritical norms; the zero force has the fluid at rest as its solution, so the
smallness does not pass to a limit. In the subcritical case the singular time tends to infinity.
It is not proved here that a small subcritical norm forces a late singular time (for the pair
`(2, 2)` it is `NavierStokes.Experiments.InfimumBound.lt_mixedNorm`), no norm of the force
of Theorem 1.1 is computed, and the exact law for the derivatives of the dilated force (the
factor `l ^ (3 + 2 m + n)` for `m` time derivatives and `n` space derivatives) is not proved.

## Implementation notes

`NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution` is taken from
`NavierStokes.Robustness.Breakdown`, and the point `(t, x)` with `0 < t < 1` at which the force
does positive work from `NavierStokes.Relax.Work`.

The law of the residual is proved once, in `NavierStokesR3.Reduction.residual_affine`, for the
pair `(a u (a b t + d, b x), a² p (a b t + d, b x))` and the viscosities `ν'`, `ν` with
`ν' b = a ν`; `NavierStokesR3.dilate_residual` is the case `a = b = l`, `d = 0`. Two lemmas of
the default library are cases of the same law and are not changed here: `pull_residual` of
`NavierStokes.Periodic.Periodize.Parabolic` (`a = b = l`, `d = 1 - l²`) and
`NavierStokesR3.ViscosityScaling.rescale_residual` (`b = a⁻¹`, `d = 0`); two `example`s at the end
of this file derive their statements from the law. The other lemmas on the dilation
(divergence, smoothness, energy, speed) repeat, for the centre `0` and every `l > 0`, what
`NavierStokes.Periodic.Periodize.Parabolic` proves in private lemmas for the compression centred
at time `1`; both use the lemmas on the spatial rescaling of `NavierStokes.R3.Scaling.Viscosity`.
The clause on the support of the compressed force is the private `compressed_force_supported` of
`NavierStokes.Periodic.Paper.ScalingSupport`, here for a ball in place of a cube.
`NavierStokesR3.kineticEnergy_smul_comp` is, for `τ = id`, an identity inside the proof of
`NavierStokesR3.ProblemStatement.UniformFiniteEnergy.spatial_smul`, which is not a declaration
there.

`NavierStokesR3.ProblemStatement.kineticEnergy` is a Bochner integral and is zero for a velocity
that is not square integrable at the given time. For the flows of the existence theorems square
integrability at each time before the singular time is a clause of `CandidateProperties` and of
`BlowupAt` (`energy_bounded`), so their energy bounds are bounds for integrals of integrable
functions.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; the proof of Corollary 10.6, first paragraph: the compressed fields; Section 10.4:
  the rescaling (10.22).
* S. Cao, Z. Chi and P. Nie, *Density of forces producing Navier–Stokes blowup*,
  [arXiv:2609.10262v4](https://arxiv.org/abs/2609.10262v4). Proposition 3.3 with (20), (21),
  (22): the rescaled copies in the torus and their norms; Section 4.2: the same on `ℝ³`;
  Corollary 3.10: density in supercritical `L^q_t L^p_x` on the torus; Theorems 3.1 and 4.1: the
  density thresholds; Proposition 4.4: a lifespan beyond a given time for a force that is small
  in `L^2_t H^{-1/2}_x`.
* H. Fujita and T. Kato, *On the Navier–Stokes initial value problem. I*, Arch. Rational Mech.
  Anal. 16 (1964), 269–315, [doi:10.1007/BF00276188](https://doi.org/10.1007/BF00276188).
  Global solutions for small data in a critical space.
-/

noncomputable section

namespace NavierStokesR3

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff

open ProblemStatement
open NavierStokes.ProblemStatement (temporalDerivative spatialDerivative advection
  spatialDivergence spatialLaplacian pressureGradient)

/-! ## The scaling exponent -/

/-- The scaling exponent of the force in `L^p_t L^q_x`: the real number
`3 - 2 / p.toReal - 3 / q.toReal`. Here `p.toReal = 0` for `p = ∞` and for `p = 0`, and
`x / 0 = 0` in `ℝ`, so the term of an exponent `∞` or `0` is absent; for exponents in `(0, ∞)`
this is `3 - 2 / p - 3 / q`. The force `l³ f (l² t, l x)` has mixed norm
`l ^ scalingExponent p q` times that of `f` (`mixedNorm_dilate_force`). -/
def scalingExponent (p q : ℝ≥0∞) : ℝ :=
  3 - 2 / p.toReal - 3 / q.toReal

/-- `L^1_t L^1_x` is supercritical: its scaling exponent is `-2`. -/
theorem scalingExponent_one_one : scalingExponent 1 1 = -2 := by
  norm_num [scalingExponent]

/-- `L^1_t L^3_x` is critical: its scaling exponent is `0`. -/
theorem scalingExponent_one_three : scalingExponent 1 3 = 0 := by
  norm_num [scalingExponent]

/-- `L^2_t L^{3/2}_x` is critical: its scaling exponent is `0`. -/
theorem scalingExponent_two_three_halves : scalingExponent 2 (3 / 2) = 0 := by
  norm_num [scalingExponent]

/-- `L^∞_t L^∞_x`, the supremum norm for continuous fields (`Continuous.mixedNorm_top_top`), is
subcritical: its scaling exponent is `3`. -/
theorem scalingExponent_top_top : scalingExponent ∞ ∞ = 3 := by
  norm_num [scalingExponent]

/-! ## Mixed norms under parabolic changes of variables -/

section Norms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The mixed norm under a parabolic change of variables, over a set of times.** For every
field `g` on space-time with values in a real normed space, all reals `a`, `d`, every `l > 0`,
all exponents `p`, `q` in `[0, ∞]` and every measurable set `s` of times, the mixed norm of
`(t, x) ↦ a • g (l² t + d, l x)` over the times `t` with `l² t + d ∈ s` is
`|a| l ^ (-2 / p - 3 / q)` times the mixed norm of `g` over the times in `s`. No measurability
of `g` is assumed.

Why it matters: it is the law of all mixed norms of this file, over all times and over the
times before the singular time.
Proof idea: `MeasureTheory.mixedNorm_restrict_smul_comp_smul_add` for the factor `l²` in time
and the factor `l` in the space `ℝ³`, which give `l ^ (-2 / p)` and `l ^ (-3 / q)`. -/
theorem mixedNorm_parabolic_restrict (a : ℝ) {l : ℝ} (hl : 0 < l) (d : ℝ) (g : SpaceTime → F)
    (p q : ℝ≥0∞) {s : Set ℝ} (hs : MeasurableSet s) :
    mixedNorm p q (fun z : SpaceTime ↦ a • g (l ^ 2 * z.1 + d, l • z.2))
        (volume.restrict ((fun t ↦ l ^ 2 * t + d) ⁻¹' s)) volume =
      ENNReal.ofReal (|a| * l ^ (-2 / p.toReal - 3 / q.toReal)) *
        mixedNorm p q g (volume.restrict s) volume := by
  have hfin : Module.finrank ℝ Space = 3 := by simp
  have hc : |l ^ 2| ^ (-1 / p.toReal) * |l| ^ (-(3 : ℝ) / q.toReal) =
      l ^ (-2 / p.toReal - 3 / q.toReal) := by
    rw [abs_of_pos (pow_pos hl 2), abs_of_pos hl, ← Real.rpow_natCast l 2,
      ← Real.rpow_mul hl.le, ← Real.rpow_add hl]
    congr 1
    push_cast
    ring
  have h := mixedNorm_restrict_smul_comp_smul_add (volume : Measure ℝ) (volume : Measure Space)
    a (pow_ne_zero 2 hl.ne') hl.ne' d 0 g p q hs
  simp only [add_zero, smul_eq_mul, Module.finrank_self, Nat.cast_one] at h
  refine h.trans ?_
  rw [hfin, Nat.cast_ofNat, mul_assoc, hc]

/-- **The mixed norm under a parabolic change of variables.** For every field `g` on space-time
with values in a real normed space, all reals `a`, `d`, every `l > 0` and all exponents `p`, `q`
in `[0, ∞]`,
`‖(t, x) ↦ a • g (l² t + d, l x)‖_{L^p_t L^q_x} = |a| l ^ (-2 / p - 3 / q) ‖g‖_{L^p_t L^q_x}`.
No measurability of `g` is assumed.

Why it matters: with the amplitude `a = l³` of the force it gives the factor
`l ^ scalingExponent p q`.
Proof idea: this is `mixedNorm_parabolic_restrict` for the set of all times. -/
theorem mixedNorm_parabolic (a : ℝ) {l : ℝ} (hl : 0 < l) (d : ℝ) (g : SpaceTime → F)
    (p q : ℝ≥0∞) :
    mixedNorm p q (fun z : SpaceTime ↦ a • g (l ^ 2 * z.1 + d, l • z.2)) =
      ENNReal.ofReal (|a| * l ^ (-2 / p.toReal - 3 / q.toReal)) * mixedNorm p q g := by
  have h := mixedNorm_parabolic_restrict a hl d g p q MeasurableSet.univ
  rw [preimage_univ, Measure.restrict_univ] at h
  exact h

/-- For `l > 0`, the amplitude `l³` of the force and the factor of the change of variables
combine to `l ^ scalingExponent p q`. -/
theorem abs_cube_mul_rpow {l : ℝ} (hl : 0 < l) (p q : ℝ≥0∞) :
    |l ^ 3| * l ^ (-2 / p.toReal - 3 / q.toReal) = l ^ scalingExponent p q := by
  rw [abs_of_pos (pow_pos hl 3), ← Real.rpow_natCast l 3, ← Real.rpow_add hl, scalingExponent]
  congr 1
  push_cast
  ring

namespace ParabolicScaling

/-- The compression of Corollary 10.6 in the form `(t, x) ↦ a • g (l² t + (1 - l²), l x)`. -/
private theorem pull_eq (a l : ℝ) (g : SpaceTime → F) :
    pull a l g = fun z : SpaceTime ↦ a • g (l ^ 2 * z.1 + (1 - l ^ 2), l • z.2) := by
  funext z
  simp only [pull, clock]
  ring_nf

/-- The mixed norm of a field compressed with the clock of Corollary 10.6: for every field `g`,
every real `a`, every `l > 0` and all exponents `p`, `q` in `[0, ∞]`,
`‖pull a l g‖_{L^p_t L^q_x} = |a| l ^ (-2 / p - 3 / q) ‖g‖_{L^p_t L^q_x}`. -/
theorem mixedNorm_pull (a : ℝ) {l : ℝ} (hl : 0 < l) (g : SpaceTime → F) (p q : ℝ≥0∞) :
    mixedNorm p q (pull a l g) =
      ENNReal.ofReal (|a| * l ^ (-2 / p.toReal - 3 / q.toReal)) * mixedNorm p q g := by
  rw [pull_eq]
  exact mixedNorm_parabolic a hl _ g p q

/-- **The mixed norms of the compressed force.** For every force `f`, every `l > 0` and all
exponents `p`, `q` in `[0, ∞]`, the compressed force `l³ f (l² (t - 1) + 1, l x)` satisfies
`‖force l f‖_{L^p_t L^q_x} = l ^ scalingExponent p q * ‖f‖_{L^p_t L^q_x}`.

Why it matters: the compression keeps the singular time. So this law compares forces of flows
of Theorem 1.1 itself: for `l > 1` the compressed force is smaller in the norms with
`scalingExponent p q < 0`.
Proof idea: `mixedNorm_pull` with the amplitude `l³`, and `l³ l ^ (-2 / p - 3 / q)` is
`l ^ scalingExponent p q`. -/
theorem mixedNorm_force {l : ℝ} (hl : 0 < l) (f : VelocityField) (p q : ℝ≥0∞) :
    mixedNorm p q (force l f) = ENNReal.ofReal (l ^ scalingExponent p q) * mixedNorm p q f := by
  rw [force, mixedNorm_pull _ hl, abs_cube_mul_rpow hl]

/-- **The mixed norms of the compressed force before the singular time.** For every force `f`,
every `l > 0` and all exponents `p`, `q` in `[0, ∞]`, the mixed norm of the compressed force
`force l f` over the times `t < 1` is `l ^ scalingExponent p q` times the mixed norm of `f` over
the times `t < 1`: the clock of Corollary 10.6 fixes the time `1`, so the law is the same as
over all times.

Why it matters: the norm over `t < 1` is the norm of the part of the force that acts before the
singular time. The positivity and the equality of the critical norms are stated for it.
Proof idea: `mixedNorm_parabolic_restrict` for the set of times `t < 1`, which is its own
preimage under the clock. -/
theorem mixedNorm_force_restrict_Iio {l : ℝ} (hl : 0 < l) (f : VelocityField) (p q : ℝ≥0∞) :
    mixedNorm p q (force l f) (volume.restrict (Iio 1)) volume =
      ENNReal.ofReal (l ^ scalingExponent p q) *
        mixedNorm p q f (volume.restrict (Iio 1)) volume := by
  have hq : 0 < l ^ 2 := pow_pos hl 2
  have hpre : (fun t : ℝ ↦ l ^ 2 * t + (1 - l ^ 2)) ⁻¹' Iio 1 = Iio 1 := by
    ext t
    simp only [mem_preimage, mem_Iio]
    constructor
    · intro h
      by_contra hc
      have h1 : 0 ≤ l ^ 2 * (t - 1) := mul_nonneg hq.le (by linarith)
      linarith
    · intro h
      have h1 : l ^ 2 * (t - 1) < 0 := mul_neg_of_pos_of_neg hq (by linarith)
      linarith
  have h := mixedNorm_parabolic_restrict (l ^ 3) hl (1 - l ^ 2) f p q (s := Iio 1)
    measurableSet_Iio
  rw [hpre, abs_cube_mul_rpow hl] at h
  rw [force, pull_eq]
  exact h

/-- **The critical line.** If `scalingExponent p q = 0`, the compressed force has the mixed norm
of the force, for every force `f` and every `l > 0`. -/
theorem mixedNorm_force_of_scalingExponent_eq_zero {p q : ℝ≥0∞} (h : scalingExponent p q = 0)
    {l : ℝ} (hl : 0 < l) (f : VelocityField) :
    mixedNorm p q (force l f) = mixedNorm p q f := by
  rw [mixedNorm_force hl, h, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

end ParabolicScaling

end Norms

/-! ## The kinetic energy under changes of variables -/

/-- **The kinetic energy under a spatial dilation.** For every velocity `u`, all reals `a`, `b`
and every function `τ` of time, the kinetic energy of `a u (τ t, b x)` at time `t` is `a² / |b|³`
times the kinetic energy of `u` at time `τ t`. No integrability is assumed: `kineticEnergy` is a
Bochner integral, which is zero for a function that is not integrable, and then both sides are
zero; for `b = 0` both sides are zero as well. -/
theorem kineticEnergy_smul_comp (a b : ℝ) (τ : ℝ → ℝ) (u : VelocityField) (t : ℝ) :
    kineticEnergy (fun z ↦ a • u (τ z.1, b • z.2)) t =
      a ^ 2 / |b| ^ 3 * kineticEnergy u (τ t) := by
  simp only [kineticEnergy, norm_smul, mul_pow]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun x : Space ↦ ‖u (τ t, x)‖ ^ 2) b]
  have hd : Module.finrank ℝ Space = 3 := by simp
  rw [hd]
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, abs_inv, abs_pow]
  ring

/-- For `l > 0`, the factor `l² / |l|³` of the kinetic energy is `1 / l`. -/
private theorem sq_div_abs_cube {l : ℝ} (hl : 0 < l) : l ^ 2 / |l| ^ 3 = l⁻¹ := by
  rw [abs_of_pos hl, show l ^ 3 = l ^ 2 * l by ring, div_mul_eq_div_div,
    div_self (pow_ne_zero 2 hl.ne'), one_div]

namespace ParabolicScaling

/-- The kinetic energy of a velocity extended by zero before time zero is that of the velocity at
times `s ≥ 0` and zero at times `s < 0`. -/
theorem kineticEnergy_zeroBefore (u : VelocityField) (s : ℝ) :
    kineticEnergy (zeroBefore u) s = if 0 ≤ s then kineticEnergy u s else 0 := by
  split_ifs with hs
  · have h (x : Space) : zeroBefore u (s, x) = u (s, x) :=
      zeroBefore_eq_of_nonneg u (z := (s, x)) hs
    simp only [kineticEnergy, h]
  · have h (x : Space) : zeroBefore u (s, x) = 0 :=
      zeroBefore_eq_zero_of_neg u (z := (s, x)) (not_le.1 hs)
    simp [kineticEnergy, h]

/-- **The kinetic energy of the compressed velocity.** For every velocity `u`, every `l > 0` and
every time `t`, the kinetic energy of the compressed velocity `velocity l u` at time `t` is `1 / l`
times the kinetic energy at the clock time `l² (t - 1) + 1` of `u` extended by zero before time
zero.

Why it matters: the compressed copies of a flow have small energy: the bound `E / l` of
`compressed_family`.
Proof idea: `kineticEnergy_smul_comp` with the amplitude `l` and the factor `l` in space, which
give `l² / l³`. -/
theorem kineticEnergy_velocity {l : ℝ} (hl : 0 < l) (u : VelocityField) (t : ℝ) :
    kineticEnergy (velocity l u) t = l⁻¹ * kineticEnergy (zeroBefore u) (clock l t) := by
  rw [← sq_div_abs_cube hl]
  exact kineticEnergy_smul_comp l l (clock l) (zeroBefore u) t

end ParabolicScaling

/-- A bound for the kinetic energy on `[0, 1)` holds for the zero extension at all times before
one. -/
private theorem kineticEnergy_zeroBefore_le {u : VelocityField} {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∀ t ∈ Ico (0 : ℝ) 1, kineticEnergy u t ≤ E) {s : ℝ} (hs : s < 1) :
    kineticEnergy (ParabolicScaling.zeroBefore u) s ≤ E := by
  rw [ParabolicScaling.kineticEnergy_zeroBefore]
  split_ifs with h0
  · exact hE s ⟨h0, hs⟩
  · exact hE0

/-! ## Blowup at a time `T` -/

/-- Unbounded speed in every left neighbourhood of the time `T`: for every `M > 0` and `δ > 0`
there are a time `t` in `(0, T)` with `T - δ < t` and a point `x` with `M < ‖u (t, x)‖`. For
`T = 1` this is `ProblemStatement.SpeedUnboundedAtOne`. -/
def SpeedUnboundedAt (T : ℝ) (u : VelocityField) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ δ : ℝ, 0 < δ →
    ∃ t : ℝ, ∃ x : Space, t ∈ Ioo 0 T ∧ T - δ < t ∧ M < ‖u (t, x)‖

/-- The properties of the flow of Theorem 1.1 with the singular time `T` in place of `1`: the
clauses of `ProblemStatement.CandidateProperties` with the time intervals `[0, 1)` and `(0, 1)`
replaced by `[0, T)` and `(0, T)`, and unbounded speed as `t ↑ T`. The structure of Theorem 1.1
is the case `T = 1` (`blowupAt_one_iff`). -/
structure BlowupAt (ν T : ℝ) (u : VelocityField) (p : PressureField) (f : VelocityField)
    (K : Set Space) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ u (Ico (0 : ℝ) T ×ˢ (univ : Set Space))
  pressure_smooth : ContDiffOn ℝ ∞ p (Ico (0 : ℝ) T ×ˢ (univ : Set Space))
  support_compact : IsCompact K
  velocity_support : ∀ t ∈ Ico (0 : ℝ) T, tsupport (fun x : Space ↦ u (t, x)) ⊆ K
  pressure_support : ∀ t ∈ Ico (0 : ℝ) T, tsupport (fun x : Space ↦ p (t, x)) ⊆ K
  force_smooth : ContDiff ℝ ∞ f
  force_support : CompactPositiveTimeSupport f
  zero_initial_velocity : ∀ x : Space, u (0, x) = 0
  divergence_free : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : Space, spatialDivergence u t x = 0
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, navierStokesResidual ν u p t x = f (t, x)
  energy_bounded : UniformFiniteEnergy (Ico 0 T) u
  speed_unbounded : SpeedUnboundedAt T u

/-- `BlowupAt` with singular time `1` is `ProblemStatement.CandidateProperties`, the structure of
Theorem 1.1. -/
theorem blowupAt_one_iff {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set Space} :
    BlowupAt ν 1 u p f K ↔ CandidateProperties ν u p f K :=
  ⟨fun h ↦ ⟨h.velocity_smooth, h.pressure_smooth, h.support_compact, h.velocity_support,
      h.pressure_support, h.force_smooth, h.force_support, h.zero_initial_velocity,
      h.divergence_free, h.navier_stokes, h.energy_bounded, h.speed_unbounded⟩,
    fun h ↦ ⟨h.velocity_smooth, h.pressure_smooth, h.support_compact, h.velocity_support,
      h.pressure_support, h.force_smooth, h.force_support, h.zero_initial_velocity,
      h.divergence_free, h.navier_stokes, h.energy_bounded, h.speed_unbounded⟩⟩

/-- The singular time of a flow with `BlowupAt` is positive. -/
theorem BlowupAt.pos {ν T : ℝ} {u f : VelocityField} {p : PressureField} {K : Set Space}
    (h : BlowupAt ν T u p f K) : 0 < T := by
  obtain ⟨t, _, ht, _, _⟩ := h.speed_unbounded 1 one_pos 1 one_pos
  exact ht.1.trans ht.2

/-! ## The dilation centred at time zero -/

/-- The parabolic dilation centred at time zero, with amplitude `a`: the field
`(t, x) ↦ a • g (l² t, l x)`. -/
def dilate {V : Type*} [SMul ℝ V] (a l : ℝ) (g : SpaceTime → V) : SpaceTime → V :=
  fun z ↦ a • g (l ^ 2 * z.1, l • z.2)

/-- The divergence of a dilated field picks up the factor `a l`. -/
private theorem dilate_divergence (a l : ℝ) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialDivergence (dilate a l u) t x = a * l * spatialDivergence u (l ^ 2 * t) (l • x) :=
  ViscosityScaling.rescale_divergence a l (fun z ↦ u (l ^ 2 * z.1, z.2)) t x

/-- **The scaling symmetry of the Navier–Stokes equations.** For every viscosity `ν`, every real
`l`, all fields `u`, `p` and every point `(t, x)`, the residual of the dilated pair
`(l u (l² t, l x), l² p (l² t, l x))` at `(t, x)` is `l³` times the residual of `(u, p)` at
`(l² t, l x)`. No differentiability is assumed.

Why it matters: the dilated copies of a flow with force `f` are flows with the force
`l³ f (l² t, l x)`, at the same viscosity. The statements of this file about dilated copies
rest on this.
Proof idea: this is the case `a = b = l`, `d = 0` of `Reduction.residual_affine`. -/
theorem dilate_residual (ν l : ℝ) (u : VelocityField) (p : PressureField) (t : ℝ) (x : Space) :
    navierStokesResidual ν (dilate l l u) (dilate (l ^ 2) l p) t x =
      l ^ 3 • navierStokesResidual ν u p (l ^ 2 * t) (l • x) := by
  have h3 : l ^ 2 * l = l ^ 3 := by ring
  have h := Reduction.residual_affine (mul_comm ν l) 0 u p t x
  simp only [← sq, add_zero, h3] at h
  exact h

/-- Dilation preserves smoothness on any set of times that `t ↦ l² t` maps into `T`. -/
private theorem dilate_contDiffOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} {S T : Set ℝ} (hg : ContDiffOn ℝ ∞ g (T ×ˢ univ)) (a l : ℝ)
    (hST : MapsTo (fun t ↦ l ^ 2 * t) S T) : ContDiffOn ℝ ∞ (dilate a l g) (S ×ˢ univ) :=
  (hg.comp ((contDiff_fst.const_smul (l ^ 2)).prodMk (contDiff_snd.const_smul l)).contDiffOn
    fun _ hz ↦ ⟨hST (And.left hz), mem_univ _⟩).const_smul a

/-- A uniform bound for the kinetic energy survives the dilation, on any set of times that
`t ↦ l² t` maps into the original one. -/
private theorem dilate_energy {times S : Set ℝ} {u : VelocityField}
    (hu : UniformFiniteEnergy times u) {l : ℝ} (hl : l ≠ 0)
    (hS : MapsTo (fun t ↦ l ^ 2 * t) S times) : UniformFiniteEnergy S (dilate l l u) := by
  have htime : UniformFiniteEnergy S (fun z ↦ u (l ^ 2 * z.1, z.2)) := by
    obtain ⟨E, hE, hu⟩ := hu
    exact ⟨E, hE, fun t ht ↦ hu (l ^ 2 * t) (hS ht)⟩
  exact htime.spatial_smul l l hl

/-- The dilation moves unbounded speed as `t ↑ T` to unbounded speed as `t ↑ T / l²`. -/
private theorem dilate_speedUnbounded {T : ℝ} {u : VelocityField} (hu : SpeedUnboundedAt T u)
    {l : ℝ} (hl : 0 < l) : SpeedUnboundedAt (T / l ^ 2) (dilate l l u) := by
  have hq : 0 < l ^ 2 := pow_pos hl 2
  intro M hM δ hδ
  obtain ⟨t, x, ht, hnear, hlarge⟩ := hu (M / l) (div_pos hM hl) (l ^ 2 * δ) (mul_pos hq hδ)
  have h1 : l ^ 2 * (t / l ^ 2) = t := mul_div_cancel₀ t hq.ne'
  refine ⟨t / l ^ 2, l⁻¹ • x,
    ⟨div_pos ht.1 hq, div_lt_div_of_pos_right ht.2 hq⟩, ?_, ?_⟩
  · have h2 : T / l ^ 2 - δ = (T - l ^ 2 * δ) / l ^ 2 := by
      rw [sub_div, mul_div_cancel_left₀ δ hq.ne']
    rw [h2]
    exact div_lt_div_of_pos_right hnear hq
  · have h3 : dilate l l u (t / l ^ 2, l⁻¹ • x) = l • u (t, x) := by
      simp only [dilate, h1, smul_inv_smul₀ hl.ne']
    rw [h3, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
    exact (div_lt_iff₀' hl).1 hlarge

/-- For `t` in `[0, T / l²)` the time `l² t` lies in `[0, T)`. -/
private theorem mul_mem_Ico {l T t : ℝ} (hl : 0 < l) (ht : t ∈ Ico 0 (T / l ^ 2)) :
    l ^ 2 * t ∈ Ico 0 T :=
  ⟨mul_nonneg (sq_nonneg l) ht.1, (lt_div_iff₀' (pow_pos hl 2)).1 ht.2⟩

/-- The map `t ↦ l² t` preserves the nonnegative times. -/
private theorem mapsTo_Ici (l : ℝ) : MapsTo (fun t ↦ l ^ 2 * t) (Ici (0 : ℝ)) (Ici 0) :=
  fun _ ht ↦ mul_nonneg (sq_nonneg l) ht

/-- **The dilated copies of a flow with blowup.** Let `(u, p)` be a flow with the properties
`BlowupAt ν T` for the force `f` and the compact set `K`. Then for every `l > 0` the dilated
fields `l u (l² t, l x)`, `l² p (l² t, l x)` and the force `l³ f (l² t, l x)` have the properties
`BlowupAt ν (T / l²)`, at the same viscosity, with the compact set `l⁻¹ K`. No interval of rest
is needed: the dilation fixes the time `0`, at which the flow is at rest (a clause of
`BlowupAt`).

Why it matters: one flow with blowup gives a flow with blowup at every time `T / l²`, at the
same viscosity, with a force of known size.
Proof idea: each clause of `BlowupAt` is carried by the change of variables, and the equation
is `dilate_residual`. -/
theorem blowupAt_dilate {ν T : ℝ} {u f : VelocityField} {p : PressureField} {K : Set Space}
    (h : BlowupAt ν T u p f K) {l : ℝ} (hl : 0 < l) :
    BlowupAt ν (T / l ^ 2) (dilate l l u) (dilate (l ^ 2) l p) (dilate (l ^ 3) l f)
      ((fun x : Space ↦ l⁻¹ • x) '' K) := by
  have hq : 0 < l ^ 2 := pow_pos hl 2
  have hIco : MapsTo (fun t ↦ l ^ 2 * t) (Ico 0 (T / l ^ 2)) (Ico 0 T) := fun _ ht ↦
    mul_mem_Ico hl ht
  exact {
    velocity_smooth := dilate_contDiffOn h.velocity_smooth l l hIco
    pressure_smooth := dilate_contDiffOn h.pressure_smooth _ l hIco
    support_compact := h.support_compact.image (continuous_id.const_smul l⁻¹)
    velocity_support := fun t ht ↦
      tsupport_spatialScale_subset (f := fun y ↦ u (l ^ 2 * t, y))
        (h.velocity_support (l ^ 2 * t) (hIco ht)) l l hl.ne'
    pressure_support := fun t ht ↦
      tsupport_spatialScale_subset (f := fun y ↦ p (l ^ 2 * t, y))
        (h.pressure_support (l ^ 2 * t) (hIco ht)) (l ^ 2) l hl.ne'
    force_smooth := (h.force_smooth.comp ((contDiff_fst.const_smul (l ^ 2)).prodMk
      (contDiff_snd.const_smul l))).const_smul _
    force_support := by
      have h0 := h.force_support.affineScale (l ^ 3) l (l ^ 2) 0 hl.ne' hq le_rfl
      simp only [add_zero] at h0
      exact h0
    zero_initial_velocity := fun x ↦ by
      simp only [dilate, mul_zero, h.zero_initial_velocity, smul_zero]
    divergence_free := fun t ht x ↦ by
      rw [dilate_divergence, h.divergence_free (l ^ 2 * t) (hIco ht), mul_zero]
    navier_stokes := fun t ht x ↦ by
      rw [dilate_residual,
        h.navier_stokes (l ^ 2 * t) ⟨mul_pos hq ht.1, (hIco ⟨ht.1.le, ht.2⟩).2⟩]
      rfl
    energy_bounded := dilate_energy h.energy_bounded hl.ne' hIco
    speed_unbounded := dilate_speedUnbounded h.speed_unbounded hl }

section DilateNorms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The mixed norm of a dilated field: for every field `g`, every real `a`, every `l > 0` and all
exponents `p`, `q` in `[0, ∞]`,
`‖dilate a l g‖_{L^p_t L^q_x} = |a| l ^ (-2 / p - 3 / q) ‖g‖_{L^p_t L^q_x}`. -/
theorem mixedNorm_dilate (a : ℝ) {l : ℝ} (hl : 0 < l) (g : SpaceTime → F) (p q : ℝ≥0∞) :
    mixedNorm p q (dilate a l g) =
      ENNReal.ofReal (|a| * l ^ (-2 / p.toReal - 3 / q.toReal)) * mixedNorm p q g := by
  have h := mixedNorm_parabolic a hl 0 g p q
  simp only [add_zero] at h
  exact h

end DilateNorms

/-- **The mixed norms of the dilated force.** For every force `f`, every `l > 0` and all
exponents `p`, `q` in `[0, ∞]`, the dilated force `l³ f (l² t, l x)` satisfies
`‖dilate (l ^ 3) l f‖_{L^p_t L^q_x} = l ^ scalingExponent p q * ‖f‖_{L^p_t L^q_x}`.

Why it matters: it is the law behind the three cases. The dilated force is smaller in the norm
for `l > 1` if `scalingExponent p q < 0`, and for `l < 1` if `scalingExponent p q > 0`.
Proof idea: `mixedNorm_dilate` with the amplitude `l³`. -/
theorem mixedNorm_dilate_force {l : ℝ} (hl : 0 < l) (f : VelocityField) (p q : ℝ≥0∞) :
    mixedNorm p q (dilate (l ^ 3) l f) =
      ENNReal.ofReal (l ^ scalingExponent p q) * mixedNorm p q f := by
  rw [mixedNorm_dilate _ hl, abs_cube_mul_rpow hl]

/-- **The mixed norms of the dilated force before the singular time.** For every force `f`, every
`l > 0`, every time `T` and all exponents `p`, `q` in `[0, ∞]`, the mixed norm of the dilated
force `l³ f (l² t, l x)` over the times `t < T / l²` is `l ^ scalingExponent p q` times the mixed
norm of `f` over the times `t < T`.

Why it matters: the dilation moves the singular time from `T` to `T / l²`, and this is the law
for the part of the force that acts before the singular time.
Proof idea: `mixedNorm_parabolic_restrict` for the set of times `t < T`, whose preimage under
`t ↦ l² t` is the set of times `t < T / l²`. -/
theorem mixedNorm_dilate_force_restrict_Iio {l : ℝ} (hl : 0 < l) (f : VelocityField) (T : ℝ)
    (p q : ℝ≥0∞) :
    mixedNorm p q (dilate (l ^ 3) l f) (volume.restrict (Iio (T / l ^ 2))) volume =
      ENNReal.ofReal (l ^ scalingExponent p q) *
        mixedNorm p q f (volume.restrict (Iio T)) volume := by
  have hpre : (fun t : ℝ ↦ l ^ 2 * t) ⁻¹' Iio T = Iio (T / l ^ 2) := by
    ext t
    exact (lt_div_iff₀' (pow_pos hl 2)).symm
  have h := mixedNorm_parabolic_restrict (l ^ 3) hl 0 f p q (s := Iio T) measurableSet_Iio
  simp only [add_zero] at h
  rw [hpre, abs_cube_mul_rpow hl] at h
  exact h

/-- **The kinetic energy of the dilated velocity.** For every velocity `u`, every `l > 0` and
every time `t`, the kinetic energy of `l u (l² t, l x)` at time `t` is `1 / l` times the kinetic
energy of `u` at time `l² t`.

Why it matters: the energy of the dilated copies is known exactly. It is small for large `l`
and large for small `l`.
Proof idea: `kineticEnergy_smul_comp` with the amplitude `l` and the factor `l` in space. -/
theorem kineticEnergy_dilate {l : ℝ} (hl : 0 < l) (u : VelocityField) (t : ℝ) :
    kineticEnergy (dilate l l u) t = l⁻¹ * kineticEnergy u (l ^ 2 * t) := by
  rw [← sq_div_abs_cube hl]
  exact kineticEnergy_smul_comp l l (fun s ↦ l ^ 2 * s) u t

/-- The dilation of a global smooth solution of bounded energy from rest: for a solution `s` with
force `f` at viscosity `ν` and `l > 0`, the fields `l u (l² t, l x)`, `l² p (l² t, l x)` are such
a solution for the force `l³ f (l² t, l x)`, at the same viscosity. -/
def dilateSolution {ν : ℝ} {f : VelocityField} (s : GlobalFiniteEnergySolution ν f) {l : ℝ}
    (hl : 0 < l) : GlobalFiniteEnergySolution ν (dilate (l ^ 3) l f) where
  velocity := dilate l l s.velocity
  pressure := dilate (l ^ 2) l s.pressure
  velocity_smooth := dilate_contDiffOn s.velocity_smooth l l (mapsTo_Ici l)
  pressure_smooth := dilate_contDiffOn s.pressure_smooth _ l (mapsTo_Ici l)
  zero_initial_velocity := fun x ↦ by
    simp only [dilate, mul_zero, s.zero_initial_velocity, smul_zero]
  divergence_free := fun t ht x ↦ by
    rw [dilate_divergence, s.divergence_free (l ^ 2 * t) (mapsTo_Ici l ht), mul_zero]
  navier_stokes := fun t ht x ↦ by
    rw [dilate_residual, s.navier_stokes (l ^ 2 * t) (mul_pos (pow_pos hl 2) ht)]
    rfl
  energy_bounded := dilate_energy s.energy_bounded hl.ne' (mapsTo_Ici l)

/-- For `l ≠ 0`, dilating by `l⁻¹` undoes the dilation of a force by `l`. -/
theorem dilate_inv_dilate {l : ℝ} (hl : l ≠ 0) (f : VelocityField) :
    dilate (l⁻¹ ^ 3) l⁻¹ (dilate (l ^ 3) l f) = f := by
  funext z
  have h1 : l⁻¹ ^ 3 * l ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hl, one_pow]
  have h2 : l ^ 2 * (l⁻¹ ^ 2 * z.1) = z.1 := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hl, one_pow, one_mul]
  simp only [dilate, smul_smul, h1, h2, one_smul, mul_inv_cancel₀ hl, Prod.mk.eta]

/-- **Breakdown is invariant under dilation.** For every force `f`, every viscosity `ν` and every
`l > 0`, the dilated force `l³ f (l² t, l x)` has a global smooth solution of bounded energy from
rest if and only if `f` has one.

Why it matters: the absence of a global solution passes to every dilated copy of a force, and
back.
Proof idea: a global solution dilates to a global solution (`dilateSolution`), and the dilation
by `l⁻¹` undoes the dilation by `l`. -/
theorem nonempty_globalSolution_dilate_iff {ν : ℝ} {f : VelocityField} {l : ℝ} (hl : 0 < l) :
    Nonempty (GlobalFiniteEnergySolution ν (dilate (l ^ 3) l f)) ↔
      Nonempty (GlobalFiniteEnergySolution ν f) := by
  refine ⟨fun ⟨s⟩ ↦ ?_, fun ⟨s⟩ ↦ ⟨dilateSolution s hl⟩⟩
  have s' := dilateSolution s (inv_pos.2 hl)
  rw [dilate_inv_dilate hl.ne'] at s'
  exact ⟨s'⟩

/-! ## Every flow with blowup has no global solution -/

/-- **Every flow with blowup has no global solution.** Let `(u, p)` be a flow with the properties
`BlowupAt ν T` for the force `f`, at a viscosity `ν > 0`. Then no global smooth solution of
bounded energy from rest exists for the force `f` at viscosity `ν`.

Why it matters: the breakdown clause of Theorem 1.1 holds for every flow with blowup at any
time `T > 0`, so it holds for every dilated copy.
Proof idea: for `T = 1` this is `ProblemStatement.CandidateProperties.no_global_solution` of
`NavierStokes.Robustness.Breakdown` (a consequence of Lemma 10.5 of the paper of Theorem 1.1 and
of the rescaling to viscosity one); the dilation by `l = T ^ (1/2)` moves it to every singular
time. -/
theorem BlowupAt.no_global_solution {ν T : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set Space} (h : BlowupAt ν T u p f K) (hν : 0 < ν) :
    ¬ Nonempty (GlobalFiniteEnergySolution ν f) := by
  have hl : 0 < Real.sqrt T := Real.sqrt_pos.2 h.pos
  have hT : T / Real.sqrt T ^ 2 = 1 := by rw [Real.sq_sqrt h.pos.le, div_self h.pos.ne']
  have h1 := blowupAt_dilate h hl
  rw [hT] at h1
  exact (not_congr (nonempty_globalSolution_dilate_iff hl)).1
    (ProblemStatement.CandidateProperties.no_global_solution hν (blowupAt_one_iff.1 h1))

/-! ## The norms of the force before the singular time -/

/-- A force with compact support in positive time vanishes at the times `t ≤ 0`, so its mixed
norms over the time interval `(0, T)` are its mixed norms over the times `t < T`. -/
private theorem mixedNorm_Ioo_eq_Iio {f : VelocityField} (hf : CompactPositiveTimeSupport f)
    (T : ℝ) (p q : ℝ≥0∞) :
    mixedNorm p q f (volume.restrict (Ioo 0 T)) volume =
      mixedNorm p q f (volume.restrict (Iio T)) volume :=
  mixedNorm_restrict_eq_of_subset measurableSet_Ioo measurableSet_Iio Ioo_subset_Iio_self
    (fun _ ht _ ↦ image_eq_zero_of_notMem_tsupport fun hz ↦ ht.2 ⟨(hf.2 hz).1, ht.1⟩) p q _ _

/-- The case of singular time `1` of `mixedNorm_Ioo_pos`. -/
private theorem mixedNorm_Ioo_pos_one {ν : ℝ} (hν : 0 ≤ ν) {u f : VelocityField}
    {p : PressureField} {K : Set Space} (hc : CandidateProperties ν u p f K) {p' q : ℝ≥0∞}
    (hp : p' ≠ 0) (hq : q ≠ 0) : 0 < mixedNorm p' q f (volume.restrict (Ioo 0 1)) volume := by
  obtain ⟨t, ht, x, hpos⟩ := hc.exists_inner_pos hν
  refine pos_iff_ne_zero.2 fun h ↦ hpos.ne' ?_
  rw [(hc.force_smooth.continuous.mixedNorm_restrict_eq_zero_iff hp hq volume volume
    isOpen_Ioo).1 h t ht x, inner_zero_right]

/-- **The norms of the force before the singular time are positive.** Let `(u, p)` be a flow with
the properties `BlowupAt ν T` at a viscosity `ν ≥ 0`, with force `f`; for `T = 1` these are the
properties of Theorem 1.1. Then the mixed norm of `f` over the time interval `(0, T)`, that is
before the singular time, is positive for all nonzero exponents `p`, `q` in `(0, ∞]`. The mixed
norm over all times is at least this norm (Mathlib's `MeasureTheory.eLpNorm_mono_measure`).

Why it matters: no flow with blowup has a force of norm zero before the singular time. So the
critical norms, which the compression does not change, are positive.
Proof idea: the reason is the energy balance: for `T = 1` there is a point `(t, x)` with
`0 < t < 1` at which the force does positive work
(`ProblemStatement.CandidateProperties.exists_inner_pos`), so the force is not zero there; the
dilation by `l = T ^ (1/2)` moves this to every singular time. -/
theorem mixedNorm_Ioo_pos {ν T : ℝ} (hν : 0 ≤ ν) {u f : VelocityField} {p : PressureField}
    {K : Set Space} (h : BlowupAt ν T u p f K) {p' q : ℝ≥0∞} (hp : p' ≠ 0) (hq : q ≠ 0) :
    0 < mixedNorm p' q f (volume.restrict (Ioo 0 T)) volume := by
  have hl : 0 < Real.sqrt T := Real.sqrt_pos.2 h.pos
  have hT : T / Real.sqrt T ^ 2 = 1 := by rw [Real.sq_sqrt h.pos.le, div_self h.pos.ne']
  have h1 := blowupAt_dilate h hl
  have hlaw := mixedNorm_dilate_force_restrict_Iio hl f T p' q
  rw [hT] at h1 hlaw
  have hpos := mixedNorm_Ioo_pos_one hν (blowupAt_one_iff.1 h1) hp hq
  rw [mixedNorm_Ioo_eq_Iio h1.force_support, hlaw,
    ← mixedNorm_Ioo_eq_Iio h.force_support] at hpos
  exact (ENNReal.mul_pos_iff.1 hpos).2

/-! ## The derivatives of the dilated force -/

/-- The linear map `(t, x) ↦ (l² t, l x)` of space-time. -/
private def dilation (l : ℝ) : SpaceTime →L[ℝ] SpaceTime :=
  (l ^ 2 • ContinuousLinearMap.fst ℝ ℝ Space).prod (l • ContinuousLinearMap.snd ℝ ℝ Space)

/-- For `0 ≤ l ≤ 1` the map `(t, x) ↦ (l² t, l x)` has operator norm at most `l`. -/
private theorem norm_dilation_le {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : ‖dilation l‖ ≤ l := by
  refine ContinuousLinearMap.opNorm_le_bound _ hl0 fun z ↦ ?_
  have h1 : ‖l ^ 2 • z.1‖ ≤ l * ‖z.1‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  have h2 : ‖l • z.2‖ ≤ l * ‖z.2‖ :=
    le_of_eq (by rw [norm_smul, Real.norm_of_nonneg hl0])
  rw [Prod.norm_def, Prod.norm_def, mul_max_of_nonneg _ _ hl0]
  exact max_le_max h1 h2

/-- **The derivatives of a dilated field.** Let `g` be a field on space-time with values in a
real normed space that is `j` times continuously differentiable, let `B` bound the norm of its
`j`-th derivative in `(t, x)` at every point, and let `0 ≤ l ≤ 1`. Then for every real `a` the
`j`-th derivative of `a • g (l² t, l x)` has norm at most `|a| l ^ j B` at every point. The norm
is the operator norm of `iteratedFDeriv ℝ j` for the norm `max (|t|, ‖x‖)` of `ℝ × ℝ³`, with the
Euclidean norm of `x`. For the dilated force `a = l³`, and the factor is `l ^ (3 + j)`. (The law
for `m` time derivatives and `n` space derivatives has the factor `l ^ (2 m + n)`; it is not
proved here.)

Why it matters: for small `l` the dilated force `l³ f (l² t, l x)` is small with its
derivatives up to a given order. This is used in the subcritical case.
Proof idea: the dilated field is `a • (g ∘ L)` for the linear map `L (t, x) = (l² t, l x)`,
whose operator norm is at most `l` for `0 ≤ l ≤ 1`. The `j`-th derivative of `g ∘ L` is the
`j`-th derivative of `g` composed with `L` in each argument. -/
theorem norm_iteratedFDeriv_dilate_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} {j : ℕ} (hg : ContDiff ℝ j g) (a : ℝ) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) {B : ℝ} (hB : ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ B) (z : SpaceTime) :
    ‖iteratedFDeriv ℝ j (dilate a l g) z‖ ≤ |a| * l ^ j * B := by
  have he : dilate a l g = a • (g ∘ dilation l) := rfl
  have hcomp : ContDiffAt ℝ j (g ∘ dilation l) z :=
    (hg.comp (dilation l).contDiff).contDiffAt
  rw [he, iteratedFDeriv_const_smul_apply hcomp, norm_smul, Real.norm_eq_abs,
    (dilation l).iteratedFDeriv_comp_right hg z le_rfl, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_dilation_le hl0 hl1) j) (hB _)
    (norm_nonneg _) (pow_nonneg hl0 j)

/-! ## The two families of rescaled copies -/

/-- The image of a set in the closed ball of radius `R` under the dilation by `c` lies in the
closed ball of radius `|c| R`. -/
private theorem image_smul_subset_closedBall {K : Set Space} {R : ℝ}
    (hK : K ⊆ Metric.closedBall 0 R) (c : ℝ) :
    (fun x : Space ↦ c • x) '' K ⊆ Metric.closedBall 0 (|c| * R) := by
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hK hx)
  exact mem_closedBall_zero_iff.2 (by
    simpa only [norm_smul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hxR (abs_nonneg c))

/-- For `l > 0` the image under `x ↦ x / l` of a set in the closed ball of radius `R` lies in the
closed ball of radius `R / l`. -/
private theorem image_inv_smul_subset_closedBall {K : Set Space} {R : ℝ}
    (hK : K ⊆ Metric.closedBall 0 R) {l : ℝ} (hl : 0 < l) :
    (fun x : Space ↦ l⁻¹ • x) '' K ⊆ Metric.closedBall 0 (R / l) := by
  refine (image_smul_subset_closedBall hK l⁻¹).trans
    (Metric.closedBall_subset_closedBall (le_of_eq ?_))
  rw [abs_of_pos (inv_pos.2 hl), inv_mul_eq_div]

/-- A compact set and a field of compact support lie in one ball: there is a radius `R ≥ 0` such
that the set lies in the closed ball of radius `R` around the origin and the field vanishes at
all points `(t, x)` with `‖x‖ > R`. -/
private theorem exists_radius {K : Set Space} (hK : IsCompact K) {f : VelocityField}
    (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ K ⊆ Metric.closedBall 0 R ∧ ∀ z : SpaceTime, R < ‖z.2‖ → f z = 0 := by
  obtain ⟨R, hR⟩ :=
    (hK.union (hf.isCompact.image continuous_snd)).isBounded.subset_closedBall (0 : Space)
  have hR' := hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  refine ⟨max R 0, le_max_right R 0, subset_union_left.trans hR', fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ not_le.2 hz ?_⟩
  exact mem_closedBall_zero_iff.1 (hR' (Or.inr ⟨z, h, rfl⟩))

/-- **A dilation of space shrinks the support.** If a field `g` on space-time vanishes at all
points `(t, x)` with `‖x‖ > R`, then for every real `a`, every `l > 0` and every map `τ` of the
time, the field `(t, x) ↦ a • g (τ t, l x)` vanishes at all points `(t, x)` with `‖x‖ > R / l`.
With the clock of Corollary 10.6 as `τ` this field is the compressed one
(`ParabolicScaling.pull`), with `τ t = l² t` the dilated one (`dilate`).

Why it matters: the statements locate the force of the rescaled copies in space at all times,
also after the singular time.
Proof idea: `‖l x‖ = l ‖x‖`, so `‖x‖ > R / l` gives `‖l x‖ > R`. -/
theorem smul_comp_eq_zero_of_lt_norm {V : Type*} [Zero V] [SMulZeroClass ℝ V]
    {g : SpaceTime → V} {R : ℝ} (hg : ∀ z : SpaceTime, R < ‖z.2‖ → g z = 0) (a : ℝ) {l : ℝ}
    (hl : 0 < l) (τ : ℝ → ℝ) {z : SpaceTime} (hz : R / l < ‖z.2‖) :
    a • g (τ z.1, l • z.2) = 0 := by
  have h : R < ‖l • z.2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
    exact (div_lt_iff₀' hl).1 hz
  rw [hg (τ z.1, l • z.2) h, smul_zero]

/-- The kinetic energy is nonnegative. -/
theorem kineticEnergy_nonneg (u : VelocityField) (t : ℝ) : 0 ≤ kineticEnergy u t := by
  unfold kineticEnergy
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **The compressed copies of a flow, with the singular time kept at one.** Let `(u, p)` be a
flow with the properties of Theorem 1.1 at a viscosity `ν > 0`, with force `f` and compact set
`K`, whose velocity and pressure vanish for `|t| ≤ 3/8`. Let its kinetic energy be at most `E`
at every time in `[0, 1)`, let `K` lie in the closed ball of radius `R` around the origin and
let `f` vanish at all points `(t, x)` with `‖x‖ > R`. Then for every `l > 1` the compressed
fields `velocity l u`, `pressure l p`, `force l f` of Corollary 10.6 have the properties of
Theorem 1.1 at viscosity `ν`, with singular time `1` and the compact set `l⁻¹ K`; the compressed
force has no global smooth solution of bounded energy from rest;
`‖force l f‖_{L^p_t L^q_x} = l ^ scalingExponent p q * ‖f‖_{L^p_t L^q_x}` for all exponents in
`[0, ∞]`, for the norms over all times and for the norms over the time interval `(0, 1)`; the
kinetic energy of the compressed velocity is at most `E / l` at every time in `[0, 1)`; `l⁻¹ K`
lies in the closed ball of radius `R / l` around the origin; and the compressed force vanishes
at all points `(t, x)` with `‖x‖ > R / l`, at all times `t`. This holds for every flow of this
class.

Why it matters: it is the law of the compressed copies for every flow of Theorem 1.1 that is at
rest for `|t| ≤ 3/8`. The supercritical and the critical case are read off from it.
Proof idea: `ParabolicScaling.compressedCandidate` gives the properties of Theorem 1.1,
`ParabolicScaling.mixedNorm_force` and `ParabolicScaling.mixedNorm_force_restrict_Iio` the
norms, `ParabolicScaling.kineticEnergy_velocity` the energy and `smul_comp_eq_zero_of_lt_norm`
the support of the force. -/
theorem compressed_family {ν : ℝ} (hν : 0 < ν) {u f : VelocityField} {p : PressureField}
    {K : Set Space} (hc : CandidateProperties ν u p f K)
    (hrest : ∀ t : ℝ, |t| ≤ 3 / 8 → ∀ x : Space, u (t, x) = 0 ∧ p (t, x) = 0) {E R : ℝ}
    (hE : ∀ t ∈ Ico (0 : ℝ) 1, kineticEnergy u t ≤ E) (hR : K ⊆ Metric.closedBall 0 R)
    (hf : ∀ z : SpaceTime, R < ‖z.2‖ → f z = 0) {l : ℝ} (hl : 1 < l) :
    CandidateProperties ν (ParabolicScaling.velocity l u) (ParabolicScaling.pressure l p)
        (ParabolicScaling.force l f) ((fun x : Space ↦ l⁻¹ • x) '' K) ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν (ParabolicScaling.force l f)) ∧
      (∀ p' q : ℝ≥0∞, mixedNorm p' q (ParabolicScaling.force l f) =
        ENNReal.ofReal (l ^ scalingExponent p' q) * mixedNorm p' q f) ∧
      (∀ p' q : ℝ≥0∞,
        mixedNorm p' q (ParabolicScaling.force l f) (volume.restrict (Ioo 0 1)) volume =
          ENNReal.ofReal (l ^ scalingExponent p' q) *
            mixedNorm p' q f (volume.restrict (Ioo 0 1)) volume) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, kineticEnergy (ParabolicScaling.velocity l u) t ≤ E / l) ∧
      (fun x : Space ↦ l⁻¹ • x) '' K ⊆ Metric.closedBall 0 (R / l) ∧
      ∀ z : SpaceTime, R / l < ‖z.2‖ → ParabolicScaling.force l f z = 0 := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hE0 : 0 ≤ E := (kineticEnergy_nonneg u 0).trans (hE 0 ⟨le_rfl, zero_lt_one⟩)
  have hcomp := ParabolicScaling.compressedCandidate hc hrest hl
  refine ⟨hcomp, ProblemStatement.CandidateProperties.no_global_solution hν hcomp,
    fun p' q ↦ ParabolicScaling.mixedNorm_force hl0 f p' q, fun p' q ↦ ?_, fun t ht ↦ ?_,
    image_inv_smul_subset_closedBall hR hl0,
    fun z hz ↦ smul_comp_eq_zero_of_lt_norm hf (l ^ 3) hl0 (ParabolicScaling.clock l) hz⟩
  · rw [mixedNorm_Ioo_eq_Iio hcomp.force_support, mixedNorm_Ioo_eq_Iio hc.force_support,
      ParabolicScaling.mixedNorm_force_restrict_Iio hl0]
  · rw [ParabolicScaling.kineticEnergy_velocity hl0, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (kineticEnergy_zeroBefore_le hE0 hE (ParabolicScaling.clock_lt_one hl0 ht.2))
      (inv_nonneg.2 hl0.le)

/-- **The dilated copies of a flow with blowup, with the singular time `T / l²`.** Let `(u, p)` be
a flow with the properties `BlowupAt ν T` at a viscosity `ν > 0`, with force `f` and compact set
`K`. Let its kinetic energy be at most `E` at every time in `[0, T)`, let `K` lie in the closed
ball of radius `R` around the origin and let `f` vanish at all points `(t, x)` with `‖x‖ > R`.
Then for every `l > 0` the dilated fields `l u (l² t, l x)`, `l² p (l² t, l x)`,
`l³ f (l² t, l x)` have the properties `BlowupAt ν (T / l²)` with the compact set `l⁻¹ K`; the
dilated force has no global smooth solution of bounded energy from rest;
`‖dilate (l ^ 3) l f‖_{L^p_t L^q_x} = l ^ scalingExponent p q * ‖f‖_{L^p_t L^q_x}` for all
exponents in `[0, ∞]`, for the norms over all times, and likewise for the norm of the dilated
force over the time interval `(0, T / l²)` and the norm of `f` over `(0, T)`; the kinetic energy
of the dilated velocity is at most `E / l` at every time in `[0, T / l²)`; `l⁻¹ K` lies in the
closed ball of radius `R / l` around the origin; and the dilated force vanishes at all points
`(t, x)` with `‖x‖ > R / l`, at all times `t`. This holds for every flow of this class. For
`l < 1` the singular time and the bounds are larger than those of the flow, for `l > 1`
smaller.

Why it matters: it is the law of the dilated copies for every flow with blowup. The
subcritical case is read off from it.
Proof idea: `blowupAt_dilate` gives the properties, `BlowupAt.no_global_solution` the
breakdown, `mixedNorm_dilate_force` and `mixedNorm_dilate_force_restrict_Iio` the norms,
`kineticEnergy_dilate` the energy and `smul_comp_eq_zero_of_lt_norm` the support of the
force. -/
theorem dilated_family {ν T : ℝ} (hν : 0 < ν) {u f : VelocityField} {p : PressureField}
    {K : Set Space} (h : BlowupAt ν T u p f K) {E R : ℝ}
    (hE : ∀ t ∈ Ico (0 : ℝ) T, kineticEnergy u t ≤ E) (hR : K ⊆ Metric.closedBall 0 R)
    (hf : ∀ z : SpaceTime, R < ‖z.2‖ → f z = 0) {l : ℝ} (hl : 0 < l) :
    BlowupAt ν (T / l ^ 2) (dilate l l u) (dilate (l ^ 2) l p) (dilate (l ^ 3) l f)
        ((fun x : Space ↦ l⁻¹ • x) '' K) ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν (dilate (l ^ 3) l f)) ∧
      (∀ p' q : ℝ≥0∞, mixedNorm p' q (dilate (l ^ 3) l f) =
        ENNReal.ofReal (l ^ scalingExponent p' q) * mixedNorm p' q f) ∧
      (∀ p' q : ℝ≥0∞,
        mixedNorm p' q (dilate (l ^ 3) l f) (volume.restrict (Ioo 0 (T / l ^ 2))) volume =
          ENNReal.ofReal (l ^ scalingExponent p' q) *
            mixedNorm p' q f (volume.restrict (Ioo 0 T)) volume) ∧
      (∀ t ∈ Ico (0 : ℝ) (T / l ^ 2), kineticEnergy (dilate l l u) t ≤ E / l) ∧
      (fun x : Space ↦ l⁻¹ • x) '' K ⊆ Metric.closedBall 0 (R / l) ∧
      ∀ z : SpaceTime, R / l < ‖z.2‖ → dilate (l ^ 3) l f z = 0 := by
  have hd := blowupAt_dilate h hl
  refine ⟨hd, hd.no_global_solution hν, fun p' q ↦ mixedNorm_dilate_force hl f p' q,
    fun p' q ↦ ?_, fun t ht ↦ ?_, image_inv_smul_subset_closedBall hR hl,
    fun z hz ↦ smul_comp_eq_zero_of_lt_norm hf (l ^ 3) hl (fun t ↦ l ^ 2 * t) hz⟩
  · rw [mixedNorm_Ioo_eq_Iio hd.force_support, mixedNorm_Ioo_eq_Iio h.force_support,
      mixedNorm_dilate_force_restrict_Iio hl]
  · rw [kineticEnergy_dilate hl, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hE _ (mul_mem_Ico hl ht)) (inv_nonneg.2 hl.le)

/-- **Blowup at any prescribed time.** For every viscosity `ν > 0` and every time `T > 0` there
is a flow with the properties `BlowupAt ν T`, without a global smooth solution of bounded energy
for its force.

Why it matters: `BlowupAt ν T` is satisfied for all `ν > 0` and `T > 0`, so the statements of
this file about every flow with these properties are about a class that is not empty.
Proof idea: the flow is the copy of a flow of Theorem 1.1 dilated by `l = T ^ (-1/2)`
(`blowupAt_dilate`). -/
theorem exists_blowupAt {ν : ℝ} (hν : 0 < ν) {T : ℝ} (hT : 0 < T) :
    ∃ u : VelocityField, ∃ P : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      BlowupAt ν T u P f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) := by
  obtain ⟨u, P, F, K, hc, -, -⟩ := breakdown_with_initial_rest ν hν
  have hl : 0 < (Real.sqrt T)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hT)
  have hT' : 1 / (Real.sqrt T)⁻¹ ^ 2 = T := by
    rw [inv_pow, one_div, inv_inv, Real.sq_sqrt hT.le]
  have h := blowupAt_dilate (blowupAt_one_iff.2 hc) hl
  rw [hT'] at h
  exact ⟨_, _, _, _, h, h.no_global_solution hν⟩

/-! ## The three cases, at every viscosity `ν > 0` -/

/-- If `l ^ s → 0` along a filter, then `l ^ s * N < ε` eventually, for a finite `N` and
`ε > 0`. -/
private theorem eventually_ofReal_rpow_mul_lt {φ : Filter ℝ} {s : ℝ}
    (hφ : Tendsto (fun l : ℝ ↦ l ^ s) φ (𝓝 0)) {N ε : ℝ≥0∞} (hN : N ≠ ⊤) (hε : 0 < ε) :
    ∀ᶠ l in φ, ENNReal.ofReal (l ^ s) * N < ε := by
  have h : Tendsto (fun l : ℝ ↦ ENNReal.ofReal (l ^ s) * N) φ (𝓝 (ENNReal.ofReal 0 * N)) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hφ) (Or.inr hN)
  rw [ENNReal.ofReal_zero, zero_mul] at h
  exact (tendsto_order.1 h).2 ε hε

/-- For a negative exponent `s`, `l ^ s → 0` as `l → ∞`. -/
private theorem tendsto_rpow_atTop_zero {s : ℝ} (hs : s < 0) :
    Tendsto (fun l : ℝ ↦ l ^ s) atTop (𝓝 0) := by
  simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.2 hs)

/-- For a positive exponent `s`, `l ^ s → 0` as `l ↓ 0`. -/
private theorem tendsto_rpow_nhdsGT_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun l : ℝ ↦ l ^ s) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto
  rw [Real.zero_rpow hs.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- `B / l < ε` for all large `l`. -/
private theorem eventually_div_lt (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, B / l < ε :=
  (tendsto_order.1 (tendsto_const_nhds.div_atTop tendsto_id)).2 ε hε

/-- **Critical exponents: the compression does not change the norm of the force.** For every
viscosity `ν > 0` there is a force `F`, the force of a flow with the properties of Theorem 1.1
at viscosity `ν`, with finite mixed norms that are positive over the time interval `(0, 1)` for
nonzero exponents, such that for every finite set `S` of exponent pairs `(p, q)` in `[0, ∞]²`
with `scalingExponent p q < 0` and every `ε > 0` there is a flow with the properties of
Theorem 1.1 at viscosity `ν`, with singular time `1` and without a global smooth solution of
bounded energy, with kinetic energy less than `ε` at every time in `[0, 1)` and compact set in
the closed ball of radius `ε` around the origin, whose force `f` vanishes at all points `(t, x)`
with `‖x‖ > ε`, at all times `t`, and satisfies `‖f‖_{L^p_t L^q_x} < ε` for all pairs in `S` and
`‖f‖_{L^p_t L^q_x} = ‖F‖_{L^p_t L^q_x}` for all exponents with `scalingExponent p q = 0`, that
is `2 / p + 3 / q = 3` for nonzero exponents (for instance `(1, 3)` and `(2, 3/2)`,
`scalingExponent_one_three`, `scalingExponent_two_three_halves`); this equality holds for the
norms over all times and for the norms over the time interval `(0, 1)`. A pair with a zero
exponent is allowed and carries no information. So one and the same flow is small in the
supercritical norms of `S`, in energy and in the ball that contains its compact set and the
support of its force, and has every critical norm of its force equal to that of `F`. The norms
written without a measure are over all times; they are at least the norms over `(0, 1)` (Mathlib's
`MeasureTheory.eLpNorm_mono_measure`), so they are positive as well. In the proof the flows
are the compressed copies of the flow with force `F` (`compressed_family`). For a critical norm
only this equality and positivity are proved, and no quantitative lower bound; the module
docstring gives one known example of such a bound.

Why it matters: on the critical line the rescaling does not make the force small. Along the
compressed family each critical norm of the force keeps its own value, which is finite and,
for nonzero exponents, positive, while the supercritical norms, the energy and the supports
shrink. The witnesses are copies of one flow; no threshold for a critical norm is proved.
Proof idea: `compressed_family` for the flow of `breakdown_with_initial_rest` and a large
`l`. The factor `l ^ scalingExponent p q` is `1` on the critical line and tends to zero for
the pairs of `S`. -/
@[answers unforced : construction]
theorem exists_force_critical {ν : ℝ} (hν : 0 < ν) :
    ∃ F : VelocityField,
      (∃ u₀ : VelocityField, ∃ P₀ : PressureField, ∃ K₀ : Set Space,
        CandidateProperties ν u₀ P₀ F K₀) ∧
      (∀ p q : ℝ≥0∞, mixedNorm p q F < ⊤) ∧
      (∀ p q : ℝ≥0∞, p ≠ 0 → q ≠ 0 →
        0 < mixedNorm p q F (volume.restrict (Ioo 0 1)) volume) ∧
      ∀ S : Finset (ℝ≥0∞ × ℝ≥0∞), (∀ pq ∈ S, scalingExponent pq.1 pq.2 < 0) →
      ∀ ε : ℝ, 0 < ε →
        ∃ u : VelocityField, ∃ P : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
          CandidateProperties ν u P f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
          (∀ pq ∈ S, mixedNorm pq.1 pq.2 f < ENNReal.ofReal ε) ∧
          (∀ p q : ℝ≥0∞, scalingExponent p q = 0 → mixedNorm p q f = mixedNorm p q F ∧
            mixedNorm p q f (volume.restrict (Ioo 0 1)) volume =
              mixedNorm p q F (volume.restrict (Ioo 0 1)) volume) ∧
          (∀ t ∈ Ico (0 : ℝ) 1, kineticEnergy u t < ε) ∧ K ⊆ Metric.closedBall 0 ε ∧
          ∀ z : SpaceTime, ε < ‖z.2‖ → f z = 0 := by
  obtain ⟨u, P, F, K, hc, -, hrest⟩ := breakdown_with_initial_rest ν hν
  obtain ⟨E, -, hE⟩ := hc.energy_bounded
  obtain ⟨R, -, hR, hRf⟩ := exists_radius hc.support_compact hc.force_support.1
  have hfin (p q : ℝ≥0∞) : mixedNorm p q F < ⊤ :=
    hc.force_smooth.continuous.mixedNorm_lt_top hc.force_support.1 p q volume volume
  refine ⟨F, ⟨u, P, K, hc⟩, hfin,
    fun p q hp hq ↦ mixedNorm_Ioo_pos hν.le (blowupAt_one_iff.2 hc) hp hq, fun S hS ε hε ↦ ?_⟩
  have hnorm : ∀ᶠ l : ℝ in atTop, ∀ pq ∈ S,
      ENNReal.ofReal (l ^ scalingExponent pq.1 pq.2) * mixedNorm pq.1 pq.2 F <
        ENNReal.ofReal ε :=
    (eventually_all_finset S).2 fun pq hpq ↦ eventually_ofReal_rpow_mul_lt
      (tendsto_rpow_atTop_zero (hS pq hpq)) (hfin pq.1 pq.2).ne (ENNReal.ofReal_pos.2 hε)
  obtain ⟨l, ⟨⟨hn, he⟩, hr⟩, hl⟩ := (((hnorm.and (eventually_div_lt E hε)).and
    (eventually_div_lt R hε)).and (eventually_gt_atTop 1)).exists
  obtain ⟨hcl, hnol, hf, hf1, hu, hK, hz⟩ :=
    compressed_family hν hc hrest (fun t ht ↦ (hE t ht).2) hR hRf hl
  exact ⟨_, _, _, _, hcl, hnol, fun pq hpq ↦ (hf pq.1 pq.2).trans_lt (hn pq hpq),
    fun p q h ↦ ⟨ParabolicScaling.mixedNorm_force_of_scalingExponent_eq_zero h
      (zero_lt_one.trans hl) F,
      by rw [hf1 p q, h, Real.rpow_zero, ENNReal.ofReal_one, one_mul]⟩,
    fun t ht ↦ (hu t ht).trans_lt he, hK.trans (Metric.closedBall_subset_closedBall hr.le),
    fun z hz' ↦ hz z (hr.trans hz')⟩

/-- **Supercritical exponents: the force, the energy and the compact set are small together.**
For every viscosity `ν > 0`, every finite set `S` of exponent pairs `(p, q)` in `[0, ∞]²` with
`scalingExponent p q < 0`, that is `2 / p + 3 / q > 3` for nonzero exponents (for instance
`(1, 1)`, `scalingExponent_one_one`), and every `ε > 0`, there is a flow with the properties of
Theorem 1.1 at viscosity `ν`, with singular time `1` and without a global smooth solution of
bounded energy, whose force satisfies `‖f‖_{L^p_t L^q_x} < ε` for all pairs in `S`, whose kinetic
energy is less than `ε` at every time in `[0, 1)`, whose compact set, which contains the
supports of the velocity and of the pressure before the singular time, lies in the closed ball of
radius `ε` around the origin, and whose force vanishes at all points `(t, x)` with `‖x‖ > ε`, at
all times `t`. The norms are over all times. A pair with a zero exponent is allowed and carries
no information. This is `exists_force_critical` without the critical norms. In the proof the
flow is a copy of a flow of Theorem 1.1 compressed by some `l > 1`, and the supremum of the force
of such a copy is `l³` times that of the force of that flow (`ParabolicScaling.mixedNorm_force`
at `(∞, ∞)`, where the exponent is `3`). This is not part of the statement, which gives no lower
bound for the supremum of the force.

Why it matters: in the norms above the critical line the size of the force is no obstruction
to a blowup at time one. The force can be as small as wanted, together with the energy and the
supports. This is an existence statement: the witnesses are compressed copies of one flow, not
every flow of Theorem 1.1.
Proof idea: `exists_force_critical` without the clauses on the critical norms. -/
@[answers unforced : construction]
theorem exists_small_force_supercritical {ν : ℝ} (hν : 0 < ν) (S : Finset (ℝ≥0∞ × ℝ≥0∞))
    (hS : ∀ pq ∈ S, scalingExponent pq.1 pq.2 < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : VelocityField, ∃ P : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      CandidateProperties ν u P f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      (∀ pq ∈ S, mixedNorm pq.1 pq.2 f < ENNReal.ofReal ε) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, kineticEnergy u t < ε) ∧ K ⊆ Metric.closedBall 0 ε ∧
      ∀ z : SpaceTime, ε < ‖z.2‖ → f z = 0 := by
  obtain ⟨_, -, -, -, h⟩ := exists_force_critical hν
  obtain ⟨u, P, f, K, hc, hno, hf, -, hu, hK, hz⟩ := h S hS ε hε
  exact ⟨u, P, f, K, hc, hno, hf, hu, hK, hz⟩

/-- **Subcritical exponents: the force is small and the singular time is late.** For every
viscosity `ν > 0` there are constants `E ≥ 0`, `R ≥ 0` such that for every finite set `S` of
exponent pairs `(p, q)` in `[0, ∞]²` with `scalingExponent p q > 0`, that is
`2 / p + 3 / q < 3` for nonzero exponents (for instance `(∞, ∞)`, `scalingExponent_top_top`),
every order `k` and every `ε > 0`, there are `l` in `(0, ε)` and a flow with the properties
`BlowupAt ν (1 / l²)`, without a global smooth solution of bounded energy, whose force `f`
satisfies `‖f‖_{L^p_t L^q_x} < ε` for all pairs in `S` and `‖D^j f‖ < ε` at every point of
space-time for all `j ≤ k`, where `D^j f` is the `j`-th derivative in `(t, x)`. A pair with a
zero exponent is allowed and carries no information. No smallness of the flow is proved: the
singular time is `1 / l² > 1 / ε²`, and the bounds for the kinetic energy before the singular
time and for the radius of a ball around the origin that contains the compact set and outside
which the force vanishes at all times are `E / l` and `R / l`, which grow as `l` decreases; no
lower bound for the energy or the radius is stated here (`kineticEnergy_dilate` is the exact
law). The norms are over all times. In the proof the flow is a dilated copy of a flow of
Theorem 1.1 (`dilated_family`).

Why it matters: below the critical line the force can be made small as well, with its
derivatives, but here only by a dilation that sends the singular time to infinity. So this
smallness says nothing about a blowup at a fixed time.
Proof idea: `dilated_family` for the flow of `breakdown_with_initial_rest` and a small `l`.
The factor `l ^ scalingExponent p q` tends to zero for the pairs of `S`, and
`norm_iteratedFDeriv_dilate_le` bounds the derivatives of the dilated force by `l³` times the
bounds for those of the force. -/
@[answers unforced : construction]
theorem exists_small_force_subcritical {ν : ℝ} (hν : 0 < ν) :
    ∃ E R : ℝ, 0 ≤ E ∧ 0 ≤ R ∧
      ∀ S : Finset (ℝ≥0∞ × ℝ≥0∞), (∀ pq ∈ S, 0 < scalingExponent pq.1 pq.2) →
      ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ l : ℝ, 0 < l ∧ l < ε ∧
        ∃ u : VelocityField, ∃ P : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
          BlowupAt ν (1 / l ^ 2) u P f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
          (∀ pq ∈ S, mixedNorm pq.1 pq.2 f < ENNReal.ofReal ε) ∧
          (∀ j ≤ k, ∀ z : SpaceTime, ‖iteratedFDeriv ℝ j f z‖ < ε) ∧
          (∀ t ∈ Ico (0 : ℝ) (1 / l ^ 2), kineticEnergy u t ≤ E / l) ∧
          K ⊆ Metric.closedBall 0 (R / l) ∧ ∀ z : SpaceTime, R / l < ‖z.2‖ → f z = 0 := by
  obtain ⟨u, P, F, K, hc, -, -⟩ := breakdown_with_initial_rest ν hν
  obtain ⟨E, hE0, hE⟩ := hc.energy_bounded
  obtain ⟨R, hR0, hR, hRf⟩ := exists_radius hc.support_compact hc.force_support.1
  have hfin (p q : ℝ≥0∞) : mixedNorm p q F < ⊤ :=
    hc.force_smooth.continuous.mixedNorm_lt_top hc.force_support.1 p q volume volume
  have hone : ∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j F z‖ ≤ B := fun j ↦
    (hc.force_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)
      ).bounded_above_of_compact_support (hc.force_support.1.iteratedFDeriv j)
  choose D hD using hone
  refine ⟨E, R, hE0, hR0, fun S hS k ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := ((Finset.range (k + 1)).image D).exists_le
  have hnorm : ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ pq ∈ S,
      ENNReal.ofReal (l ^ scalingExponent pq.1 pq.2) * mixedNorm pq.1 pq.2 F <
        ENNReal.ofReal ε :=
    (eventually_all_finset S).2 fun pq hpq ↦ eventually_ofReal_rpow_mul_lt
      (tendsto_rpow_nhdsGT_zero (hS pq hpq)) (hfin pq.1 pq.2).ne (ENNReal.ofReal_pos.2 hε)
  have hsmall : ∀ᶠ l : ℝ in 𝓝[>] 0, l ^ 3 * M < ε := by
    have h : Tendsto (fun l : ℝ ↦ l ^ 3 * M) (𝓝 0) (𝓝 (0 ^ 3 * M)) :=
      ((continuous_pow 3).tendsto 0).mul_const M
    rw [zero_pow (by norm_num), zero_mul] at h
    exact (tendsto_order.1 (h.mono_left nhdsWithin_le_nhds)).2 ε hε
  have hle1 : ∀ᶠ l : ℝ in 𝓝[>] 0, l ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
  have hlt : ∀ᶠ l : ℝ in 𝓝[>] 0, l < ε := nhdsWithin_le_nhds (Iio_mem_nhds hε)
  have hpos : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l := eventually_mem_nhdsWithin
  obtain ⟨l, ⟨⟨⟨hn, hs⟩, hl1⟩, hle⟩, hl⟩ :=
    ((((hnorm.and hsmall).and hle1).and hlt).and hpos).exists
  obtain ⟨hbl, hnol, hf, -, hu, hK, hz⟩ :=
    dilated_family hν (blowupAt_one_iff.2 hc) (fun t ht ↦ (hE t ht).2) hR hRf hl
  refine ⟨l, hl, hle, _, _, _, _, hbl, hnol,
    fun pq hpq ↦ (hf pq.1 pq.2).trans_lt (hn pq hpq), fun j hj z ↦ ?_, hu, hK, hz⟩
  have hjM : D j ≤ M :=
    hM _ (Finset.mem_image_of_mem D (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  have hd := norm_iteratedFDeriv_dilate_le
    (hc.force_smooth.of_le (by exact_mod_cast le_top)) (l ^ 3) hl.le hl1 (hD j) z
  rw [abs_of_pos (pow_pos hl 3), mul_assoc] at hd
  have h1 : l ^ j * D j ≤ M :=
    (mul_le_of_le_one_left ((norm_nonneg _).trans (hD j z)) (pow_le_one₀ hl.le hl1)).trans hjM
  exact (hd.trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg hl.le 3))).trans_lt hs

-- For a continuous field the norm of `L^∞_t L^∞_x` is the supremum norm.
example (f : VelocityField) (hf : Continuous f) : mixedNorm ⊤ ⊤ f = ⨆ z, ‖f z‖ₑ :=
  hf.mixedNorm_top_top volume volume

-- For every flow of Theorem 1.1 the norm of the force in `L^2(0, 1; L^{3/2})` is positive.
example {ν : ℝ} (hν : 0 ≤ ν) {u f : VelocityField} {p : PressureField} {K : Set Space}
    (hc : CandidateProperties ν u p f K) :
    0 < mixedNorm 2 (3 / 2) f (volume.restrict (Ioo 0 1)) volume :=
  mixedNorm_Ioo_pos hν (blowupAt_one_iff.2 hc) (by simp) (by simp)

-- The premises of the two headline statements are satisfiable: `L^1_t L^1_x` is supercritical and
-- `L^∞_t L^∞_x` is subcritical.
example {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ∃ u : VelocityField, ∃ P : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      CandidateProperties ν u P f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      mixedNorm 1 1 f < ENNReal.ofReal ε ∧
      (∀ t ∈ Ico (0 : ℝ) 1, kineticEnergy u t < ε) ∧ K ⊆ Metric.closedBall 0 ε ∧
      ∀ z : SpaceTime, ε < ‖z.2‖ → f z = 0 := by
  have h : scalingExponent 1 1 < 0 := by rw [scalingExponent_one_one]; norm_num
  obtain ⟨u, P, f, K, hc, hno, hf, hu, hK, hz⟩ := exists_small_force_supercritical hν {(1, 1)}
    (fun pq hpq ↦ by rw [Finset.mem_singleton.1 hpq]; exact h) hε
  exact ⟨u, P, f, K, hc, hno, hf (1, 1) (Finset.mem_singleton_self _), hu, hK, hz⟩

example {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ∃ T : ℝ, 1 / ε ^ 2 < T ∧ ∃ u : VelocityField, ∃ P : PressureField, ∃ f : VelocityField,
      ∃ K : Set Space, BlowupAt ν T u P f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
        mixedNorm ⊤ ⊤ f < ENNReal.ofReal ε := by
  have h : 0 < scalingExponent ⊤ ⊤ := by rw [scalingExponent_top_top]; norm_num
  obtain ⟨_, _, -, -, hfam⟩ := exists_small_force_subcritical hν
  obtain ⟨l, hl, hlε, u, P, f, K, hb, hno, hf, -, -, -, -⟩ := hfam {(⊤, ⊤)}
    (fun pq hpq ↦ by rw [Finset.mem_singleton.1 hpq]; exact h) 0 ε hε
  exact ⟨1 / l ^ 2,
    one_div_lt_one_div_of_lt (pow_pos hl 2) (pow_lt_pow_left₀ hlε hl.le two_ne_zero),
    u, P, f, K, hb, hno, hf (⊤, ⊤) (Finset.mem_singleton_self _)⟩

-- The two lemmas of the default library that the implementation notes name are cases of
-- `Reduction.residual_affine`: the change of viscosity of Section 10.4
-- (`ViscosityScaling.rescale_residual`) and the compression of Corollary 10.6 (`pull_residual`
-- of `NavierStokes.Periodic.Periodize.Parabolic`).
example (μ a : ℝ) (ha : a ≠ 0) (u : VelocityField) (p : PressureField) (t : ℝ) (x : Space) :
    navierStokesResidual (a ^ 2 * μ) (ViscosityScaling.rescale a a⁻¹ u)
        (ViscosityScaling.rescale (a ^ 2) a⁻¹ p) t x =
      a • navierStokesResidual μ u p t (a⁻¹ • x) := by
  have h0 : a ^ 2 * μ * a⁻¹ = a * μ := by field_simp
  have h := Reduction.residual_affine h0 0 u p t x
  have h1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have h2 : a ^ 2 * a⁻¹ = a := by field_simp
  simp only [h1, h2, one_mul, add_zero] at h
  exact h

example (ν l : ℝ) (u : VelocityField) (p : PressureField) (t : ℝ) (x : Space) :
    navierStokesResidual ν (ParabolicScaling.pull l l u) (ParabolicScaling.pull (l ^ 2) l p) t x =
      l ^ 3 • navierStokesResidual ν u p (ParabolicScaling.clock l t) (l • x) := by
  have h := Reduction.residual_affine (mul_comm ν l) (1 - l ^ 2) u p t x
  have h3 : l ^ 2 * l = l ^ 3 := by ring
  have hc (s : ℝ) : l * l * s + (1 - l ^ 2) = ParabolicScaling.clock l s := by
    simp only [ParabolicScaling.clock]
    ring
  simp only [hc, h3] at h
  exact h

end NavierStokesR3
