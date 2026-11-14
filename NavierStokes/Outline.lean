/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles
import NavierStokes.Base
import NavierStokes.Torus
import NavierStokes.Waves
import NavierStokes.Mean
import NavierStokes.Actual
import NavierStokes.Iteration
import NavierStokes.R3
import NavierStokes.R3.Candidate.Breakdown
import NavierStokes.R3.Scaling.Viscosity

-- OpenAI's sources state no copyright holder (see NOTICE), so the header above has no copyright
-- line in Mathlib's form.
set_option linter.style.header false

/-!
# Outline of the proof of Theorem 1.1

Theorem 1.1 of the Navier–Stokes paper gives, for every viscosity `ν > 0`, a smooth force with
compact support in space and in positive time, and a velocity and pressure supported in a fixed
compact set that solve the forced Navier–Stokes equations on `ℝ³ × [0, 1)` from zero initial
velocity, with bounded energy on `[0, 1)` and unbounded speed as `t ↑ 1`; no global smooth
solution with the same force and zero datum has bounded energy. The theorem
`NavierStokesR3.theorem_1_1_with_initial_rest` states it, with the flow at rest for `|t| ≤ 3/8`,
and proves it from the steps of the proof, which follow the outline of §3.

## How it works

We build the flow at viscosity one and rescale it to viscosity `ν` by (10.22), which keeps the
singular time `t = 1`. Any divergence-free velocity and pressure solve the forced equations with
their residual (3.1) as the force, so we need a velocity that becomes unbounded as `t ↑ 1` while
its residual extends smoothly through `t = 1` (§2, §3). The leading field is an axisymmetric vortex
core that evolves self-similarly to leading order and concentrates at the origin: with `τ = 1 - t`
and a fixed `0 < h < 1/100`, its radial width is of order `τ^{1/2}`, its axial length of order
`τ^{1/2-h}` and its azimuthal and axial speeds of order `τ^{-1/2-h}`, while its total kinetic
energy, of order `τ^{1/2-3h}`, tends to zero (§2.1). In its central part, fluid spirals inward
and flows axially on opposite sides of a layer close to `z = 0`. The core satisfies its leading
momentum equations, and so does the purely azimuthal heat flow outside it, but joining the two
leaves a residual in the annulus between them that becomes unbounded as `t ↑ 1`: the negative
divergence of a stress supported in the annulus (§2.2, §2.3, §3.2). We choose the profiles so
that this stress lies in the admissible cone of Lemma 4.5 (Theorem 4.6), and §5 corrects them to
every order: the residual of the corrected background is the negative divergence of the annular
stress plus a remainder that vanishes to every order at the singular point, the origin at `t = 1`
(Proposition 5.5 and (5.41)). Oscillatory pulses, each seeded by an exponentially small force and
amplified by the shear of the background, supply the stress through the averaged quadratic
products of two wave families (§2.2, Proposition 7.5). Daneri and Székelyhidi used oscillations to
realize a prescribed stress in their Euler constructions, and Córdoba and Martínez-Zoroa
constructed singularities of the forced Euler equations by successive amplification of
increasingly concentrated vortex layers; here the amplified pulses supply the missing force on a
collapsing background vortex (§1.1). Pulses with distinct labels whose supports overlap receive
disjoint supports in an auxiliary torus variable, so that their products vanish (§6, Lemma 6.1),
and compactly supported mean corrections remove the angular average of the residual and its
radial moment defects (§8). Each correction cycle raises the decay exponent of the residual by
`1/10` (Proposition 9.6), and the corrections, summed with shrinking cutoffs, give a local field
whose residual vanishes to every order at the singular point and whose speed is unbounded
(Proposition 9.9). We cut this field off in space and time, extend its residual to a smooth force
with compact support in positive time, and bound its energy and dissipation (§10.1–§10.3). A
smooth solution of bounded energy with the same force and zero datum agrees with the constructed
velocity on every `[0, T]` with `T < 1` (Lemma 10.5); a global one would be bounded near the
singular point, where the constructed speed is unbounded, so there is none.

## The steps

The proof of `NavierStokesR3.theorem_1_1_with_initial_rest` has four steps.

1. The flow at viscosity one (§4 to §10.3, `NavierStokes.R3`).
   `NavierStokesR3.SelectedCandidate.selected_candidate_one_with_initial_rest` gives a velocity,
   a pressure and a force with the properties of Theorem 1.1 at viscosity one (Proposition 10.1,
   Lemmas 10.3 and 10.4), at rest for `|t| ≤ 3/8`.
2. The rescaling (10.22) (`NavierStokes.R3.Scaling.Viscosity`).
   `NavierStokesR3.ViscosityScaling.candidate_at_viscosity` carries these properties to viscosity
   `ν`.
3. The breakdown (Lemma 10.5, `NavierStokes.R3.Candidate.Breakdown`). The rescaling of step 2,
   `NavierStokesR3.ViscosityScaling.normalizedGlobalSolution`, takes a global solution of bounded
   energy at viscosity `ν` back to viscosity one, where
   `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution_one` excludes it.
4. The rest. The rescaled fields at time `t` are multiples of the fields of step 1 at time `t`, so
   they vanish for `|t| ≤ 3/8`.

## The construction of step 1, in the order of §3

* The leading profile (§4, Theorem 4.6). `NavierStokes.AnnularSlowBase.nonempty_profileData`
  (`NavierStokes.Profiles`) gives a leading profile, joined from the outer profile of Lemma 4.8
  and the inner profile of Proposition 4.10, whose stocks and shears lie in the admissible stress
  cone of Lemma 4.5 on the whole active annulus.
* The base flow (§5, Proposition 5.5). `NavierStokes.Base` corrects the profile to every order.
  The base velocity is divergence free, its residual is the stress force plus an error vanishing
  to every order at the singular point (`NavierStokes.AnnularSlowBase.residual_identity`,
  `NavierStokes.AnnularSlowBase.error_jetRate`), and its speed at the origin tends to infinity
  (`NavierStokes.AnnularSlowBase.axis_tendsto`).
* Separation, oscillations and mean corrections (§6–§8). The auxiliary torus of §6
  (`NavierStokes.Torus`) gives overlapping wave labels disjoint supports: Lemma 6.1 is
  `NavierStokes.PartitionedCovariance.exists_slotSystem`, with the common radius
  `NavierStokes.SlotGeometry.exists_common_radius` of Step 3 of its proof. In §7
  (`NavierStokes.Waves`), the averaged product of the radial and tangent waves of a pair member is
  its squared amplitude times an entry of the pair matrix
  (`NavierStokes.PartitionedCovariance.PairData.diagonal_covariance`), and the two members of a
  pair together give a target in the cone of that matrix
  (`NavierStokes.PartitionedCovariance.PairData.diagonal_pair_reconstruct`, (7.26)): Steps 1 and
  3 of the proof of Proposition 7.5. In §8 (`NavierStokes.Mean`), Corollary 8.5 gives tangential
  stresses (8.18) whose radial divergences cancel the averaged tangential residuals up to two
  bump terms, the covariance targets of the waves
  (`NavierStokes.LocalSignedRequest.requestedStress`); the compactly supported mean corrections
  remove the averaged residual left by the waves, and Lemma 8.7
  (`NavierStokes.FiveRowRank.five_rows`) solves their five moment equations (8.25).
* Iteration and the local field (§9). Proposition 9.5 builds the state at stage zero, and each
  correction cycle of Proposition 9.6 raises the residual exponent by `1/10`; for the selected
  parameters this is the invariant `NavierStokes.SelectedCyclePreservation.state_runInvariant`
  (`NavierStokes.Actual`). Proposition 9.9 (`NavierStokes.Iteration`) sums the corrections into
  the local field, whose residual is flat at the singular point and whose speed at the origin
  tends to infinity (`NavierStokes.GermCandidateAssembly.origin_blowup`); its witness at the
  selected parameters is `NavierStokes.SelectedCandidateAssembly.selected_witness`.
* Compact forcing (§10.1 to §10.3). Proposition 10.1 and Lemma 10.3 localize the fields of the
  witness and extend the residual to a force with compact support in positive time, with the
  uniform energy bound of Lemma 10.4 (`NavierStokesR3.SelectedCandidate.of_localized_fields`, in
  `NavierStokes.R3`).

## Main results

* `NavierStokesR3.theorem_1_1_with_initial_rest`: Theorem 1.1, with the flow at rest for
  `|t| ≤ 3/8`.
* `NavierStokesR3.theorem_1_1`: Theorem 1.1. `NavierStokesR3.theorem_1_1_with_dissipation` adds
  the energy and dissipation bounds of Lemma 10.4, and
  `NavierStokesR3.H3Comparison.theorem_1_1_with_maximalH3` shows that the flow is a maximal
  strong `H³` solution with lifespan exactly one.
* `NavierStokes.PeriodicPaper.periodic_corollary`: Corollary 10.6 on the torus `ℝ³/ℤ³`.
* `NavierStokes.MaximalLifespan.candidate_is_maximal` and
  `NavierStokes.MaximalLifespan.maximal_lifespan_eq_one`: at viscosity one, every field with
  `NavierStokes.ProblemStatement.CandidateProperties`, such as the periodic model of the
  construction, has maximal classical lifespan one.
* `NavierStokes.LocalPaper.local_theorem`: Theorem 3.1, the local field.
  `NavierStokes.LocalAngularGrowth.selected_candidate_one_with_angular_growth` gives one
  whole-space candidate at viscosity one with the properties of Theorem 1.1 and the angular growth
  (3.6) of Theorem 3.1.
* `NavierStokes.Comparator.navier_stokes_breakdown_R3` and
  `NavierStokes.Comparator.navier_stokes_breakdown_periodic`: alternatives (C) and (D) of the Clay
  problem statement, as stated in `ComparatorChallenges/NavierStokes.lean`.

## Layout

The directories follow the steps of the proof (§3 of the paper), in the paper's order. Each step
directory has a sibling module of the same name that states the step's main result and describes
its subdirectories; `Periodic` has `NavierStokes.Periodic.Paper.Theorem` instead.

* `Outline`: the proof told step by step, and Theorem 1.1 assembled from the steps.
* `Profiles` (§4 and Appendices A–C, Theorem 4.6): the leading profile, joined from an outer and
  an inner profile, with its stress in the admissible cone on the active annulus.
* `Base` (§5, Proposition 5.5): the base flow, the profile corrected to every order near the
  axis and summed with cutoffs.
* `Torus` (§6, Lemma 6.1): the dyadic charts, slow cutoffs and rectangles, the common torus that
  separates overlapping labels, and the harmonic coefficient operators.
* `Waves` (§7, Proposition 7.5): the phases, the pulse equation, and the waves whose averaged
  products produce the leading stress.
* `Mean` (§8, Lemma 8.7): the compactly supported mean corrections, the pressure reconstruction
  and the five-row repair of the moment constraints.
* `Iteration` (§9, Proposition 9.9): the correction cycle in general form, its uniform and
  diagonal estimates, the endpoint extensions and the assembly of the local field.
* `Actual` (§9.3, Propositions 9.5 and 9.6): the correction cycle run with the selected
  parameters and the concrete waves and mean corrections, and the selected local field.
* `Local` (§3, Theorem 3.1): the local theorem, with all its conclusions for one choice of
  fields.
* `R3` (§10.1–§10.4): the localized fields, the force with compact support in positive time, the
  energy bounds, the exclusion of a global solution (Lemma 10.5) and the viscosity rescaling
  (10.22).
* `Periodic` (§10.5, Corollary 10.6): the construction periodized to the torus.

Background and transfer:

* `Analysis`: smooth extensions, flat primitives, parameter dependence, moment repair, periodic
  integration, Volterra estimates, and the tangent projection of (7.6) with the existence on
  finite intervals used for Proposition 7.2.
* `ProblemStatement`: the space-time types, the differential operators and the properties
  `NavierStokes.ProblemStatement.CandidateProperties` of a periodic flow at viscosity one that
  blows up at time one.
* `Comparator`: the transfer to the reference statements. `NavierStokes.Comparator.Solution`
  proves the final whole-space and periodic results from the problem statements of
  `NavierStokes.Comparator.Definitions`; the reference statements are in
  `ComparatorChallenges/NavierStokes.lean`.

`NavierStokes.Nonuniqueness` and its submodules, the nonuniqueness theorem of Hou, Wang and Yang,
form the separate library `NavierStokesNonuniqueness`.

## The original steps

Two steps are proved differently from the paper. The tilt of the loop of Lemma C.1 is built from
the Poisson kernel instead of an exponential whose variance is solved for
(`NavierStokes.Analysis.Smooth.Families.Loop`, `NavierStokes.Profiles.Cone.TrueLoop`). The charts
of a correction state are compared in the mean velocity, the mean pressure and the velocity
oscillation only (`NavierStokes.PhysicalResidualNaturality.StateOn`), and the run invariant of
`NavierStokes.Actual` is proved from that. The proofs they replaced are the library
`NavierStokesOriginal` in `NavierStokes/Original/`, which is not a default target. Its theorems
`NavierStokes.Original.family_joint_contDiffOn` and `NavierStokes.Original.state_runInvariant` have
the text, after the theorem name, of `NavierStokes.TrueConeLoop.family_joint_contDiffOn` and
`NavierStokes.SelectedCyclePreservation.state_runInvariant` and are the original statements: the
first is about the exponential `NavierStokes.TrueConeLoop.seedTilt` of the original proof, the
second about its `NavierStokes.PhysicalResidualNaturality.StateOn`, which compares seven fields.
The original chart comparison also proves that the oscillatory pressure, the excluded errors and
the axis alias of a state agree between the charts, up to their scales, for a general recurrence
(`NavierStokes.CycleStateCoherence.iterate_state_axis` in
`NavierStokes/Original/Iteration/Cycle/State/Coherence.lean`); the default proof does not.
The modules of `NavierStokesOriginal` keep their declaration names, so they cannot be imported
together with the default modules of the same paths, and `NavierStokes.Original.Actual` cannot be
imported together with the original modules of the tilt, because it imports the default ones.

## Implementation notes

Besides the conclusions of Theorem 1.1, the theorem records that the flow is at rest for
`|t| ≤ 3/8`. We also prove Theorem 3.1 of the paper, the properties of the local field
(`NavierStokes.LocalPaper.local_theorem`, in `NavierStokes.Local`), but the proof of Theorem 1.1
does not go through it: it uses the construction directly. `NavierStokes.R3.Theorem` derives
`NavierStokesR3.theorem_1_1` from `NavierStokesR3.theorem_1_1_with_initial_rest`, and
`NavierStokes.Periodic.Paper.Theorem` derives Corollary 10.6
(`NavierStokes.PeriodicPaper.periodic_corollary`) from it by periodizing the construction to the
torus `ℝ³/ℤ³`. The background results are in `NavierStokes/Analysis`, and
`NavierStokes.Comparator.Solution` derives the statements of
`ComparatorChallenges/NavierStokes.lean`, alternatives (C) and (D) of the Clay problem statement,
from the same steps.

We prove the periodic uniqueness `NavierStokes.PeriodicUniqueness.classical_uniqueness_on_Icc` by
applying LeanPDE's `PDE.Analysis.Evolution.eq_zero_on_Icc_of_deriv_le_mul` to the energy of the
difference of two solutions, after proving its energy inequality and its continuous endpoint
traces. Routine calculations use SymLean. Its `cas` tactic proves derivatives and integrals of
explicit expressions, such as `NavierStokes.FlatKernelBounds.hasDerivAt_coordinate`,
`NavierStokes.TailEnergyBounds.integral_shift_exp` and the exact pulse energy integral
`NavierStokes.RadialSchedule.pulse_negative_energy_integral`, and its `cega` tactic certifies the
rational lower bound `Core.CertifiedBounds.pulse_energy_debt_lower` for that integral.
`Core/Numerics/CertifiedBounds.lean` also certifies the pulse integrals and the exterior
exponential with `cega`, and the chart ratio with FloatLib's `interval` tactic.

Paths name the subject and namespaces the mathematical object, so
`NavierStokes.Profiles.Radial.Schedule` proves lemmas in the namespace
`NavierStokes.RadialSchedule`. `Core` holds general lemmas used by the Navier–Stokes and Euler
proofs: quadratic-root lemmas, derivative and integral formulas, the curl, positive intervals,
operations on continuous functions, and the certified constants of
`Core/Numerics/CertifiedBounds.lean`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1, Section 2 for the physical description, Section 3 for the outline of the proof,
  and Sections 4 to 10 and Appendices A to C for the steps.
* C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation*, Clay Mathematics
  Institute, [PDF](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
  Statements (C) and (D), breakdown on `ℝ³` and on `ℝ³/ℤ³`, which Theorem 1.1 and Corollary 10.6 of
  OpenAI's paper establish.
* S. Daneri and L. Székelyhidi Jr., *Non-uniqueness and h-principle for Hölder-continuous weak
  solutions of the Euler equations*, Arch. Ration. Mech. Anal. 224 (2017), no. 2, 471–514,
  [doi:10.1007/s00205-017-1081-8](https://doi.org/10.1007/s00205-017-1081-8);
  [arXiv:1603.09714v3](https://arxiv.org/abs/1603.09714v3).
  Wild initial data for the Euler equations, built from stationary perturbation profiles that
  recover arbitrary Reynolds stresses; Section 1.1 of OpenAI's paper cites it for the use of
  oscillations to realize a prescribed stress.
* D. Córdoba and L. Martínez-Zoroa, *Blow-up for the incompressible 3D-Euler equations with uniform
  C^{1,1/2-ε} ∩ L² force*, [arXiv:2309.08495v1](https://arxiv.org/abs/2309.08495v1).
  Finite-time singularities of the forced Euler equations through successive amplification of
  increasingly concentrated vortex layers (Section 1.1 of OpenAI's paper).
-/

noncomputable section

namespace NavierStokesR3

open ProblemStatement ViscosityScaling

/-- Theorem 1.1 together with the initial time interval on which the constructed flow is
at rest. The viscosity-one fields of Proposition 10.1 are rescaled to viscosity `ν` by (10.22),
and Lemma 10.5 at viscosity one excludes a global solution of bounded energy. -/
theorem theorem_1_1_with_initial_rest (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties ν u p f K ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      ∀ t : ℝ, |t| ≤ 3 / 8 → ∀ x : ℝ^3,
        u (t, x) = 0 ∧ p (t, x) = 0 := by
  -- Step 1 (§4 to §10.3): the flow at viscosity one, at rest for `|t| ≤ 3/8`.
  obtain ⟨u, p, f, K, hc, hrest⟩ := SelectedCandidate.selected_candidate_one_with_initial_rest
  -- Step 2 ((10.22)): the rescaled flow has the properties of Theorem 1.1 at viscosity `ν`.
  have hcν : CandidateProperties ν (scaledVelocity ν u) (scaledPressure ν p)
      (scaledVelocity ν f) ((fun x : ℝ^3 ↦ Real.sqrt ν • x) '' K) :=
    candidate_at_viscosity hc hν
  -- Step 3 (Lemma 10.5): a global solution at viscosity `ν`, rescaled to viscosity one, would be
  -- a global solution for the flow of step 1.
  have hno : ¬ Nonempty (GlobalFiniteEnergySolution ν (scaledVelocity ν f)) :=
    fun ⟨v⟩ ↦ hc.no_global_solution_one ⟨normalizedGlobalSolution hν v⟩
  -- Step 4: the rescaled fields at time `t` are multiples of the fields of step 1 at time `t`.
  refine ⟨_, _, _, _, hcν, hno, fun t ht x ↦ ?_⟩
  simp only [scaledVelocity, scaledPressure, rescale, (hrest t ht _).1, (hrest t ht _).2,
    smul_zero, and_self]

end NavierStokesR3
