/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Candidate.Compact
import NavierStokes.Actual.Iteration.Candidate.Assembly
import NavierStokes.R3.Energy.Compact
import NavierStokes.R3.Candidate.PositiveTimeForce

/-!
# §10.1–§10.4: compact forcing and whole-space breakdown

Sections 10.1–10.4 turn the local field of Theorem 3.1 into the flow of Theorem 1.1 on `ℝ³`.
Proposition 10.1 cuts the field off to a fixed compact set and gives it zero datum, Lemmas 10.2
and 10.3 extend its residual to a smooth force with compact support in positive time, Lemma 10.4
bounds its energy, and Lemma 10.5 shows that a smooth solution of bounded energy with the same
force and zero datum agrees with it before time one. At viscosity one,
`NavierStokesR3.SelectedCandidate.selected_candidate_one_with_initial_rest` gives a flow with all
the properties in `NavierStokesR3.ProblemStatement.CandidateProperties`, at rest for `|t| ≤ 3/8`.
`NavierStokes.Outline` rescales this flow to every viscosity `ν > 0` by (10.22)
(`NavierStokesR3.ViscosityScaling.candidate_at_viscosity`), rescales a competitor back to
viscosity one, and excludes it there by Lemma 10.5 and the unbounded speed
(`NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution_one`).

## How it works

We multiply the vector potential, the azimuthal coefficient and the pressure by a spatial and a
temporal cutoff, both equal to one near the singular point and supported in the local domain, and
take the curl after cutting, so the velocity is divergence-free, starts from rest and keeps the
growth (3.6). We build the force on the periodization of the cut fields: every derivative of its
residual has a limit at time one, and we continue the residual past time one by these limits. A
spatial cutoff of this force has compact support in space, and the equation passes to the compact
fields, which agree with the periodic ones near every point of a cube around their support. A
second time cutoff, equal to one on `[3/8, 1]` and zero near `t = 0`, puts the support of the
force in positive time without changing the equation, since the flow is at rest before
`t = 3/8`. Testing the equation against the velocity bounds the energy before time one. For a
competitor of bounded energy we recover the gradient of the pressure difference through double
Riesz transforms of the velocity products, bound the pressure flux through a cutoff of radius
`R` by a Sobolev and a commutator estimate, close the cut-off difference energy by Gronwall's
inequality and let `R → ∞`. The competitor then agrees with the flow before time one and so is
unbounded near the singular point, which is impossible for a field smooth up to time one. In the
classical `H³` class the same difference energy gives uniqueness, and the embedding of `H³` into
bounded functions excludes a continuation through time one.

## Main definitions

* `NavierStokesR3.ProblemStatement.CandidateProperties`: the properties of the flow of
  Theorem 1.1 at viscosity `ν`: one compact set `K` contains the spatial supports of the velocity
  and the pressure for `0 ≤ t < 1`, and the force is smooth with compact spacetime support in
  `t > 0`.
* `NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution`: a competitor, a global smooth
  solution with the same force, zero datum and bounded kinetic energy.
* `NavierStokes.R3CompactCandidate.compactForce`: the force of the periodic model times a
  spatial cutoff equal to one on the support cylinder.
* `NavierStokesR3.PositiveTimeForce.force`: a force times the time cutoff
  `NavierStokesR3.PositiveTimeForce.timeCutoff`.
* `NavierStokesR3.ViscosityScaling.rescale`: the change of amplitude and spatial scale in
  (10.22).

## Main results

* `NavierStokesR3.SelectedCandidate.selected_candidate_one_with_initial_rest`: Proposition 10.1
  and Lemma 10.3 at viscosity one, with bounded energy and the flow at rest for `|t| ≤ 3/8`.
* `NavierStokes.R3CompactCandidate.of_localized_fields`: the compact fields of Proposition 10.1
  inherit the equation, the zero datum, the zero divergence and the unbounded speed from the
  periodic model.
* `NavierStokesR3.CompactEnergy.candidate_energy_estimates`: Lemma 10.4, the bound (10.13) with
  finite dissipation, for every flow with these properties.
* `NavierStokesR3.WholeSpaceUniqueness.candidate_unique_on_Icc`: Lemma 10.5.
* `NavierStokesR3.WholeSpaceUniqueness.candidate_global_agrees_before_one`: a competitor agrees
  with the flow on `[0, 1)`.
* `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution_one`: at viscosity one
  no competitor exists.
* `NavierStokesR3.ViscosityScaling.candidate_at_viscosity`: the rescaled flow (10.22) has the same
  properties at viscosity `ν > 0`, with support in `√ν K`.
* `NavierStokesR3.H3Comparison.theorem_1_1_with_maximalH3`: Theorem 1.1 with the flow a maximal
  strong `H³` solution of lifespan one.

## Layout

* `Candidate`: the compact fields of Proposition 10.1 from the periodic model, the cutoffs of the
  force in space and in positive time (Lemma 10.3), the decay conditions (5) of the Clay problem
  statement for a force of compact support, and the exclusion of a competitor in the proof of
  Theorem 1.1.
* `Comparison` (Lemma 10.5): the cutoffs `χ_R`, the energy bounds for the difference, Gronwall's
  inequality with an additive error, and the closing of the difference energy estimate.
* `Energy` (Lemma 10.4, and Lemma 10.5 through `Localized`): the energy identity (10.14) for
  compactly supported fields, the sharp bound (10.13) with finite dissipation, and the cut-off
  difference energy with its transport, Laplacian and flux terms and the limit `R → ∞`.
* `Fourier` (Lemma 10.5): Fourier tests and Parseval on Schwartz functions, harmonic functionals
  bounded in a Fourier Sobolev norm, and the weak uniqueness used in the pressure recovery.
* `H3` (§10.4): the classical `H³` class, the embedding into bounded functions, uniqueness of
  strong solutions by the difference energy, and the maximal lifespan.
* `HeatKernel` (Lemma 10.5): the heat kernel and the commutator of (10.18) written through it,
  with its paired bound.
* `Integration` (Lemma 10.5, and Lemma 10.4): time derivatives of integrals with compact spatial
  support, pointwise recovery from compact time tests, and weak time continuity.
* `Pressure` (Lemma 10.5): the pressure recovery (10.16), the commutator kernel bounds and the
  pressure flux (10.18)–(10.19).
* `Riesz` (Lemma 10.5): the double Riesz transform on Schwartz tests, its `L²` bound and its heat
  representation.
* `Scaling`: the viscosity rescaling (10.22), and the parabolic compression of Corollary 10.6.
* `Sobolev` (Lemma 10.5): the Sobolev inequality (10.17), its weighted form for the cutoffs, the
  interpolation inequalities of the pressure flux, and tools for `L^p` norms.
* `ProblemStatement.lean`: the whole-space assertion of Theorem 1.1,
  `NavierStokesR3.ProblemStatement.breakdownStatement`.
* `Theorem.lean`: Theorem 1.1 at every viscosity, `NavierStokesR3.theorem_1_1`, and the version
  with the energy and dissipation bounds of Lemma 10.4.

## Implementation notes

We build the flow from a spatially periodic model.
`NavierStokes.SelectedCandidateAssembly.selected_witness` gives the periodization of the cut
fields with a globally smooth force; the limits of Lemma 10.2
(`NavierStokes.JointResidualLimits.boundaryLimits_joint`) and the extension of Lemma 10.3
(`NavierStokes.CandidateFromLimits.force`) are proved for this model in `NavierStokes.Iteration`.
Since derivatives are local, the compact fields, which vanish outside the support cylinder
`K = NavierStokes.SpatialLocalization.supportCylinder` and agree with the periodic fields near
every point of a cube around it, inherit the equation. The time cutoff is one on `[3/8, 1]` and
zero outside `[1/16, 21/16]`, so the force is supported in `[1/16, 21/16]` times the dilation of
`K` by two, where the paper has `K × [0, 2]`.

The energy clause of `NavierStokesR3.ProblemStatement.CandidateProperties` comes from
`NavierStokesR3.CompactEnergy.uniform_finite_energy`, a cruder bound from the energy inequality
and an integrating factor, which is all that Theorem 1.1 needs. The sharp bound (10.13) is
`NavierStokesR3.CompactEnergy.candidate_energy_estimates`, and
`NavierStokesR3.theorem_1_1_with_dissipation` adds it to Theorem 1.1.

Lemma 10.5 is a case of `NavierStokesR3.WholeSpaceUniqueness.classical_uniqueness_on_Icc`, which
compares a smooth solution of fixed compact support with a smooth solution of bounded energy with
the same residual and datum. The competitor and its pressure are only smooth, with a uniform
energy bound for the competitor; there is no growth, decay or support condition. The pressure
step is `NavierStokesR3.PressureRecovery.gradient_recovery`, and the flux bound (10.19) is
`NavierStokesR3.PressureFlux.exists_uniform_pressure_flux_bound`. The paper bounds the first sum
of (10.18) in `L^{3/2}` by the `L^p` boundedness of Riesz transforms; we move the double
Riesz transform onto the test function, bound it in `L⁶` by the Sobolev inequality and the `L²`
bound on Schwartz functions (`NavierStokesR3.RieszTestOperators.lpNorm_six_rieszTest_le`), and
pair it with the cut tensor in `L^{6/5}`. We write the commutator through the heat kernel
(`NavierStokesR3.Comparison.riesz_commutator_eq_heatKernel`) and bound its kernel by the radial
majorant `K_R` of the paper in `L^{4/3}`.

`NavierStokesR3.H3Comparison.theorem_1_1_with_maximalH3` adds the maximal lifespan of §10.4: in
the strong `H³` class the flow is unique and has no continuation through time one, so its
admissible lifespans are exactly `(0, 1]`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Sections 10.1 to 10.4: Proposition 10.1, Lemmas 10.2 to 10.5
  and equations (10.13) to (10.19) and (10.22).
* C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation*, Clay Mathematics
  Institute, [PDF](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
  Statement (C), which Theorem 1.1 of OpenAI's paper gives, and the decay conditions (5), which the
  force of its Lemma 10.3 satisfies.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  Mathematical Series 30, Princeton University Press, 1970,
  [doi:10.1515/9781400883882](https://doi.org/10.1515/9781400883882).
  Riesz transforms.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokesR3.SelectedCandidate

open NavierStokes.ProblemStatement
open NavierStokes

/-- A field vanishing off the support cylinder has every time slice supported in it. -/
private theorem tsupport_subset_supportCylinder {V : Type*} [Zero V] {g : SpaceTime → V}
    (hg : ∀ t x, x ∉ SpatialLocalization.supportCylinder → g (t, x) = 0) (t : ℝ) :
    tsupport (fun x : ℝ^3 ↦ g (t, x)) ⊆ SpatialLocalization.supportCylinder :=
  closure_minimal (fun x hx ↦ by_contra fun h ↦ hx (hg t x h))
    SpatialLocalization.isClosed_supportCylinder

/-- The compact fields of Proposition 10.1 at viscosity one, with the spatially cut force
multiplied by a time cutoff so that its support lies in positive time. Before `3/8` both the
residual and the force vanish, so the time cutoff does not change the equation. -/
theorem of_localized_fields {A B : VelocityField} {P : PressureField} {f : VelocityField}
    (h : NavierStokes.ProblemStatement.CandidateProperties
      (R3CompactCandidate.periodicVelocity A B) (R3CompactCandidate.periodicPressure P) f)
    (hf : ContDiff ℝ ∞ f) :
    ProblemStatement.CandidateProperties 1
      (R3CompactCandidate.velocity A B) (R3CompactCandidate.pressure P)
      (PositiveTimeForce.force (R3CompactCandidate.compactForce f))
      SpatialLocalization.supportCylinder := by
  have hc := R3CompactCandidate.of_localized_fields h
  have hF := PositiveTimeForce.force_contDiff (R3CompactCandidate.compactForce_smooth hf)
  have hsupport := PositiveTimeForce.force_compactPositiveTimeSupport
    R3CompactCandidate.outerSupport_compact fun t _ hx ↦
      R3CompactCandidate.compactForce_eq_zero f t hx
  have hu := tsupport_subset_supportCylinder (R3CompactCandidate.velocity_supported A B)
  have hNS : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ^3,
      navierStokesResidual (R3CompactCandidate.velocity A B)
        (R3CompactCandidate.pressure P) t x =
        PositiveTimeForce.force (R3CompactCandidate.compactForce f) (t, x) := by
    intro t ht x
    by_cases hearly : t < 3 / 8
    · -- Before `3/8` the time switch kills both fields on a neighborhood.
      have hn : {z : SpaceTime | |z.1| < 3 / 8} ∈ 𝓝 (t, x) :=
        (isOpen_lt continuous_fst.abs continuous_const).mem_nhds
          (show |t| < 3 / 8 by rwa [abs_of_pos ht.1])
      have hzero : navierStokesResidual (R3CompactCandidate.velocity A B)
          (R3CompactCandidate.pressure P) t x = 0 :=
        ResidualRegularity.residual_eq_zero_of_eventually_zero (z := (t, x))
          (mem_of_superset hn fun z hz ↦
            TimeLocalization.activatedVelocity_zero_early _ hz.le z.2)
          (mem_of_superset hn fun z hz ↦
            TimeLocalization.activatedPressure_zero_early _ hz.le z.2)
      rw [hzero, PositiveTimeForce.force_eq_zero ((hc.navier_stokes t ht x).symm.trans hzero)]
    · rw [PositiveTimeForce.force_eq ⟨le_of_not_gt hearly, ht.2.le⟩ x]
      exact hc.navier_stokes t ht x
  exact {
    velocity_smooth := hc.velocity_smooth
    pressure_smooth := hc.pressure_smooth
    support_compact := SpatialLocalization.isCompact_supportCylinder
    velocity_support := fun t _ ↦ hu t
    pressure_support := fun t _ ↦
      tsupport_subset_supportCylinder (R3CompactCandidate.pressure_supported P) t
    force_smooth := hF
    force_support := hsupport
    zero_initial_velocity := hc.zero_initial_velocity
    divergence_free := hc.divergence_free
    navier_stokes := fun t ht x ↦ by cas
    energy_bounded := CompactEnergy.uniform_finite_energy
      SpatialLocalization.isCompact_supportCylinder hc.velocity_smooth hc.pressure_smooth
      (fun t _ ↦ hu t) hF hsupport.1 hc.zero_initial_velocity
      (fun t ht ↦ hc.divergence_free t ⟨ht.1.le, ht.2⟩) hNS
    speed_unbounded := hc.speed_unbounded }

/-- Proposition 10.1 and Lemma 10.3 at viscosity one, with the uniform energy bound of
Lemma 10.4. The flow is also at rest for `|t| ≤ 3/8`, which the periodic corollary uses to
extend a delayed rescaling by zero. -/
theorem selected_candidate_one_with_initial_rest :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      ProblemStatement.CandidateProperties 1 u p f K ∧
        ∀ t : ℝ, |t| ≤ 3 / 8 → ∀ x : ℝ^3,
          u (t, x) = 0 ∧ p (t, x) = 0 := by
  obtain ⟨_, _, _, _, _, _, hc, hf, _⟩ := SelectedCandidateAssembly.selected_witness
  exact ⟨_, _, _, _, of_localized_fields hc hf, fun t ht x ↦
    ⟨TimeLocalization.activatedVelocity_zero_early _ ht x,
      TimeLocalization.activatedPressure_zero_early _ ht x⟩⟩

end NavierStokesR3.SelectedCandidate
