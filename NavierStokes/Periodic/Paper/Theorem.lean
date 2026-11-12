/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Periodic.Paper.ScalingSupport
import NavierStokes.Periodic.Periodize.Parabolic
import NavierStokes.R3.Theorem
import NavierStokes.Periodic.Periodize.PDE
import NavierStokes.Periodic.Viscosity.Uniqueness
import NavierStokes.Iteration.Candidate.MaximalLifespan

-- OpenAI's sources state no copyright holder (see NOTICE), so the header above has no copyright
-- line in Mathlib's form.
set_option linter.style.header false

/-!
# Corollary 10.6: blowup on the torus

Corollary 10.6 carries Theorem 1.1 to the torus `T³ = ℝ³/ℤ³`. For every viscosity `ν > 0` it
gives a smooth force on `T³ × [0, ∞)` with compact support in time for which the solution with
zero initial velocity is smooth on `[0, 1)` and has `lim sup ‖U(t)‖_{L^∞} = ∞` as `t ↑ 1`. Before
time one its velocity and pressure have support in a fixed compact subset of the interior of
`Q₀ = (-1/2, 1/2)³`, and no global smooth periodic solution has the same datum and force. We
prove it as `NavierStokes.PeriodicPaper.periodic_corollary`, whose statement is
`NavierStokes.PeriodicPaper.breakdownStatement`, from the whole-space flow of
`NavierStokesR3.theorem_1_1_with_initial_rest`.

## How it works

We compress the whole-space flow at viscosity `ν` by a factor `λ > 1`: space shrinks by `λ`, time
runs `λ²` times faster with the singular time kept at one, and the velocity, pressure and force
gain the factors `λ`, `λ²` and `λ³`. Every term of the equation then gains `λ³`, so the viscosity
is still `ν`. We extend the velocity and pressure by zero before the new initial time, where the
force already vanishes; they stay smooth because the flow is at rest for a while after its start.
For large `λ` all supports lie in the cube `|xᵢ| ≤ 1/4`, so distinct integer translates have
disjoint supports with a gap between them, and near every point the lattice sum agrees with a
single translate. Derivatives, including those in the nonlinear term, therefore pass to the sums,
which give a periodic velocity, a periodic pressure and a smooth periodic force with compact
support in time. Near the singular point only the zeroth translate is nonzero, so the speed stays
unbounded. Two smooth periodic solutions with the same force and datum agree on every `[0, T]`
with `T < 1` by the energy of their difference and Gronwall's inequality, since periodic
integration removes the transport and pressure terms. A global smooth solution would therefore
agree with the flow before time one, which is impossible because it is bounded up to time one.

## Main definitions

* `NavierStokes.PeriodicPaper.CandidateProperties`: the properties of the periodic flow of
  Corollary 10.6 at viscosity `ν`, with a compact set `K` in `Q₀` that contains the supports on
  the closed cube before time one.
* `NavierStokes.PeriodicPaper.GlobalSmoothSolution`: a global smooth periodic solution with a
  given force and zero datum.
* `NavierStokes.PeriodicPaper.breakdownStatement`: Corollary 10.6 for every `ν > 0`.

## Main results

* `NavierStokes.PeriodicPaper.periodic_corollary`: Corollary 10.6.
* `NavierStokes.PeriodicPaper.of_compact_candidate`: the lattice sum of a whole-space flow with
  the properties of Theorem 1.1, its set `K` in `Q₀` and its supports in the cube `|xᵢ| ≤ 1/4`,
  set to zero from time one on, has the properties of Corollary 10.6 with the same `K`.
* `NavierStokes.PeriodicPaper.CandidateProperties.no_global_solution`: at positive viscosity a
  flow with these properties excludes every global smooth periodic solution with the same force.
* `NavierStokes.PeriodicPaper.exists_compression_scale`: one factor `λ > 1` puts `λ⁻¹ K` in `Q₀`
  and the supports of the compressed velocity, pressure and force in the cube `|xᵢ| ≤ 1/4`.
* `NavierStokesR3.ParabolicScaling.compressedCandidate`: the compressed flow has the properties of
  Theorem 1.1 at the same viscosity, with support in `λ⁻¹ K`.
* `NavierStokes.PeriodicViscosityUniqueness.classical_uniqueness_on_Icc`: two smooth periodic
  solutions with the same force and datum agree on a closed time interval, at every viscosity.
* `NavierStokes.ComparatorBridge.option_D_of_paper_candidate`: the corollary gives
  alternative (D) of the Clay problem in the form checked by the Comparator.

## Layout

* `Paper`: the statement and its proof, the fundamental cube and the support clauses on it, the
  support bounds for the compressed fields with the choice of `λ`, and alternative (D) in the form
  checked by the Comparator.
* `Periodize`: the compression with the singular time fixed at one, the lattice sum and its
  equation, and the nearest lattice point, which puts every point in a translate of the closed
  cube.
* `Solution`: a solution of the Comparator's periodic problem read as a global smooth periodic
  solution.
* `Viscosity`: uniqueness of smooth periodic solutions at every viscosity, by a change of time and
  amplitude to viscosity one, and the exclusion of a global solution.

## Implementation notes

A field on the torus is a lift to `ℝ³` with unit periods in the coordinate directions. A nonzero
periodic lift never has compact support in `ℝ³`, so the support clauses intersect the topological
support with the closed cube `[-1/2, 1/2]³`, and `K` lies in the open cube `Q₀`. The force is
smooth on all of spacetime, periodic for `t ≥ 0`, zero for `t ≤ 0` and zero after a fixed time,
which gives the decay estimates that alternative (D) asks of it. The blowup clause
`NavierStokes.ProblemStatement.SpeedUnboundedAtOne` asks for points where the speed exceeds any
bound at times arbitrarily close to one, which for continuous fields says
`lim sup ‖U(t)‖_{L^∞} = ∞`.

The compression reads the whole-space fields at time `λ²(t - 1) + 1`
(`NavierStokesR3.ParabolicScaling.clock`), which is the paper's `λ²(t - t₀)` with
`t₀ = 1 - λ⁻²`; in Lean we write `l` for `λ`. The properties of the whole-space flow say nothing
after time one, so before summing we set the velocity and pressure to zero from time one on
(`NavierStokes.PeriodicPaper.beforeOne`); the support bounds then hold at all times and the
lattice sums are locally finite.

The exclusion in Theorem 1.1 concerns competitors of finite energy on `ℝ³`, so the proof discards
it and excludes a periodic competitor directly
(`NavierStokes.PeriodicPaper.CandidateProperties.no_global_solution`); the periodic competitor
needs no energy bound. Periodic classical uniqueness
(`NavierStokes.PeriodicViscosityUniqueness.classical_uniqueness_on_Icc`) identifies the competitor
with the candidate on every compact interval before time one, so its velocity would extend the
candidate's continuously to time one, against the unbounded speed. The uniqueness is the energy
argument at viscosity one (`NavierStokes.PeriodicUniqueness.classical_uniqueness_on_Icc`), carried
to every viscosity by a change of time and amplitude.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 10.5: Corollary 10.6, with its proof.
* C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation*, Clay Mathematics
  Institute, [PDF](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
  Statement (D), with the periodic pressure of its errata, which Corollary 10.6 of OpenAI's paper
  gives.
-/

noncomputable section

namespace NavierStokes.PeriodicPaper

open ProblemStatement PeriodicLocalization Set
open scoped ContDiff

/-- The assertions of Corollary 10.6 about the velocity, pressure and force before the
singular time one. -/
structure CandidateProperties (ν : ℝ) (u : VelocityField) (p : PressureField)
    (f : VelocityField) (K : Set ℝ^3) : Prop where
  /-- The candidate velocity is smooth before the singular time. -/
  velocity_smooth : ContDiffOn ℝ ∞ u preSingularDomain
  /-- The candidate pressure is smooth before the singular time. -/
  pressure_smooth : ContDiffOn ℝ ∞ p preSingularDomain
  /-- The forcing is smooth on all space-time. -/
  force_smooth : ContDiff ℝ ∞ f
  /-- The candidate velocity has unit spatial periods for `0 ≤ t < 1`. -/
  velocity_periodic : UnitSpatialPeriodsOn (Ico 0 1) u
  /-- The candidate pressure has unit spatial periods for `0 ≤ t < 1`. -/
  pressure_periodic : UnitSpatialPeriodsOn (Ico 0 1) p
  /-- The force has unit spatial periods for every nonnegative time. -/
  force_periodic : UnitSpatialPeriodsOn (Ici 0) f
  /-- The common support set inside the fundamental cube is compact. -/
  support_compact : IsCompact K
  /-- The common support set lies inside the fundamental cube interior. -/
  support_interior : K ⊆ fundamentalInterior
  /-- The candidate velocity support in the fundamental cube lies in `K`. -/
  velocity_support : ∀ t ∈ Ico (0 : ℝ) 1,
    tsupport (fun x : ℝ^3 ↦ u (t, x)) ∩ fundamentalCube ⊆ K
  /-- The candidate pressure support in the fundamental cube lies in `K`. -/
  pressure_support : ∀ t ∈ Ico (0 : ℝ) 1,
    tsupport (fun x : ℝ^3 ↦ p (t, x)) ∩ fundamentalCube ⊆ K
  /-- The candidate starts from rest. -/
  zero_initial_velocity : ∀ x : ℝ^3, u (0, x) = 0
  /-- The forcing has compact support in future time. -/
  force_time_support : CompactFutureTimeSupport f
  /-- The forcing vanishes at every nonpositive time. -/
  force_zero_nonpos : ∀ t ≤ (0 : ℝ), ∀ x : ℝ^3, f (t, x) = 0
  /-- The candidate velocity is divergence-free for `0 ≤ t < 1`. -/
  divergence_free : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3,
    spatialDivergence u t x = 0
  /-- The forced Navier–Stokes equation holds for `0 < t < 1`. -/
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ^3,
    NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t, x)
  /-- The candidate speed is unbounded as time approaches one. -/
  speed_unbounded : SpeedUnboundedAtOne u

/-- A global smooth periodic solution with the prescribed force and zero initial datum. -/
structure GlobalSmoothSolution (ν : ℝ) (f : VelocityField) where
  /-- The velocity field. -/
  velocity : VelocityField
  /-- The pressure field. -/
  pressure : PressureField
  /-- The competing velocity is smooth on the nonnegative-time domain. -/
  velocity_smooth : ContDiffOn ℝ ∞ velocity futureDomain
  /-- The competing pressure is smooth on the nonnegative-time domain. -/
  pressure_smooth : ContDiffOn ℝ ∞ pressure futureDomain
  /-- The competing velocity has unit spatial periods at nonnegative times. -/
  velocity_periodic : UnitSpatialPeriodsOn (Ici 0) velocity
  /-- The competing pressure has unit spatial periods at nonnegative times. -/
  pressure_periodic : UnitSpatialPeriodsOn (Ici 0) pressure
  /-- The competing solution starts from rest. -/
  zero_initial_velocity : ∀ x : ℝ^3, velocity (0, x) = 0
  /-- The competing velocity is divergence-free at every nonnegative time. -/
  divergence_free : ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ^3,
    spatialDivergence velocity t x = 0
  /-- The competing solution obeys the forced equation at every positive time. -/
  navier_stokes : ∀ t ∈ Ioi (0 : ℝ), ∀ x : ℝ^3,
    NavierStokesR3.ProblemStatement.navierStokesResidual ν velocity pressure t x = f (t, x)

/-- If `ν > 0`, a periodic candidate excludes every global smooth periodic solution with the
same viscosity, force and zero initial datum: periodic classical uniqueness identifies the two
velocities on `[0, t]` for every `t < 1`, so the global velocity would extend the candidate's
continuously to time one, against its unbounded speed. No kinetic-energy bound is assumed on the
global solution. -/
theorem CandidateProperties.no_global_solution {ν : ℝ} {u f : VelocityField}
    {p : PressureField} {K : Set ℝ^3} (h : CandidateProperties ν u p f K)
    (hν : 0 < ν) : ¬ Nonempty (GlobalSmoothSolution ν f) := by
  rintro ⟨v⟩
  apply MaximalLifespan.unbounded_excludes_continuous_extension h.speed_unbounded
    (v.velocity_smooth.continuousOn.mono (fun z hz ↦ ⟨hz.1.1, hz.2⟩))
  · intro t ht x i
    exact v.velocity_periodic t ht.1 x i
  · intro t ht x
    have hsubu : PeriodicUniqueness.slab 0 t ⊆ preSingularDomain := by
      intro z hz
      exact ⟨⟨hz.1.1, hz.1.2.trans_lt ht.2⟩, hz.2⟩
    have hsubv : PeriodicUniqueness.slab 0 t ⊆ futureDomain := by
      intro z hz
      exact ⟨hz.1.1, hz.2⟩
    have hagree : ∀ r ∈ Icc (0 : ℝ) t, ∀ y : ℝ^3, u (r, y) = v.velocity (r, y) := by
      apply PeriodicViscosityUniqueness.classical_uniqueness_on_Icc hν
        (h.velocity_smooth.mono hsubu) (v.velocity_smooth.mono hsubv)
        (h.pressure_smooth.mono hsubu) (v.pressure_smooth.mono hsubv)
      · intro r hr y i
        exact h.velocity_periodic r ⟨hr.1, hr.2.trans_lt ht.2⟩ y i
      · intro r hr y i
        exact v.velocity_periodic r hr.1 y i
      · intro r hr y i
        exact h.pressure_periodic r ⟨hr.1, hr.2.trans_lt ht.2⟩ y i
      · intro r hr y i
        exact v.pressure_periodic r hr.1 y i
      · intro r hr y
        exact h.divergence_free r ⟨hr.1.le, hr.2.trans ht.2⟩ y
      · intro r hr y
        exact v.divergence_free r hr.1.le y
      · intro r hr y
        exact h.navier_stokes r ⟨hr.1, hr.2.trans ht.2⟩ y
      · intro r hr y
        exact v.navier_stokes r hr.1 y
      · intro y
        exact (h.zero_initial_velocity y).trans (v.zero_initial_velocity y).symm
    exact hagree t ⟨ht.1, le_rfl⟩ x

/-- Periodize a compact whole-space candidate after its supports have been
compressed into the central quarter cube. The arbitrary post-one extensions
are discarded before forming the lattice sum. -/
theorem of_compact_candidate {ν : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set ℝ^3} (h : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K)
    (hK : K ⊆ fundamentalInterior)
    (hu : ∀ t < (1 : ℝ), ∀ x : ℝ^3, u (t, x) ≠ 0 → ∀ i, |x i| ≤ 1 / 4)
    (hp : ∀ t < (1 : ℝ), ∀ x : ℝ^3, p (t, x) ≠ 0 → ∀ i, |x i| ≤ 1 / 4)
    (hf : SupportedInCube (1 / 4) f) :
    CandidateProperties ν (periodize (beforeOne u)) (periodize (beforeOne p))
      (periodize f) K := by
  have hsu := beforeOne_supported hu
  have hsp := beforeOne_supported hp
  have hr : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  refine {
    velocity_smooth := contDiffOn_periodize hsu (beforeOne_smooth h.velocity_smooth)
    pressure_smooth := contDiffOn_periodize hsp (beforeOne_smooth h.pressure_smooth)
    force_smooth := contDiff_periodize hf h.force_smooth
    velocity_periodic := unitSpatialPeriodsOn_periodize _ _
    pressure_periodic := unitSpatialPeriodsOn_periodize _ _
    force_periodic := unitSpatialPeriodsOn_periodize _ _
    support_compact := h.support_compact
    support_interior := hK
    velocity_support := ?_
    pressure_support := ?_
    zero_initial_velocity := ?_
    force_time_support := compactFutureTimeSupport_periodize
      (compactFutureTimeSupport_of_hasCompactSupport h.force_support.1)
    force_zero_nonpos := ?_
    divergence_free := ?_
    navier_stokes := ?_
    speed_unbounded := speedUnbounded_periodize hsu hr
      (speedUnbounded_beforeOne h.speed_unbounded)
  }
  · intro t ht
    apply periodize_tsupport_on_fundamentalCube hsu hr
    simpa only [beforeOne, ht.2, ite_eq_left] using h.velocity_support t ht
  · intro t ht
    apply periodize_tsupport_on_fundamentalCube hsp hr
    simpa only [beforeOne, ht.2, ite_eq_left] using h.pressure_support t ht
  · intro x
    apply periodize_eq_zero_of_timeSlice
    intro y
    rw [beforeOne_eq u (by norm_num : (0 : ℝ) < 1)]
    exact h.zero_initial_velocity y
  · intro t ht x
    exact periodize_eq_zero_of_timeSlice (h.force_support.eq_zero_of_nonpos ht) x
  · apply divergence_free_periodize hsu hr
    intro t ht x
    rw [ResidualRegularity.spatialDivergence_congr (beforeOne_eventuallyEq u (z := (t, x)) ht.2)]
    exact h.divergence_free t ht x
  · apply navier_stokes_periodize hsu hsp hf hr
    intro t ht x
    rw [residual_viscosity_congr ν (beforeOne_eventuallyEq u (z := (t, x)) ht.2)
      (beforeOne_eventuallyEq p (z := (t, x)) ht.2)]
    exact h.navier_stokes t ht x

/-- The full quantified periodic corollary, including support in the interior
of the fundamental cube and absence of a global smooth periodic solution. -/
def breakdownStatement : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ u : VelocityField, ∃ p : PressureField,
    ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties ν u p f K ∧ ¬ Nonempty (GlobalSmoothSolution ν f)

/-- Corollary 10.6 at every positive viscosity, proved by compressing the whole-space flow of
Theorem 1.1 with singular time kept at one and summing its integer translates. -/
theorem periodic_corollary : breakdownStatement := by
  intro ν hν
  obtain ⟨u, p, f, K, hc, _, hrest⟩ :=
    NavierStokesR3.theorem_1_1_with_initial_rest ν hν
  obtain ⟨l, hl, hK, hu, hp, hf⟩ := exists_compression_scale hc
  have hcompressed := NavierStokesR3.ParabolicScaling.compressedCandidate hc hrest hl
  have hperiodic := of_compact_candidate hcompressed hK hu hp hf
  exact ⟨_, _, _, _, hperiodic, hperiodic.no_global_solution hν⟩

end NavierStokes.PeriodicPaper
