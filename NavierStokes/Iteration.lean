/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Mixed.CandidateAssembly
import NavierStokes.Iteration.Candidate.Consequences

/-!
# Proposition 9.9: the correction iteration and the local field

Section 9 of the paper starts from the base flow of Proposition 5.5 and the primary waves of
(7.35), corrects them in cycles that each raise the residual orders by `1/10`, and sums the finite
corrections into the local field of Proposition 9.9, which has every property of Theorem 3.1. We
prove the cycle, its estimates and the summation in general form: the estimates on the two wave
increments of a cycle and its fixed geometry enter as hypotheses, and `NavierStokes.Actual`
supplies them for the parameters chosen in §6–§8. The summed fields then pass through the
localization of §10.1, the endpoint limits of Lemma 10.2 and the force of Lemma 10.3, which we
carry out on a spatially periodic model of the localized fields. `NavierStokes.R3` recovers the
compactly supported candidate on `ℝ³` from that model by locality, and `NavierStokes.Local` reads
Theorem 3.1 off the summed fields of the selected run.

## How it works

We keep the base flow, the primary wave amplitudes and every inverse operator fixed, and repeat
one correction cycle. A cycle solves the amplitude equations for the nonzero harmonics of the
residual, changes the wave amplitudes so that their averaged products cancel the averaged
tangential residual, applies the temporal mean inverse and then the five-equation correction of
the three integral defects, and reconstructs the pressure after each of these four steps. Since
the domain and the inverses never change, the losses of a cycle are the same at every stage: the
first state has residual orders `0.7` and `1.2`, and every cycle raises both by `1/10`. All
finite partial sums then live on one domain `0 < q < q_big`, with physical derivative bounds
whose losses in powers of `q` do not depend on the stage. The summation lemma of Section 5
multiplies the `j`-th correction by a cutoff `χ(a_j q)`, with scales `a_j` growing so fast that
the sum is smooth and its residual vanishes to every order as `q → 0`. Every correction vanishes
near the axis, so there the summed velocity is the base velocity, whose speed at the origin blows
up as `t ↑ 1`.

## Main definitions

* `NavierStokes.MixedCandidateWitness.SelectedSchedule`: the scales `a_j` of the cutoffs in
  (9.21), with smooth sums on `t < 1` and residual jets tending to zero at `(1, 0)`.
* `NavierStokes.GermCandidateAssembly.AxisZeroOn`: a field vanishes near every axis point of a
  domain.
* `NavierStokes.GermCandidateAssembly.potentialStages`: the potential series of (9.21), whose
  term zero is the base potential plus the initialization.

## Main results

* §9.1: `NavierStokes.LocalizedWaveBounds.InputBounds.remainder_class` puts the linear terms
  (9.2) in `W_{α+1/2-3κs}` (Proposition 9.1), and
  `NavierStokes.LocalizedMeanInteraction.local_mean_advects_wave` and
  `NavierStokes.LocalizedMeanInteraction.local_wave_advects_mean` bound the mean-wave products of
  Lemma 9.2.
* §9.2: the flat remainder `F[j]` of (9.3) and (9.5) in Proposition 9.3 is kept apart from the
  sources as `NavierStokes.CorrectionState.ExcludedErrors`: the base error `E_B`, the Gaussian
  cutoff errors and the alias error.
* §9.3: `NavierStokes.CorrectionStep.CycleAnalyticInvariant` is a state of Definition 9.4 at
  order `σ`, and `NavierStokes.ExponentLedger.stageParameter` is `σ_j = 1/5 + j/10`.
  `NavierStokes.CorrectionAnalyticStep.step` is Proposition 9.6: given the waves of the cycle, it
  takes the invariant at `σ ≥ 1/5` to the invariant at `σ + 1/10` for
  `NavierStokes.CorrectionStep.CycleState.step`.
* §9.4: `NavierStokes.CyclePhysicalPrefixes.velocity_prefix` identifies the partial sums `u[J]`
  of (9.15) with the velocities of the iterates `NavierStokes.CorrectionStep.CycleState.iterate`.
* §9.5: `NavierStokes.MixedCandidateAssembly.StageEstimates.exists_gapped_schedule` chooses the
  scales of Lemma 5.4 from stage estimates in the form of Lemma 9.8, above a prescribed lower
  bound and with prescribed gaps (`StageEstimates.exists_schedule` is the case without gaps),
  `NavierStokes.DiagonalResidual.residual_jetRate_of_stages` gives the flat residual (9.20), and
  `NavierStokes.MixedDiagonalExtensions.diagonal_awayExtensions_local` gives the one-sided
  extensions of Step 3. By `NavierStokes.GermCandidateAssembly.potentialSum_eq_base_germ` and
  `NavierStokes.GermCandidateAssembly.origin_eventually_base` the velocity at the origin is the
  base velocity for `t` close to `1`, so its speed blows up
  (`NavierStokes.GermCandidateAssembly.origin_blowup`).
* §10.1–§10.2: `NavierStokes.SpatialLocalization.spatialCutoff` and
  `NavierStokes.TimeLocalization.activatedVelocity` are the cutoffs of Proposition 10.1,
  `NavierStokes.JointResidualLimits.boundaryLimits_joint` gives the limits (10.6) of Lemma 10.2,
  and `NavierStokes.CandidateFromLimits.force` is the force of Lemma 10.3.
* `NavierStokes.GermCandidateAssembly.exists_gapped_witness_of_finite_stages`: Proposition 9.9
  from finite-stage data, together with the force of Lemmas 10.2 and 10.3 for the periodic model,
  for a schedule `a` with a prescribed lower bound of `a 0` and `G j (a j) ≤ a (j + 1)` for a
  prescribed gap function `G`.
* `NavierStokes.GermCandidateAssembly.exists_candidate_witness_of_finite_stages`: the same without
  the lower bound and the gaps.

For the selected parameters, `NavierStokes.SelectedCyclePreservation.state_runInvariant` gives
Propositions 9.5 and 9.6, `NavierStokes.SelectedCandidateConstruction.qbig` is the threshold of
Lemma 9.7, `NavierStokes.GluedStageEstimates.gluedStageEstimates` gives the stage estimates of
Lemma 9.8, and `NavierStokes.SelectedCandidateAssembly.selected_witness` is the local field with
its force.

## Layout

* `Context` (§9.3): the fixed slow base of the cycles, on a common integer cover of the torus of
  §6.3, with its reserved mean-rank patch, its stress in the classes of Definition 6.4 and the
  geometry of the prepared primary charts of §6.1.
* `Localization` (§9.1, and §10.1 in `Localization/Spacetime`): Proposition 9.1, the mean-wave
  products of Lemma 9.2, the curl realization of Lemma 7.7 on the support cells of the wave
  copies and the Gaussian coverage of the scaled particular solves of Proposition 7.2; the spatial
  and temporal cutoffs of Proposition 10.1.
* `Correction` (§9.2–§9.3): the state of Definition 9.4 with its excluded errors, the
  initialization of Proposition 9.5 and one cycle of Proposition 9.6 with its invariant.
* `Cycle` (§8.5–§8.7, §9.3–§9.4): the bookkeeping of a cycle, namely the exponent ledger of
  (9.8), the defect changes of Lemma 8.8, the rank correction of Lemma 8.7, coherence between
  charts, and the partial sums `u[j]`, `p[j]` of (9.15).
* `Uniform` (§9.3–§9.4): bounds on the harmonic blocks and their interactions that are uniform in
  labels and bands, and the physical jets of the finite-state residual behind (9.18).
* `Diagonal` (§9.5, Lemma 5.4): the cut stage sums and their jets, the direct angular part of
  Step 1, and the flat residual from stage and tail rates.
* `Mixed` (§9.5, Proposition 9.9): the sum of potential curls and direct angular fields, with
  the axis preservation of Step 1, the endpoint extensions of Step 3, the common schedule and the
  periodic assembly of the force.
* `Endpoint` (§10.2, Lemma 10.2, and Step 3 of Proposition 9.9): one-sided extensions at `t = 1`
  away from the singular point, joint jet limits, the flatness of the base error and smooth
  gluing in spacetime.
* `Candidate` (§10.2–§10.5): the force of Lemma 10.3 from the residual limits, its decay, and the
  `H³` blowup and maximal lifespan of the periodic model.

## Implementation notes

We prove each step for an arbitrary run of the cycle. The estimates on the two wave increments,
the fixed geometry and the assembly of the signed waves are the hypotheses
`NavierStokes.CorrectionAnalyticStep.WaveData`, `NavierStokes.CorrectionAnalyticStep.StaticData`
and `NavierStokes.CorrectionAnalyticStep.StepData`, and `NavierStokes.Actual` proves them for the
selected parameters. The invariant records more than Definition 9.4 states: smooth
conjugate-symmetric coefficients, periodicity of the oscillation on the auxiliary torus, Gaussian
cutoff errors and an axisymmetric alias that are flat to every order, and zero alias
coefficients.

The paper leaves the base term of (9.21) uncut. We cut every term, the base included: term zero
carries `χ(a₀ q)` and equals the base where `|a₀ q| < 1/2`
(`NavierStokes.GermCandidateAssembly.potentialSum_eq_base_germ`), so the sums are smooth on all
of `t < 1` and not only on `Ω∗`. The blowup we pass on to §10 comes from the origin, where the
summed velocity is the base velocity and its speed tends to infinity
(`NavierStokes.AnnularSlowBase.axis_tendsto`); the growth (3.6) along a ray is proved in
`NavierStokes.Local`.

We carry out §10.1 and §10.2 on a spatially periodic model: the cut fields are summed over the
integer lattice (`NavierStokes.SpatialLocalization.periodicVelocity`), the force of Lemma 10.3
is built for that model (`NavierStokes.MixedPeriodicAssembly.exists_candidate_force`), and
`NavierStokes.R3CompactCandidate.of_localized_fields` returns to the compactly supported fields,
which agree with the periodic ones on the inner cube.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Sections 9.1 to 9.5: Propositions 9.1, 9.3, 9.5, 9.6 and 9.9, Lemmas 9.2, 9.7 and 9.8
  and Definition 9.4, with Step 1 of the proof of Proposition 9.9 for the representatives, which
  vanish near the axis, and Step 2 for the sum (9.21) with one sequence of scales; Lemma 5.4;
  Sections 10.1 and 10.2: Proposition 10.1 and Lemmas 10.2 and 10.3.
-/

section

noncomputable section

namespace NavierStokes.MixedCandidateWitness

open Set Filter ProblemStatement MixedCandidateAssembly
open JointResidualLimits (OneSidedExtension)
open scoped Topology ContDiff

/-- All properties of the single scale sequence selected from the finite
stage estimates, including smooth sums and vanishing residual jets. -/
noncomputable def SelectedSchedule (h qbig : ℝ) (A B : ℕ → VelocityField)
    (P : ℕ → PressureField) (a : ℕ → ℕ) : Prop :=
  1 ≤ a 0 ∧ (∀ j, 0 < a j) ∧ (∀ j, 2 * a j ≤ a (j + 1)) ∧ StrictMono a ∧
    Tendsto (fun j ↦ (a j : ℝ)) atTop atTop ∧ (∀ j, 1 / (a j : ℝ) < qbig) ∧
    (∀ c, ContDiffOn ℝ ∞
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ)) (PhysicalWaveSum.physicalQ h)
          (MixedDiagonalSchedule.family A B P c)) PhysicalWaveSum.preterminal) ∧
    JointResidualLimits.VanishingJointJets
      (MixedDiagonalResidual.residual (fun j ↦ (a j : ℝ)) (PhysicalWaveSum.physicalQ h) A B P)


end NavierStokes.MixedCandidateWitness

end

end

section

/-!
### Assembly from zero germs on the axis

The potential increments may be arbitrary physical fields; of them we use only that they vanish
near the axis. From the finite-stage estimates, the shrinking supports and the finite endpoint
extensions we derive the schedule, the blowup at the origin, the residual limits and the
candidate.
-/

noncomputable section

namespace NavierStokes.GermCandidateAssembly

open Set Function Filter ProblemStatement
open JointResidualLimits (OneSidedExtension)
open MixedCandidateAssembly (StageEstimates pressureStages pressureStages_zero pressureStages_succ)
open scoped Topology ContDiff

/-- A property of the primitive field on a local physical domain.
The zero neighborhood may depend on the point and on the stage. -/
def AxisZeroOn (Ω : Set SpaceTime) (f : VelocityField) : Prop :=
  ∀ w ∈ Ω, PhysicalGraphBounds.radialProjection w = 0 → f =ᶠ[𝓝 w] fun _ ↦ 0

/-- Fields with zero axis germs have a sum with zero axis germs. -/
theorem AxisZeroOn.add {Ω : Set SpaceTime} {f g : VelocityField}
    (hf : AxisZeroOn Ω f) (hg : AxisZeroOn Ω g) :
    AxisZeroOn Ω (fun w ↦ f w + g w) := by
  intro w hw ha
  filter_upwards [hf w hw ha, hg w hw ha] with y hy hz
  rw [hy, hz, add_zero]

/-- The field of a potential stage has zero axis germs on the local domain. -/
theorem potentialStage_axisZeroOn {h qbig : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (p : MixedAxisPreservation.PotentialStage h (MixedAxisPreservation.localDomain h qbig)) :
    AxisZeroOn (MixedAxisPreservation.localDomain h qbig) p.field := by
  intro w hw ha
  exact p.zero_germ hh hh1 (MixedAxisPreservation.localDomain_open qbig)
    hw hw.1 ha

/-- Supported mean-stream potentials satisfy the same local property. -/
theorem angularSupport_axisZeroOn {h qbig : ℝ}
    (p : MixedAxisPreservation.AngularSupport (MixedAxisPreservation.localDomain h qbig)) :
    AxisZeroOn (MixedAxisPreservation.localDomain h qbig) p.field := by
  intro w hw ha
  exact p.zero_germ (MixedAxisPreservation.localDomain_open qbig) hw
    (MixedAxisPreservation.radius_zero_of_axis ha)

/-- The base and finite initialization retain the same zeroth cutoff. -/
noncomputable def initializedSeries (base initial : VelocityField)
    (stages : ℕ → VelocityField) : ℕ → VelocityField
  | 0 => fun w ↦ base w + initial w
  | j + 1 => stages j

/-- On the plateau of the zeroth cutoff, where `|a₀ q| < 1/2`, the potential sum has the germ of
the base when the initialization and every stage vanish near the point. -/
private theorem potentialSum_eq_base_germ {scales : ℕ → ℝ} (hs : Tendsto scales atTop atTop)
    {q : SpaceTime → ℝ} {base initial : VelocityField} {stages : ℕ → VelocityField}
    {w : SpaceTime} (hq : ContinuousAt q w) (hpos : 0 < q w)
    (hInitial : initial =ᶠ[𝓝 w] fun _ ↦ 0)
    (hStages : ∀ j, stages j =ᶠ[𝓝 w] fun _ ↦ 0)
    (hsmall : |scales 0 * q w| < 1 / 2) :
    SolenoidalDiagonal.potentialSum scales q (initializedSeries base initial stages)
      =ᶠ[𝓝 w] base := by
  have hz : ∀ j : ℕ, j ≠ 0 →
      initializedSeries base initial stages j =ᶠ[𝓝 w] fun _ ↦ 0 := by
    intro j hj
    cases j with
    | zero => exact (hj rfl).elim
    | succ j => exact hStages j
  have hsum := AxisPreservation.potentialSum_eq_first_near hs hq hpos hz
  have hc := (SmoothCutoffs.scaledCutoff_eventually_one hsmall).comp_tendsto hq
  apply hsum.trans
  filter_upwards [hc, hInitial] with y hy hi
  change SmoothCutoffs.scaledCutoff (scales 0) (q y) = 1 at hy
  change SmoothCutoffs.scaledCutoff (scales 0) (q y) • (base y + initial y) = base y
  rw [hy, one_smul, hi, add_zero]

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
    (v : ModulatedProfileAssembly.Witness ld)

/-- The potential series: the slow base potential plus the initialization, followed by the stages.
-/
noncomputable def potentialStages (upper : ℝ) (bandFloor : ℕ)
    (initial : VelocityField) (stages : ℕ → VelocityField) : ℕ → VelocityField :=
  initializedSeries (TailGaugePotential.entranceAlignedPotential H v upper bandFloor) initial stages

/-- At the origin the mixed diagonal velocity equals the slow base velocity for all `t < 1`
close to `1`. -/
private theorem origin_eventually_base (upper : ℝ) (bandFloor : ℕ) {qbig : ℝ}
    (hqbig : 0 < qbig) (initial : VelocityField) (stages : ℕ → VelocityField)
    (D : ℕ → DirectAngularDiagonal.AngularData (LocalAngularDiagonal.localSlowDomain F.data.h qbig))
    (hInitial : AxisZeroOn (MixedAxisPreservation.localDomain F.data.h qbig) initial)
    (hStages : ∀ j, AxisZeroOn (MixedAxisPreservation.localDomain F.data.h qbig) (stages j))
    {scales : ℕ → ℝ} (hs : Tendsto scales atTop atTop) :
    (fun t : ℝ ↦ MixedPeriodicAssembly.velocity
      (SolenoidalDiagonal.potentialSum scales (PhysicalWaveSum.physicalQ F.data.h)
        (potentialStages H v upper bandFloor initial stages))
      (SolenoidalDiagonal.potentialSum scales (PhysicalWaveSum.physicalQ F.data.h)
        (LocalAngularDiagonal.rawSeries D)) (t, 0)) =ᶠ[𝓝[<] 1]
      (fun t ↦ AnnularSlowBase.velocity H v upper bandFloor (t, 0)) := by
  have hl := ((tendsto_const_nhds.mul
    (AxisPreservation.physicalQ_origin_tendsto F.data.h_pos F.data.h_lt_half)).abs :
    Tendsto (fun t : ℝ ↦ |scales 0 * PhysicalWaveSum.physicalQ F.data.h (t, 0)|)
      (𝓝[<] 1) (𝓝 |scales 0 * 0|))
  simp only [mul_zero, abs_zero] at hl
  have hsmall := hl.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [MixedAxisPreservation.origin_eventually_localDomain
    F.data.h_pos F.data.h_lt_half hqbig, hsmall] with t ht hst
  have ha := MixedAxisPreservation.radialProjection_origin t
  have hsum := potentialSum_eq_base_germ
    (base := TailGaugePotential.entranceAlignedPotential H v upper bandFloor) hs
    (PhysicalWaveSum.physicalQ_smoothAt F.data.h_pos F.data.h_lt_half ht.1).continuousAt
    (PhysicalWaveSum.physicalQ_pos F.data.h_pos F.data.h_lt_half ht.1)
    (hInitial (t, 0) ht ha) (fun j ↦ hStages j (t, 0) ht ha) hst
  have hc := (SpatialCurl.spatialCurl_eventuallyEq hsum).self_of_nhds
  have hd : SolenoidalDiagonal.potentialSum scales (PhysicalWaveSum.physicalQ F.data.h)
      (LocalAngularDiagonal.rawSeries D) (t, 0) = 0 :=
    DirectAngularDiagonal.angularSum_axis scales (PhysicalWaveSum.physicalQ F.data.h)
      (fun j ↦ (D j).scalar) t 0 rfl rfl
  change SpatialCurl.spatialCurl (SolenoidalDiagonal.potentialSum scales
    (PhysicalWaveSum.physicalQ F.data.h)
    (initializedSeries (TailGaugePotential.entranceAlignedPotential H v upper bandFloor)
        initial stages))
      (t, 0) + _ = _
  rw [hc, hd, add_zero,
      TailGaugePotential.entranceAlignedPotential_sameCurl H v upper bandFloor ht.1]

/-- The speed of the mixed diagonal at the origin tends to infinity as `t ↑ 1`. -/
theorem origin_blowup (upper : ℝ) (bandFloor : ℕ) {qbig : ℝ}
    (hqbig : 0 < qbig) (initial : VelocityField) (stages : ℕ → VelocityField)
    (D : ℕ → DirectAngularDiagonal.AngularData (LocalAngularDiagonal.localSlowDomain F.data.h qbig))
    (hInitial : AxisZeroOn (MixedAxisPreservation.localDomain F.data.h qbig) initial)
    (hStages : ∀ j, AxisZeroOn (MixedAxisPreservation.localDomain F.data.h qbig) (stages j))
    {scales : ℕ → ℝ} (hs : Tendsto scales atTop atTop) :
    Tendsto (fun t : ℝ ↦ ‖MixedPeriodicAssembly.velocity
      (SolenoidalDiagonal.potentialSum scales (PhysicalWaveSum.physicalQ F.data.h)
        (potentialStages H v upper bandFloor initial stages))
      (SolenoidalDiagonal.potentialSum scales (PhysicalWaveSum.physicalQ F.data.h)
        (LocalAngularDiagonal.rawSeries D)) (t, 0)‖) (𝓝[<] 1) atTop := by
  apply (AnnularSlowBase.axis_tendsto H v upper bandFloor).congr'
  exact (origin_eventually_base H v upper bandFloor hqbig initial stages D hInitial
    hStages hs).symm.mono
    (fun _ ht ↦ congrArg norm ht)

/-- Proposition 9.9 from finite-stage data, with Lemmas 10.2 and 10.3 for the periodic model, for
a schedule with a prescribed lower bound and prescribed gaps. Stage estimates, shrinking supports,
one-sided extensions of the stages and zero axis germs of the potential increments give, for every
`lower` and every gap function `G`, a schedule `a` with `lower ≤ a 0` and `G j (a j) ≤ a (j + 1)`,
one-sided extensions of the sums, and a smooth force for the activated periodic fields with the
candidate properties, `H³` blowup, polynomial decay of every force derivative, and force jets at
`t = 1` equal to the residual limits. So every scale of the cutoffs in (9.21) can be placed above
any bound that depends on the stage and on the scale before it. -/
theorem exists_gapped_witness_of_finite_stages (upper : ℝ) (bandFloor : ℕ)
    {qbig C : ℝ} (hqbig : 0 < qbig)
    (initial : VelocityField) (stages : ℕ → VelocityField)
    (D : ℕ → DirectAngularDiagonal.AngularData (LocalAngularDiagonal.localSlowDomain F.data.h qbig))
    (pInitial : PressureField) (pStages : ℕ → PressureField)
    (E : StageEstimates F.data.h qbig
      (potentialStages H v upper bandFloor initial stages) (LocalAngularDiagonal.rawSeries D)
      (pressureStages H v upper bandFloor pInitial pStages))
    (hInitial : MixedDiagonalExtensions.SublevelShrinkingSupport F.data.h C qbig initial)
    (hStages : ∀ j, MixedDiagonalExtensions.SublevelShrinkingSupport F.data.h C qbig (stages j))
    (hDirect : ∀ j, MixedDiagonalExtensions.SublevelShrinkingSupport F.data.h C qbig
      (LocalAngularDiagonal.rawSeries D j))
    (hpInitial : MixedDiagonalExtensions.SublevelShrinkingSupport F.data.h C qbig pInitial)
    (hpStages : ∀ j, MixedDiagonalExtensions.SublevelShrinkingSupport F.data.h C qbig (pStages j))
    (eA : ∀ x : ℝ^3, x 2 ≠ 0 →
      EndpointCoordinates.endpointRoot (2 * F.data.h) (x 2) < qbig → ∀ j,
      Nonempty (OneSidedExtension (potentialStages H v upper bandFloor initial stages j) x))
    (eB : ∀ x : ℝ^3, x 2 ≠ 0 →
      EndpointCoordinates.endpointRoot (2 * F.data.h) (x 2) < qbig → ∀ j,
      Nonempty (OneSidedExtension (LocalAngularDiagonal.rawSeries D j) x))
    (eP : ∀ x : ℝ^3, x 2 ≠ 0 →
      EndpointCoordinates.endpointRoot (2 * F.data.h) (x 2) < qbig → ∀ j,
      Nonempty (OneSidedExtension (pressureStages H v upper bandFloor pInitial pStages j) x))
    (hInitialAxis : AxisZeroOn (MixedAxisPreservation.localDomain F.data.h qbig) initial)
    (hStagesAxis : ∀ j, AxisZeroOn (MixedAxisPreservation.localDomain F.data.h qbig) (stages j))
    (lower : ℕ) (G : ℕ → ℕ → ℕ) :
    let A := potentialStages H v upper bandFloor initial stages
    let B := LocalAngularDiagonal.rawSeries D
    let P := pressureStages H v upper bandFloor pInitial pStages
    ∃ a : ℕ → ℕ, lower ≤ a 0 ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧
      MixedCandidateWitness.SelectedSchedule F.data.h qbig A B P a ∧
      let ASum := SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ F.data.h) A
      let BSum := SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ F.data.h) B
      let PSum := SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ F.data.h) P
      ∃ (ea : JointResidualLimits.AwayExtensions ASum)
        (eb : JointResidualLimits.AwayExtensions BSum)
        (ep : JointResidualLimits.AwayExtensions PSum),
      ∃ forcing : VelocityField,
        CandidateConsequences.PeriodicCandidate ASum BSum PSum ea eb ep forcing := by
  let A := potentialStages H v upper bandFloor initial stages
  let B := LocalAngularDiagonal.rawSeries D
  let P := pressureStages H v upper bandFloor pInitial pStages
  obtain ⟨a, hlower, hap, had, hG, ham, hat, hgap, -, hs, hz⟩ :=
    E.exists_gapped_schedule F.data.h_pos F.data.h_lt_half hqbig (max 1 lower) G
  have hal : 1 ≤ a 0 := (le_max_left 1 lower).trans hlower
  let ar : ℕ → ℝ := fun j ↦ (a j : ℝ)
  have ha0 : 0 < ar 0 := by positivity
  have hamin (j : ℕ) : ar 0 ≤ ar j := by
    dsimp [ar]
    exact_mod_cast ham.monotone (Nat.zero_le j)
  have hA0 : ∀ x : ℝ^3, x ≠ 0 → x 2 = 0 → Nonempty (OneSidedExtension (A 0) x) := by
    intro x hx hxz
    exact MixedDiagonalExtensions.initial_add_extension F.data.h_pos F.data.h_lt_half hqbig
      hInitial hx hxz
      (Classical.choice (TailGaugePotential.entranceAlignedPotential_awayExtensions H v upper
        bandFloor x hx))
  have hP0 : ∀ x : ℝ^3, x ≠ 0 → x 2 = 0 → Nonempty (OneSidedExtension (P 0) x) := by
    intro x hx hxz
    have h := MixedDiagonalExtensions.initial_add_extension F.data.h_pos F.data.h_lt_half hqbig
      hpInitial hx hxz (Classical.choice ((SlowBaseEndpoint.final_fields_awayExtensions H v upper
        bandFloor).2 x hx))
    simp only [P]
    exact h
  have hB0 : ∀ x : ℝ^3, x ≠ 0 → x 2 = 0 → Nonempty (OneSidedExtension (B 0) x) := by
    intro x hx hxz
    exact MixedDiagonalExtensions.extension_of_eventually_zero
      ((hDirect 0).eventually_zero F.data.h_pos F.data.h_lt_half hqbig hx hxz)
  have hAsupport (j : ℕ) (hj : j ≠ 0) :
      MixedDiagonalExtensions.SublevelShrinkingSupport F.data.h C qbig (A j) := by
    cases j with
    | zero => exact (hj rfl).elim
    | succ j => exact hStages j
  have hPsupport (j : ℕ) (hj : j ≠ 0) :
      MixedDiagonalExtensions.SublevelShrinkingSupport F.data.h C qbig (P j) := by
    cases j with
    | zero => exact (hj rfl).elim
    | succ j => simpa only [P, pressureStages_succ] using hpStages j
  have ea := MixedDiagonalExtensions.diagonal_awayExtensions_local
    F.data.h_pos F.data.h_lt_half hqbig hat ha0 hamin (hgap 0) hAsupport hA0 eA
  have eb := MixedDiagonalExtensions.diagonal_awayExtensions_local
    F.data.h_pos F.data.h_lt_half hqbig hat ha0 hamin (hgap 0) (fun j _ ↦ hDirect j) hB0 eB
  have ep := MixedDiagonalExtensions.diagonal_awayExtensions_local
    F.data.h_pos F.data.h_lt_half hqbig hat ha0 hamin (hgap 0) hPsupport hP0 eP
  have hcut := LocalAngularDiagonal.spatialCut_angularSum_divergence
    F.data.h_pos F.data.h_lt_half D hat ha0 hamin (hgap 0)
  have haxis :=
    origin_blowup H v upper bandFloor hqbig initial stages D hInitialAxis hStagesAxis hat
  refine ⟨a, (le_max_right 1 lower).trans hlower, hG,
    ⟨hal, hap, had, ham, hat, hgap, hs, hz⟩, ea, eb, ep, ?_⟩
  exact CandidateConsequences.mixed_exists_force_with_consequences
    (A := SolenoidalDiagonal.potentialSum ar (PhysicalWaveSum.physicalQ F.data.h) A)
    (v := SolenoidalDiagonal.potentialSum ar (PhysicalWaveSum.physicalQ F.data.h) B)
    (p := SolenoidalDiagonal.potentialSum ar (PhysicalWaveSum.physicalQ F.data.h) P)
    ((hs MixedDiagonalSchedule.Component.potential).mono (fun _ hx ↦ hx.1))
    ((hs MixedDiagonalSchedule.Component.direct).mono (fun _ hx ↦ hx.1))
    ((hs MixedDiagonalSchedule.Component.pressure).mono (fun _ hx ↦ hx.1))
    hcut hz ea eb ep haxis

/-- Proposition 9.9 from finite-stage data, with Lemmas 10.2 and 10.3 for the periodic model.
Stage estimates, shrinking supports, one-sided extensions of the stages and zero axis germs of the
potential increments give a schedule, one-sided extensions of the sums, and a smooth force for the
activated periodic fields with the candidate properties, `H³` blowup, polynomial decay of every
force derivative, and force jets at `t = 1` equal to the residual limits. -/
theorem exists_candidate_witness_of_finite_stages (upper : ℝ) (bandFloor : ℕ)
    {qbig C : ℝ} (hqbig : 0 < qbig)
    (initial : VelocityField) (stages : ℕ → VelocityField)
    (D : ℕ → DirectAngularDiagonal.AngularData (LocalAngularDiagonal.localSlowDomain F.data.h qbig))
    (pInitial : PressureField) (pStages : ℕ → PressureField)
    (E : StageEstimates F.data.h qbig
      (potentialStages H v upper bandFloor initial stages) (LocalAngularDiagonal.rawSeries D)
      (pressureStages H v upper bandFloor pInitial pStages))
    (hInitial : MixedDiagonalExtensions.SublevelShrinkingSupport F.data.h C qbig initial)
    (hStages : ∀ j, MixedDiagonalExtensions.SublevelShrinkingSupport F.data.h C qbig (stages j))
    (hDirect : ∀ j, MixedDiagonalExtensions.SublevelShrinkingSupport F.data.h C qbig
      (LocalAngularDiagonal.rawSeries D j))
    (hpInitial : MixedDiagonalExtensions.SublevelShrinkingSupport F.data.h C qbig pInitial)
    (hpStages : ∀ j, MixedDiagonalExtensions.SublevelShrinkingSupport F.data.h C qbig (pStages j))
    (eA : ∀ x : ℝ^3, x 2 ≠ 0 →
      EndpointCoordinates.endpointRoot (2 * F.data.h) (x 2) < qbig → ∀ j,
      Nonempty (OneSidedExtension (potentialStages H v upper bandFloor initial stages j) x))
    (eB : ∀ x : ℝ^3, x 2 ≠ 0 →
      EndpointCoordinates.endpointRoot (2 * F.data.h) (x 2) < qbig → ∀ j,
      Nonempty (OneSidedExtension (LocalAngularDiagonal.rawSeries D j) x))
    (eP : ∀ x : ℝ^3, x 2 ≠ 0 →
      EndpointCoordinates.endpointRoot (2 * F.data.h) (x 2) < qbig → ∀ j,
      Nonempty (OneSidedExtension (pressureStages H v upper bandFloor pInitial pStages j) x))
    (hInitialAxis : AxisZeroOn (MixedAxisPreservation.localDomain F.data.h qbig) initial)
    (hStagesAxis : ∀ j, AxisZeroOn (MixedAxisPreservation.localDomain F.data.h qbig) (stages j)) :
    let A := potentialStages H v upper bandFloor initial stages
    let B := LocalAngularDiagonal.rawSeries D
    let P := pressureStages H v upper bandFloor pInitial pStages
    ∃ a : ℕ → ℕ, MixedCandidateWitness.SelectedSchedule F.data.h qbig A B P a ∧
      let ASum := SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ F.data.h) A
      let BSum := SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ F.data.h) B
      let PSum := SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ F.data.h) P
      ∃ (ea : JointResidualLimits.AwayExtensions ASum)
        (eb : JointResidualLimits.AwayExtensions BSum)
        (ep : JointResidualLimits.AwayExtensions PSum),
      ∃ forcing : VelocityField,
        CandidateConsequences.PeriodicCandidate ASum BSum PSum ea eb ep forcing := by
  obtain ⟨a, -, -, ha⟩ :=
    exists_gapped_witness_of_finite_stages H v upper bandFloor hqbig initial stages D pInitial
      pStages E hInitial hStages hDirect hpInitial hpStages eA eB eP hInitialAxis hStagesAxis 1
      fun _ _ ↦ 0
  exact ⟨a, ha⟩

end Base

end NavierStokes.GermCandidateAssembly

end

end
