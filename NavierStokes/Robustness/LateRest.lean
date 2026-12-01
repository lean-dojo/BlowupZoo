/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Outline
import NavierStokes.Local.Bounds.ScaleGeometry
import NavierStokes.Robustness.Gevrey

/-!
# Cut sums before the first scale, and the force at the singular point

## Motivation

`NavierStokesR3.breakdown_refined` (`NavierStokes.Robustness.Theorem`) says that the flow of
the construction and its force are at rest until shortly before the singular time, and that the
force is flat at the singular point. Why does the flow rest before its first scale, and why do
all derivatives of the force vanish at `(1, 0)`? This module has the lemmas behind the two
statements. The theorems that use them answer question `zoom` (Hou's fifth question, which holds
the results on when the motion starts; thought experiment `depth`) and question `analytic` (Hou's
third question; thought experiment `analytic-force`).

## The idea

The local field is the sum `∑ⱼ χ(aⱼ q) Aⱼ` of the stages, cut by `χ(aⱼ q)` with `χ = 0` on
`[1, ∞)`. In this library the term `j = 0`, the base flow with the initialization, carries
`χ(a₀ q)` as well; the paper leaves it uncut in (9.21) and obtains the rest on an initial time
interval from the time cutoff of Proposition 10.1. The similarity scale solves
`q - z² q^(2h) = 1 - t`, so `q ≥ 1 - t`, and every cut stage vanishes where `1 - t > 1 / a₀`.
The jets of the periodic force at `t = 1` are the boundary limits of the residual, which are zero
at `x = 0` (Lemma 10.2, (10.6) of the paper); the force of
Theorem 1.1 is this force times two smooth cutoffs and, for `ν ≠ 1`, rescaled in space, and both
operations keep flatness. A flow at rest on an open time interval has zero residual there, and
the force has support in positive time, so the force vanishes while the flow rests.

## Main results

* **family** `NavierStokes.LateRest.potentialSum_early`,
  `NavierStokes.LateRest.potentialSum_eventually_zero`: for `0 < h < 1/2`, every monotone
  schedule of positive scales and all stages, the cut sum vanishes at, and near, every point with
  `t < 1 - 1 / a₀`.
* **general lemma** `NavierStokes.LateRest.velocity_eq_zero`,
  `NavierStokes.LateRest.pressure_eq_zero`: the compact fields of Proposition 10.1 vanish at every
  point near which the sums do, for all fields.
* **general lemma** `NavierStokes.LateRest.boundaryLimits_zero`,
  `NavierStokes.LateRest.flatAt_compactForce`, `NavierStokes.LateRest.flatAt_rescale`: the boundary
  tensors of the periodic residual vanish at the origin, and for every smooth force flatness at
  `(1, 0)` passes to the compact force in positive time and to the rescaled force.
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.force_eq_zero_of_rest`: every flow
  with the properties of Theorem 1.1 that is at rest before a time `T ≤ 1` has zero force before
  `T`.
* **general lemma** `NavierStokes.LateRest.physicalQ_le_of_norm_sq_le`: for `0 < h < 1/2`,
  `0 ≤ t < 1` and `‖x‖² ≤ (1 - t) / 2`, the similarity scale satisfies `q (t, x) ≤ 2 (1 - t)`.

## Relations

* Uses `NavierStokes.LocalScaleGeometry.time_dist_le` (the similarity scale is at least `1 - t`),
  and `NavierStokes.FlatAt.smul` and `NavierStokes.FlatAt.const_smul_comp` of
  `NavierStokes.Robustness.Gevrey`.
* `NavierStokesR3.selected_candidate_one_core` uses the lemmas on the cut sums, on the compact
  fields and on the flat force, and `NavierStokesR3.RefinedProperties.at_viscosity` uses
  `NavierStokes.LateRest.flatAt_rescale`. Together they give the late rest and the flat force of
  `NavierStokesR3.breakdown_refined`.
* `NavierStokes.GappedFlow.Schedule.rest` uses the same lemmas for the schedules with gaps, and
  `NavierStokesR3.exists_gapped_flow_force_not_gevrey` and
  `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` use `NavierStokes.LateRest.flatAt_rescale`.
* `NavierStokesR3.ProblemStatement.CandidateProperties.force_eq_zero_of_rest` is used by
  `NavierStokes.GappedFlow.Flow.refined` and `NavierStokes.Precision.Depth.isStart_force`.
  `NavierStokes.Experiments.Shift.force_eq_zero_of_rest` states it for a flow with blowup at a
  time `T` that rests on an interval `[a, b)` with `a ≤ 0`, and
  `NavierStokes.Experiments.Shift.rest_of_force` is the converse at the nonnegative times, for
  `ν > 0`.
* `NavierStokes.LateRest.physicalQ_le_of_norm_sq_le` is used by
  `NavierStokes.AxisymmetricCore.exists_core` and `NavierStokes.FlatExample.timeBand_band_lower`.

## What stays open

The lemmas are qualitative. They do not compute the first scale `a₀` of a schedule, so they give
no number for the time at which the flow starts; the number `2^(-5 × 10⁶⁹)` of
`NavierStokesR3.breakdown_refined` comes from `NavierStokes.FirstBand`. Flatness is proved at
the one point `(1, 0)`. No lower bound for the force near that point is proved here.

## Implementation notes

`potentialSum_eq_zero` and `potentialSum_eventually_zero` are the statements of a private lemma
of `NavierStokes.Iteration.Diagonal.LocalAngular` for the present schedule, and
`flatAt_compactForce` proves again that the time cutoff of the force is smooth, which is private
in `NavierStokes.R3.Candidate.PositiveTimeForce`. `navierStokesResidual_eq_zero` is
`NavierStokes.ResidualRegularity.residual_eq_zero_of_eventually_zero` at viscosity `ν`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.9, Step 2: the sum (9.21); Section 3.5 and Proposition 10.1, (10.2): the rest on
  an initial time interval; Lemma 10.2, (10.6): the derivative limits of the force vanish at the
  origin; Lemma 10.3; Section 10.4: the rescaling (10.22).
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.LateRest

open ProblemStatement

/-! ## The cut sums vanish away from the singular time -/

/-- A cut sum `∑ⱼ χ(aⱼ q) Aⱼ` with positive scales vanishes at a point where `q` is at least the
reciprocal of every scale. -/
theorem potentialSum_eq_zero {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a : ℕ → ℝ} {q : X → ℝ} (A : ℕ → X → V) {x : X} (ha : ∀ j, 0 < a j)
    (hq : ∀ j, 1 / a j ≤ q x) : SolenoidalDiagonal.potentialSum a q A x = 0 := by
  have h : ∀ j, SolenoidalDiagonal.cutStage a q A j x = 0 := fun j ↦ by
    simp only [SolenoidalDiagonal.cutStage,
      SmoothCutoffs.scaledCutoff_zero_of_inv_le (ha j) (hq j), zero_smul]
  simp only [SolenoidalDiagonal.potentialSum, h, tsum_zero]

section Early

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : ℝ} {a : ℕ → ℕ}

/-- For `0 < h < 1/2` and a monotone schedule of positive scales, the cut sum of any stages
vanishes at every time `t < 1 - 1 / a₀`.

Why it matters: this is the late rest of the fields of the construction: before the time
`1 - 1 / a₀` every stage is cut off.
Proof idea: the similarity scale is at least `1 - t` (`LocalScaleGeometry.time_dist_le`), which
is more than `1 / a₀ ≥ 1 / aⱼ`, and the cutoff `χ(aⱼ q)` vanishes where `aⱼ q ≥ 1`
(`potentialSum_eq_zero`). -/
theorem potentialSum_early (hh : 0 < h) (hh1 : h < 1 / 2) (hpos : ∀ j, 0 < a j)
    (hmono : Monotone a) (A : ℕ → SpaceTime → V) {w : SpaceTime}
    (hw : w.1 < 1 - 1 / (a 0 : ℝ)) :
    SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ)) (PhysicalWaveSum.physicalQ h) A w =
      0 := by
  have ha0 : (0 : ℝ) < a 0 := Nat.cast_pos.2 (hpos 0)
  have hw1 : w.1 < 1 := hw.trans (by linarith [one_div_pos.2 ha0])
  have hq := LocalScaleGeometry.time_dist_le hh hh1 (w := w) hw1
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 hw1)] at hq
  refine potentialSum_eq_zero A (fun j ↦ Nat.cast_pos.2 (hpos j)) fun j ↦ ?_
  have hj : (a 0 : ℝ) ≤ a j := Nat.cast_le.2 (hmono (Nat.zero_le j))
  have hinv : 1 / (a j : ℝ) ≤ 1 / (a 0 : ℝ) := one_div_le_one_div_of_le ha0 hj
  linarith

/-- For `0 < h < 1/2` and a monotone schedule of positive scales, the cut sum of any stages
vanishes near every point with `t < 1 - 1 / a₀`.

Why it matters: the velocity is a curl of the cut sum, so the sum has to vanish on a
neighbourhood of the point, not only at the point.
Proof idea: the condition `t < 1 - 1 / a₀` is open in space-time, and `potentialSum_early`
applies at each of its points. -/
theorem potentialSum_eventually_zero (hh : 0 < h) (hh1 : h < 1 / 2) (hpos : ∀ j, 0 < a j)
    (hmono : Monotone a) (A : ℕ → SpaceTime → V) {w : SpaceTime}
    (hw : w.1 < 1 - 1 / (a 0 : ℝ)) :
    SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ)) (PhysicalWaveSum.physicalQ h) A
      =ᶠ[𝓝 w] fun _ ↦ 0 := by
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hw] with y hy
  exact potentialSum_early hh hh1 hpos hmono A hy

end Early

/-! ## The compact fields -/

/-- The compact velocity of Proposition 10.1 vanishes at a point near which the potential
vanishes and at which the direct field vanishes.

Why it matters: with `potentialSum_eventually_zero` and `potentialSum_early` it gives the late
rest of the velocity of the construction.
Proof idea: the compact velocity is the time cutoff times the sum of the curl of the cut
potential and the cut direct field. The curl of a field that vanishes near the point is zero
there. -/
theorem velocity_eq_zero {A B : VelocityField} {z : SpaceTime} (hA : A =ᶠ[𝓝 z] fun _ ↦ 0)
    (hB : B z = 0) : R3CompactCandidate.velocity A B z = 0 := by
  have hcut : SpatialLocalization.cutPotential A =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [hA] with y hy
    simp only [SpatialLocalization.cutPotential, hy, smul_zero]
  have hcurl : SpatialLocalization.cutVelocity A z = 0 := by
    change SpatialCurl.spatialCurl (SpatialLocalization.cutPotential A) z = 0
    rw [SpatialCurl.spatialCurl_eq_of_eventuallyEq hcut]
    exact Core.SpatialCurl.curl_zero z.2
  simp only [R3CompactCandidate.velocity, TimeLocalization.activatedVelocity, hcurl,
    SpatialLocalization.cutPotential, hB, smul_zero, add_zero]

/-- The compact pressure of Proposition 10.1 vanishes where the pressure vanishes.

Why it matters: the rest of the flow needs the pressure too: where only the velocity vanishes,
the residual is the gradient of the pressure.
Proof idea: the compact pressure is the pressure times two cutoffs. -/
theorem pressure_eq_zero {P : PressureField} {z : SpaceTime} (hP : P z = 0) :
    R3CompactCandidate.pressure P z = 0 := by
  simp only [R3CompactCandidate.pressure, TimeLocalization.activatedPressure,
    SpatialLocalization.cutPressure, hP, mul_zero]

/-! ## The force is flat at the singular point -/

/-- The nearest lattice representative of the origin is the origin. -/
theorem representative_zero : PeriodicResidualLimits.representative (0 : ℝ^3) = 0 := by
  ext i
  simp [PeriodicResidualLimits.representative, PeriodicResidualLimits.nearestIndex]

/-- The boundary tensors of the periodic residual vanish at the origin.

Why it matters: the derivatives of the periodic force at the points `(1, x)` are these tensors,
so at `(1, 0)` they vanish and the force is flat there.
Proof idea: the nearest lattice representative of the origin is the origin
(`representative_zero`), and `JointResidualLimits.boundaryLimits` is zero at the origin by its
definition. -/
theorem boundaryLimits_zero (A v : VelocityField) (p : PressureField)
    (eA : JointResidualLimits.AwayExtensions A) (ev : JointResidualLimits.AwayExtensions v)
    (ep : JointResidualLimits.AwayExtensions p) (n : ℕ) :
    MixedPeriodicAssembly.boundaryLimits A v p eA ev ep 0 n = 0 := by
  simp [MixedPeriodicAssembly.boundaryLimits, JointResidualLimits.boundaryLimits,
    representative_zero]

/-- The compact force in positive time of a smooth force that is flat at `(1, 0)` is flat at
`(1, 0)`: the two cutoffs are smooth.

Why it matters: the force of Theorem 1.1 is the periodic force times a cutoff in space and a
cutoff in time, so the flatness of the periodic force passes to it.
Proof idea: `FlatAt.smul` twice, once for each cutoff. -/
theorem flatAt_compactForce {f : VelocityField} (hf : ContDiff ℝ ∞ f)
    (hflat : FlatAt f ((1 : ℝ), (0 : ℝ^3))) :
    FlatAt (NavierStokesR3.PositiveTimeForce.force (R3CompactCandidate.compactForce f))
      ((1 : ℝ), (0 : ℝ^3)) := by
  have hspace : ContDiff ℝ ∞ fun z : SpaceTime ↦ R3CompactCandidate.outerCutoff z.2 :=
    (SpatialLocalization.spatialCutoff_contDiff.comp
      (contDiff_const_smul (1 / 2 : ℝ))).comp contDiff_snd
  have htime : ContDiff ℝ ∞ fun z : SpaceTime ↦ NavierStokesR3.PositiveTimeForce.timeCutoff z.1 :=
    (SmoothCutoffs.cutoff_contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).comp contDiff_fst
  exact (hflat.smul hspace hf).smul htime (R3CompactCandidate.compactForce_smooth hf)

/-- The spatial rescaling (10.22) of a smooth force that is flat at `(1, 0)` is flat at
`(1, 0)`.

Why it matters: the force at a viscosity `ν ≠ 1` is this rescaling of the force at viscosity
one, so the flat force exists at every viscosity
(`NavierStokesR3.RefinedProperties.at_viscosity`).
Proof idea: the rescaling is `a • f (L z)` for the linear map `L (t, x) = (t, b x)`, which fixes
`(1, 0)`; `FlatAt.const_smul_comp` applies. -/
theorem flatAt_rescale {f : VelocityField} (hf : ContDiff ℝ ∞ f)
    (hflat : FlatAt f ((1 : ℝ), (0 : ℝ^3))) (a b : ℝ) :
    FlatAt (NavierStokesR3.ViscosityScaling.rescale a b f) ((1 : ℝ), (0 : ℝ^3)) := by
  let L : SpaceTime →L[ℝ] SpaceTime :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (b • ContinuousLinearMap.id ℝ (ℝ^3))
  have hL : L ((1 : ℝ), (0 : ℝ^3)) = (1, 0) := by simp [L]
  exact FlatAt.const_smul_comp L (by rwa [hL]) hf a

/-! ## The similarity scale near the axis -/

/-- The square of the axial coordinate is at most the square of the norm. -/
theorem sq_axial_le (x : ℝ^3) : x 2 ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- **The similarity scale near the axis.** For `0 < h < 1/2`, `0 ≤ t < 1` and
`‖x‖² ≤ (1 - t) / 2`, the similarity scale satisfies `q (t, x) ≤ 2 (1 - t)`.

Why it matters: on the parabolic ball `‖x‖² ≤ (1 - t) / 2` the scale `q` is comparable with
`1 - t`; `NavierStokes.AxisymmetricCore.exists_core` uses it to bound the scale on the core.
Proof idea: `q` solves `q - z² q^(2h) = 1 - t`. If `q > 2 (1 - t)` then `z² q^(2h) > q / 2`; the
cases `q ≤ 1` and `q > 1` both contradict `z² ≤ (1 - t) / 2`. -/
theorem physicalQ_le_of_norm_sq_le {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < 1) {x : ℝ^3} (hx : ‖x‖ ^ 2 ≤ (1 - t) / 2) :
    PhysicalWaveSum.physicalQ h (t, x) ≤ 2 * (1 - t) := by
  obtain ⟨hq, he⟩ := SimilarityCoordinates.coordinateQ_spec (a := 2 * h) (by linarith)
    (by linarith) (p := (1 - t, x 2)) (sub_pos.2 ht)
  change 0 < PhysicalWaveSum.physicalQ h (t, x) at hq
  have he' : PhysicalWaveSum.physicalQ h (t, x) -
      x 2 ^ 2 * PhysicalWaveSum.physicalQ h (t, x) ^ (2 * h) = 1 - t := he
  set q : ℝ := PhysicalWaveSum.physicalQ h (t, x) with hqq
  have hz := (sq_axial_le x).trans hx
  have hpow : 0 < q ^ (2 * h) := Real.rpow_pos_of_pos hq _
  by_contra hcon
  have hbig : 2 * (1 - t) < q := lt_of_not_ge hcon
  -- `z² q^(2h) > q / 2`, and `q^(2h) ≤ max q 1 …`: split at `q = 1`.
  have hprod : q / 2 < x 2 ^ 2 * q ^ (2 * h) := by linarith
  rcases le_or_gt q 1 with hq1 | hq1
  · -- `q ≤ 1`: `q^(2h) ≤ 1`, so `z² > q / 2 > 1 - t`.
    have hle : q ^ (2 * h) ≤ 1 := Real.rpow_le_one hq.le hq1 (by linarith)
    have : x 2 ^ 2 * q ^ (2 * h) ≤ x 2 ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hle
    linarith
  · -- `q > 1`: `q^(2h) ≤ q`, so `z² > 1/2 ≥ (1 - t) / 2`.
    have hle : q ^ (2 * h) ≤ q := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith : 2 * h ≤ 1)
      rwa [Real.rpow_one] at h1
    have : x 2 ^ 2 * q ^ (2 * h) ≤ x 2 ^ 2 * q := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    have hz2 : (1 : ℝ) / 2 < x 2 ^ 2 := by
      by_contra hc
      have : x 2 ^ 2 * q ≤ 1 / 2 * q := mul_le_mul_of_nonneg_right (le_of_not_gt hc) hq.le
      linarith
    linarith

end NavierStokes.LateRest

namespace NavierStokesR3

open ProblemStatement ViscosityScaling

/-- The residual at viscosity `ν` vanishes at a point near which the velocity and the pressure
vanish. -/
theorem navierStokesResidual_eq_zero {ν : ℝ} {u : VelocityField} {p : PressureField}
    {z : SpaceTime} (hu : u =ᶠ[𝓝 z] fun _ ↦ 0) (hp : p =ᶠ[𝓝 z] fun _ ↦ 0) :
    navierStokesResidual ν u p z.1 z.2 = 0 := by
  unfold navierStokesResidual
  rw [NavierStokes.ResidualRegularity.temporalDerivative_congr hu,
    NavierStokes.ResidualRegularity.advection_congr hu,
    NavierStokes.ResidualRegularity.spatialLaplacian_congr hu,
    NavierStokes.ResidualRegularity.pressureGradient_congr hp]
  simp [NavierStokes.ProblemStatement.temporalDerivative, NavierStokes.ProblemStatement.advection,
    NavierStokes.ProblemStatement.spatialLaplacian,
    NavierStokes.ProblemStatement.spatialDerivative,
    NavierStokes.ProblemStatement.pressureGradient]

/-- **No force before the flow starts.** A flow with the properties of Theorem 1.1 whose velocity
and pressure vanish at every time before `T ≤ 1` has a force that vanishes at every time before
`T`: for `t ≤ 0` because the force has support in positive time, and for `0 < t < T` because the
force is the residual of the flow.

Why it matters: the force is not needed before the flow starts; this gives the rest of the force
in `NavierStokesR3.breakdown_refined`, for every flow with the properties of Theorem 1.1 and
not only for the constructed one.
Proof idea: near a point with `0 < t < T` the velocity and the pressure vanish, so every term of
the residual vanishes there (`navierStokesResidual_eq_zero`). -/
theorem ProblemStatement.CandidateProperties.force_eq_zero_of_rest {ν : ℝ} {u f : VelocityField}
    {p : PressureField} {K : Set ℝ^3} (hc : CandidateProperties ν u p f K) {T : ℝ} (hT : T ≤ 1)
    (hrest : ∀ t < T, ∀ x : ℝ^3, u (t, x) = 0 ∧ p (t, x) = 0) :
    ∀ t < T, ∀ x : ℝ^3, f (t, x) = 0 := by
  intro t ht x
  rcases le_or_gt t 0 with h0 | h0
  · exact hc.force_support.eq_zero_of_nonpos h0 x
  · have hopen : {w : SpaceTime | w.1 < T} ∈ 𝓝 ((t, x) : SpaceTime) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds ht
    have hu : u =ᶠ[𝓝 ((t, x) : SpaceTime)] fun _ ↦ 0 := by
      filter_upwards [hopen] with w hw
      exact (hrest w.1 hw w.2).1
    have hp : p =ᶠ[𝓝 ((t, x) : SpaceTime)] fun _ ↦ 0 := by
      filter_upwards [hopen] with w hw
      exact (hrest w.1 hw w.2).2
    rw [← hc.navier_stokes t ⟨h0, ht.trans_le hT⟩ x]
    exact navierStokesResidual_eq_zero (z := (t, x)) hu hp

end NavierStokesR3
