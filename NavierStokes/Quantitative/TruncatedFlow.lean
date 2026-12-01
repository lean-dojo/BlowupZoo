/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Quantitative.AnalyticCore
import NavierStokes.Quantitative.GappedFlow
import NavierStokes.Quantitative.ScaleMoments
import NavierStokes.Quantitative.StageResidual
import Questions.NavierStokes

/-!
# The flow of the construction with the stage sum cut after `J` correction cycles

## Motivation

Question `truncation` (Hou's fourth question; thought experiment `truncate-cycles`): if the sum
of the stages is cut after `J` correction cycles, what is left of the blowup and of the force?
Section 9 of the paper corrects the base flow and the primary waves in cycles. The partial sums
`(u[J], p[J])` of the increments (9.15) are the stage fields, and Proposition 9.9 sums all
increments with cutoffs `χ(a_j q)`, the sum (9.21). The library also cuts the base term; the
sum (9.21) of the paper leaves that term uncut. This module truncates the sum of the library to
the stages `0, …, J`: the stage sum cut after `J` correction cycles, localized as in
Proposition 10.1. For every `J` and every schedule `a` of positive, strictly increasing natural
cutoff scales with `1 / a_j < q_big`, above the geometric threshold, this is a flow before the
singular time, at viscosity one, with the velocity of the flow of Theorem 1.1 at the origin. Its
force is, by definition, its Navier–Stokes residual. The rescaling (10.22) gives the
corresponding statements at every viscosity `ν > 0`. The lower bound for that force also bears
on question `force` (Hou's second question): cutting the iteration does not remove the
oscillation of the force.

## The idea

The blowup does not depend on the number of cycles: near the axis, at late times, the cut
velocity is the base velocity, whose speed at the origin is unbounded. What depends on the
number of cycles is the force.

Near the singular point the cutoffs of the kept stages are one, so the cut flow is the uncut
stage-`J` field there and its force is the residual of that field. The bound of
`NavierStokes.StageResidual` then bounds the force of the cut flow from above, and the
oscillation of `NavierStokes.StageOscillation` gives, in every large band, two points with the
same time and radius at which its radial components differ. A finite sum has no later stage
whose cutoff could interfere, so the lower bound needs no gap in the schedule, and no
summation lemma is used.

## Main results

The statements are for every schedule with `GappedFlow.Schedule B N0 a` (positive, strictly
increasing, with `1 / a_j < q_big`; `GappedFlow.exists_schedule`: an explicit arithmetic
progression is one), above the geometric threshold, and every `J`. Here `h` is the exponent of
the selected profile, `q` the similarity scale, and "near the singular point" means near
`(1, 0)` from times before one.

* **definition** `NavierStokes.TruncatedFlow.truncate`: `truncate J A` is the stage sequence
  `A` with the stages after `J` replaced by zero.
* **definition** `NavierStokes.TruncatedFlow.velocity`, `NavierStokes.TruncatedFlow.pressure`,
  `NavierStokes.TruncatedFlow.force`: `velocity B N0 hN a J`, `pressure B N0 hN a J` are the
  compact fields of Proposition 10.1 built from the cut sums `∑_{j ≤ J} χ(a_j q) A_j`,
  `∑_{j ≤ J} χ(a_j q) D_j`, `∑_{j ≤ J} χ(a_j q) P_j` of the potential, direct and pressure
  stages, and `force B N0 hN a J` is their Navier–Stokes residual at viscosity one.
* **definition** `NavierStokes.TruncatedFlow.PropertiesAt`: `PropertiesAt ν u p f` has the
  properties of `R3CompactCandidate.Properties` at viscosity `ν`; at viscosity one it is that
  predicate (`NavierStokes.TruncatedFlow.propertiesAt_one_iff`).
* **family** `NavierStokes.TruncatedFlow.properties`: the cut fields are smooth for
  `0 ≤ t < 1`, start from rest, are divergence free, solve the Navier–Stokes equations with the
  force `force B N0 hN a J` for `0 < t < 1`, and their speed is unbounded as `t ↑ 1`
  (`R3CompactCandidate.Properties`). Not shown: a smooth extension of that force through
  `t = 1`, and an energy bound.
* **family** `NavierStokes.TruncatedFlow.velocity_supported`,
  `NavierStokes.TruncatedFlow.pressure_supported`, `NavierStokes.TruncatedFlow.rest`,
  `NavierStokes.TruncatedFlow.exists_core`, `NavierStokes.TruncatedFlow.origin`: the cut fields
  vanish outside the support cylinder and for `t < 1 - 1 / a₀`. For `t` close to `1` the
  velocity is the base velocity on a ball `‖x‖ < c √(1 - t)`, and it is
  `j (1 - t)^(-(1/2 + h)) e_z` at the origin, as for the flow of Theorem 1.1.
* **family** `NavierStokes.TruncatedFlow.force_contDiffOn`,
  `NavierStokes.TruncatedFlow.force_supported`, `NavierStokes.TruncatedFlow.force_rest`: the
  force is smooth for `0 < t < 1` and vanishes outside the support cylinder and for
  `t < 1 - 1 / a₀`.
* **family** `NavierStokes.TruncatedFlow.force_eq_stageResidual`,
  `NavierStokes.TruncatedFlow.force_eq_residual_of_scale`,
  `NavierStokes.TruncatedFlow.force_eq_residual_of_band`: at a point with `3/4 < t < 1`, on the
  plateau of the spatial cutoff, with `a_J q < 1/2`, the force is the residual of the uncut
  stage-`J` field. So it is on the plane `z = 0` where `a_J (1 - t) < 1/2`, hence in every band
  `n` with `4 a_J ≤ 2ⁿ`. There is no condition on the next cutoff.
* **family** `NavierStokes.TruncatedFlow.force_norm_le_log`,
  `NavierStokes.TruncatedFlow.exists_force_norm_le_log`,
  `NavierStokes.TruncatedFlow.force_tendsto_zero`,
  `NavierStokes.TruncatedFlow.force_norm_le_exterior`: there are `C` and `k`, which depend on
  `J` and not on the schedule, with `‖force‖ ≤ C q^(exponent h J) (1 + |log q|)^k` near the
  singular point, where `exponent h J = h σ_J - (3/2 + 3h/2) = h J / 10 - (3/2 + 13 h / 10)`
  with the stage parameter `σ_J = 1/5 + J/10`. If `J > 15 / h + 13` the force tends to zero at
  the singular point. Outside the active cone `X_a ≤ r² / (2 q) ≤ X_b` the force is at most
  `D q^β` near the singular point, for every real `β`.
* **family** `NavierStokes.TruncatedFlow.exists_force_iteratedFDeriv_le`,
  `NavierStokes.TruncatedFlow.force_iteratedFDeriv_tendsto_zero`,
  `NavierStokes.TruncatedFlow.exists_force_iteratedFDeriv_le_exterior`: for every order `m` the
  derivative of order `m` of the force, jointly in `(t, x)`, is at most
  `C q^(jetExponent h J m)` near the singular point, with
  `jetExponent h J m = h J / 10 - (5/2 + 13 h / 10) - m (m + 2 + 2h)`, the rate of the library,
  and a constant that does not depend on the schedule. If
  `J > (25 + 10 M (M + 2)) / h + 13 + 20 M` the derivatives of every order `m ≤ M` tend to zero
  at the singular point (for `M = 0`, `force_tendsto_zero` needs fewer cycles). Outside the
  active cone the derivatives of every order are at most `D q^β` near the singular point, for
  every real `β`, with a constant that does not depend on `J` or on the schedule.
* **family** `NavierStokes.TruncatedFlow.lintegral_force_lt_top`,
  `NavierStokes.TruncatedFlow.memLp_force`, `NavierStokes.TruncatedFlow.memLp_force_five_thirds`:
  there are `T₀ < 1` and `ρ₀ > 0` such that for every `p ≥ 0` with
  `p · (-exponent h J) < 5/2 - h` the iterated lower integral of `‖force‖^p`, over the closed
  ball of radius `ρ₀` and then over `T₀ < t < 1`, is finite; for `p > 0` the condition is
  `J > 15 / h + 13 - (25 - 10 h) / (h p)`. So, for `p > 0` with this condition, the force is in
  `L^p` of a cylinder `T₀ < t < 1`, `‖x‖ ≤ ρ₀` for the Lebesgue measure of space-time (`MemLp`).
  For `J ≥ 20` the force of the selected profile, at viscosity one, is in `L^(5/3)` of such a
  cylinder (the algebraic condition is `J > 19` for every `h > 0`); `5/3` is the exponent of the
  scale-invariant Lebesgue class of a force. These are sufficient conditions; membership in
  `L^(5/3)` is not decided for `J ≤ 19`.
* **family** `NavierStokes.TruncatedFlow.exists_oscillates`,
  `NavierStokes.TruncatedFlow.exists_oscillates_of_band`: there are `C ≥ 1` and `n₁` such that
  in every band `n ≥ n₁` the radial component of the force differs between two angles by at
  least `exp (-C n²)` in the residual unit of the band (`GappedFlow.Oscillates 1`). The constant
  `C` depends on neither `J` nor the schedule, and the lower bound holds in every band
  `n ≥ N(J)` with `4 a_J ≤ 2ⁿ`. For the full stage sum this is proved for schedules with gaps
  (`GappedFlow.exists_flow`); here every schedule will do.
* **family** `NavierStokes.TruncatedFlow.exists_concentrates`,
  `NavierStokes.TruncatedFlow.not_analyticOnNhd_ball_of_scale`,
  `NavierStokes.TruncatedFlow.not_analyticOnNhd_ball`: the cut velocity concentrates like the
  velocity of Theorem 1.1 (speed exponent `1/2 + h`, volume exponent `3/2 - h`), so the lower
  bounds of `NavierStokes.CriticalNorms` for its Lebesgue norms hold; at late times it is not
  analytic on any ball around the origin of radius greater than `√(2 K) √(1 - t)`, with
  `K = AnalyticCore.swirlThreshold`, and so, for every `R > 0`, not on the ball of radius `R` at
  late times that depend on `R`.
* **construction** `NavierStokes.TruncatedFlow.exists_truncatedFlow`,
  `NavierStokes.TruncatedFlow.exists_truncatedFlow_at_viscosity`: for every `J` and every lower
  bound for `a₀`, a schedule with the properties listed in the statement; moments, derivatives,
  norms and analyticity are not in it. The second has the statements of that list, and no
  others, at every viscosity `ν > 0`, for the fields rescaled by (10.22): the velocity at the
  origin has the factor `√ν`, the upper bound has `q` at the point `(t, x/√ν)`, and the
  oscillation has the factor `√ν` (`NavierStokes.TruncatedFlow.propertiesAt_scaled`,
  `NavierStokes.TruncatedFlow.scaled_origin`,
  `NavierStokes.TruncatedFlow.scaled_force_norm_le_log`,
  `NavierStokes.TruncatedFlow.scaledVelocity_tendsto_zero`, `GappedFlow.Oscillates.at_viscosity`).

## Relations

* The upper bounds are those of `NavierStokes.StageResidual` for the residual of the uncut
  stage-`J` field, which the force equals near the singular point (`eventually_force_eq`):
  `force_norm_le_log` from `NavierStokes.StageResidual.stage_norm_residual_le_log`,
  `force_tendsto_zero` from `NavierStokes.StageResidual.stage_residual_tendsto_zero`,
  `force_iteratedFDeriv_tendsto_zero` from
  `NavierStokes.StageResidual.stage_iteratedFDeriv_residual_tendsto_zero`, and
  `lintegral_force_lt_top` from `NavierStokes.StageResidual.lintegral_lt_top_of_bounds`.
* The lower bound is `NavierStokes.StageOscillation.exists_physical_oscillation_ge` for the
  residual of stage `J`. For the full stage sum `NavierStokes.GappedFlow.Flow.window` also needs
  `1 < a_(J+1) q`, and so `NavierStokes.GappedFlow.exists_oscillation_of_gaps` needs gaps.
* Inside the module: `force_norm_le_log` is `exists_force_norm_le_log` for one schedule,
  `force_norm_le_exterior` is the order zero of `exists_force_iteratedFDeriv_le_exterior`,
  `exists_oscillates` is a corollary of `exists_oscillates_of_band`, `memLp_force` of
  `lintegral_force_lt_top` with `NavierStokes.ScaleMoments.memLp_iff_of_continuousOn`, and
  `memLp_force_five_thirds` of `memLp_force` with
  `NavierStokes.StageResidual.mul_neg_exponent_five_thirds_lt_iff`.
* The core, the origin, the norms and the analyticity of the velocity are the theorems
  `NavierStokes.AxisymmetricCore.exists_core`,
  `NavierStokes.CriticalNorms.exists_velocity_origin`,
  `NavierStokes.CriticalNorms.exists_concentrates` and
  `NavierStokes.AnalyticCore.not_analyticOnNhd_ball_of_scale`, applied to the truncated stage
  sequences (`exteriorStages_truncate`).
* For comparison, the residual of the base flow alone is in `L^(5/3)` of no such cylinder
  (`NavierStokes.ForceThreshold.not_memLp_residual_five_thirds`).
* Used later: `NavierStokes.ForceCurl.exists_curl_ge_truncated` and
  `NavierStokes.ForceCurl.exists_curl_ge_truncated_viscosity` bound the curl of the force of the
  cut flow from below, and `NavierStokes.ForceCurl.not_localSingularity_truncated` excludes an
  unforced local singularity for the cut velocity with any pressure.

## What stays open

The upper bound is of the form of the bound of the proof (Lemma 9.8, (9.18) at order zero), with the
constant `K₀ = 3/2 + 3h/2` that `NavierStokes.StageResidual` derives; the paper does not evaluate
it. No lower bound of that size is proved: the lower bound `exp (-C n²)` is smaller than every power
of `q`. So nothing here says that the force is unbounded when `J ≤ 15 / h + 13`, or that a moment is
infinite when the condition of `lintegral_force_lt_top` fails. For the derivatives of the force,
jointly in `(t, x)`, only the cruder rates of the library are proved in the active cone
(`exists_force_iteratedFDeriv_le`; outside the active cone, near the singular point before time one,
every rate holds at every order, `exists_force_iteratedFDeriv_le_exterior`), with its derivative
loss, which is quadratic in the order and is not the loss (9.19) of the paper; the number of cycles
in `force_iteratedFDeriv_tendsto_zero` is sufficient for that bound and is not shown to be needed.
The moments are over small cylinders `T₀ < t < 1`, `‖x‖ ≤ ρ₀` near the singular point, at viscosity
one: iterated lower integrals, space first, and for `p > 0` membership in `L^p` of the cylinder.
Nothing is proved over all of space, at the singular time or after it, or at another viscosity. The
base flow alone is not the case `J = 0` of the cut flow: stage `0` is the initialized state of the
correction cycles.

The force is defined as the residual of the cut fields and is studied for `t < 1` only. A
smooth terminal extension of it and compact support in space-time are not established
(`force_supported` gives the support in space at every time). So the requirements of
Theorem 1.1 on the force are not established, and no statement about global solutions is made.
No energy bound is proved.

The flow depends on the schedule. The statements at viscosity `ν` are the statements at
viscosity one in rescaled variables: in the upper bound `q` is taken at the point `(t, x/√ν)`.
The constants `C`, `k`, `n₁`, `c`, `T`, `h`, `j` come from existence statements and are not
computed.

## Implementation notes

`residual_compact_eq` is the first half of the proof of `StageWindow.force_eq_residual`: at a
late point of the plateau the residual of the compact fields is the residual of the fields that
the sums equal nearby. The cut sum of a truncated sequence is a finite sum
(`potentialSum_truncate`), so its smoothness follows from the smoothness of each cut stage
(`CutStageEstimates.cut_product_smooth_of_sublevel`) and no estimate of the stages is needed.
`exteriorStages_truncate` passes the exterior description of the stages to the truncated
sequences, so the theorems of the library that are stated for `ExteriorStages` and an arbitrary
schedule apply to the cut flow (`AxisymmetricCore.exists_core` is used here).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 9.4: the partial sums (9.15) and Lemma 9.8 with the bound (9.18); Section 9.5:
  Proposition 9.9 and the sum (9.21); Section 10.1: Proposition 10.1, (10.2) and (10.4);
  Section 10.4: the rescaling (10.22).
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.TruncatedFlow

open ProblemStatement CorrectionInitialization
open DiagonalJetBounds (uncutPrefix)
open PhysicalOscillation (point radialComponent)
open PhysicalResidualJetBounds (residual residualDegree)
open GappedFlow (Schedule Flow Oscillates exists_schedule)

/-! ## Truncated stage sequences -/

section Truncate

variable {E V : Type*}

/-- The stage sequence `A` cut after stage `J`: the stages `0, …, J` are kept and the later
stages are zero. -/
def truncate [Zero V] (J : ℕ) (A : ℕ → E → V) (j : ℕ) : E → V :=
  if j ≤ J then A j else 0

/-- The kept stages of a truncated sequence are the stages. -/
theorem truncate_of_le [Zero V] {J j : ℕ} (hj : j ≤ J) (A : ℕ → E → V) :
    truncate J A j = A j := by
  simp only [truncate, hj, ↓reduceIte]

/-- The stages of a truncated sequence after `J` are zero. -/
theorem truncate_of_lt [Zero V] {J j : ℕ} (hj : J < j) (A : ℕ → E → V) :
    truncate J A j = 0 := by
  have h : ¬ j ≤ J := not_le.2 hj
  simp only [truncate, h, ↓reduceIte]

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cut sum of a truncated sequence is the finite sum of its first `J + 1` cut stages. -/
theorem potentialSum_truncate (a : ℕ → ℝ) (q : E → ℝ) (A : ℕ → E → V) (J : ℕ) (x : E) :
    SolenoidalDiagonal.potentialSum a q (truncate J A) x =
      ∑ j ∈ Finset.range (J + 1), SolenoidalDiagonal.cutStage a q A j x := by
  unfold SolenoidalDiagonal.potentialSum
  rw [tsum_eq_sum (s := Finset.range (J + 1))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    simp only [SolenoidalDiagonal.cutStage, truncate_of_le hj]
  · intro j hj
    rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hj
    simp only [SolenoidalDiagonal.cutStage, truncate_of_lt hj, Pi.zero_apply, smul_zero]

variable [TopologicalSpace E]

/-- **Below the last cutoff the cut sum is the uncut sum.** Let the scales `a` be positive and
monotone and let `q` be continuous and positive at `x`. If `a J q x < 1/2`, then near `x` the
cut sum of the sequence truncated after `J` is the uncut sum `A₀ + … + A_J`: the cutoffs of the
kept stages are one. -/
theorem potentialSum_truncate_eventuallyEq_uncutPrefix {a : ℕ → ℝ} (hpos : ∀ j, 0 < a j)
    (hmono : Monotone a) {q : E → ℝ} {x : E} (hq : ContinuousAt q x) (hqpos : 0 < q x)
    (A : ℕ → E → V) (J : ℕ) (hlo : a J * q x < 1 / 2) :
    SolenoidalDiagonal.potentialSum a q (truncate J A) =ᶠ[𝓝 x] uncutPrefix A (J + 1) := by
  have h1 : ∀ᶠ y in 𝓝 x, a J * q y < 1 / 2 :=
    (continuousAt_const.mul hq).eventually (gt_mem_nhds hlo)
  have h3 : ∀ᶠ y in 𝓝 x, 0 < q y := hq.eventually (lt_mem_nhds hqpos)
  filter_upwards [h1, h3] with y hy1 hy3
  rw [potentialSum_truncate]
  change _ = ∑ j ∈ Finset.range (J + 1), A j y
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  have hle : a j * q y ≤ a J * q y := mul_le_mul_of_nonneg_right (hmono hj) hy3.le
  have habs : |a j * q y| ≤ 1 / 2 := by
    rw [abs_of_nonneg (mul_nonneg (hpos j).le hy3.le)]
    linarith
  change SmoothCutoffs.cutoff (a j * q y) • A j y = _
  rw [SmoothCutoffs.cutoff_one_of_abs_le habs, one_smul]

end Truncate

/-- The exterior description of the stages passes to the truncated sequences: stage zero is
kept, and the later stages, kept or dropped, vanish on the exterior domain. -/
theorem exteriorStages_truncate {B Nr : ℕ} {A D : ℕ → VelocityField} {P : ℕ → PressureField}
    (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P) (J : ℕ) :
    SelectedExteriorPrefix.ExteriorStages B Nr (truncate J A) (truncate J D) (truncate J P) where
  potential_zero := by
    rw [truncate_of_le (Nat.zero_le J)]
    exact E.potential_zero
  potential_succ := fun k ↦ by
    by_cases hk : k + 1 ≤ J
    · rw [truncate_of_le hk]
      exact E.potential_succ k
    · rw [truncate_of_lt (not_le.1 hk)]
      exact fun _ _ ↦ rfl
  direct_zero := fun k ↦ by
    by_cases hk : k ≤ J
    · rw [truncate_of_le hk]
      exact E.direct_zero k
    · rw [truncate_of_lt (not_le.1 hk)]
      exact fun _ _ ↦ rfl
  pressure_zero := by
    rw [truncate_of_le (Nat.zero_le J)]
    exact E.pressure_zero
  pressure_succ := fun k ↦ by
    by_cases hk : k + 1 ≤ J
    · rw [truncate_of_le hk]
      exact E.pressure_succ k
    · rw [truncate_of_lt (not_le.1 hk)]
      exact fun _ _ ↦ rfl

/-! ## The compact fields of Proposition 10.1 -/

section Compact

/-- **The residual of the compact fields at a late point of the plateau.** At a point `(t, x)`
with `3/4 < t` and `x` on the plateau of the spatial cutoff, near which the sums `ASum`, `BSum`,
`PSum` equal fields `A'`, `B'`, `P'`, the Navier–Stokes residual of the compact velocity and
pressure built from the sums is the residual of the velocity `curl A' + B'` and the pressure
`P'`: both cutoffs of Proposition 10.1 are one near the point. -/
theorem residual_compact_eq {ASum BSum A' B' : VelocityField} {PSum P' : PressureField} {t : ℝ}
    {x : ℝ^3} (ht : 3 / 4 < t) (hx : x ∈ SpatialLocalization.plateau)
    (hA : ASum =ᶠ[𝓝 (t, x)] A') (hB : BSum =ᶠ[𝓝 (t, x)] B') (hP : PSum =ᶠ[𝓝 (t, x)] P') :
    navierStokesResidual (R3CompactCandidate.velocity ASum BSum)
        (R3CompactCandidate.pressure PSum) t x =
      navierStokesResidual (fun z ↦ SpatialCurl.spatialCurl A' z + B' z) P' t x := by
  have hu : R3CompactCandidate.velocity ASum BSum =ᶠ[𝓝 (t, x)]
      fun z ↦ SpatialCurl.spatialCurl A' z + B' z := by
    have h1 := TimeLocalization.activatedVelocity_eventuallyEq_late
      (fun z ↦ SpatialLocalization.cutVelocity ASum z + SpatialLocalization.cutPotential BSum z)
      ht x
    have h2 : SpatialLocalization.cutVelocity ASum =ᶠ[𝓝 (t, x)] SpatialCurl.spatialCurl A' :=
      SpatialCurl.spatialCurl_eventuallyEq
        ((SpatialLocalization.cutPotential_eventuallyEq ASum (z := (t, x)) hx).trans hA)
    have h3 : SpatialLocalization.cutPotential BSum =ᶠ[𝓝 (t, x)] B' :=
      (SpatialLocalization.cutPotential_eventuallyEq BSum (z := (t, x)) hx).trans hB
    exact h1.trans (h2.add h3)
  have hp : R3CompactCandidate.pressure PSum =ᶠ[𝓝 (t, x)] P' :=
    (TimeLocalization.activatedPressure_eventuallyEq_late _ ht x).trans
      ((SpatialLocalization.cutPressure_eventuallyEq PSum (z := (t, x)) hx).trans hP)
  exact ResidualRegularity.residual_congr (z := (t, x)) hu hp

/-- The compact velocity of Proposition 10.1 is smooth for `0 ≤ t < 1` when the potential and
the direct field are smooth for `t < 1`. -/
theorem compactVelocity_contDiffOn {A D : VelocityField}
    (hA : ContDiffOn ℝ ∞ A PhysicalWaveSum.preterminal)
    (hD : ContDiffOn ℝ ∞ D PhysicalWaveSum.preterminal) :
    ContDiffOn ℝ ∞ (R3CompactCandidate.velocity A D) preSingularDomain := by
  have hsub : preSingularDomain ⊆ PhysicalWaveSum.preterminal :=
    fun z hz ↦ (Set.mem_prod.1 hz).1.2
  have hcA : ContDiffOn ℝ ∞ (SpatialLocalization.cutPotential A) preSingularDomain :=
    (SpatialLocalization.spatialCutoff_contDiff.comp contDiff_snd).contDiffOn.smul (hA.mono hsub)
  have hcD : ContDiffOn ℝ ∞ (SpatialLocalization.cutPotential D) preSingularDomain :=
    (SpatialLocalization.spatialCutoff_contDiff.comp contDiff_snd).contDiffOn.smul (hD.mono hsub)
  have hcurl : ContDiffOn ℝ ∞ (SpatialLocalization.cutVelocity A) preSingularDomain :=
    SpatialCurl.contDiffOn_spatialCurl hcA (by simp)
  exact TimeLocalization.activatedVelocity_smooth _ (hcurl.add hcD)

/-- The compact pressure of Proposition 10.1 is smooth for `0 ≤ t < 1` when the pressure is
smooth for `t < 1`. -/
theorem compactPressure_contDiffOn {P : PressureField}
    (hP : ContDiffOn ℝ ∞ P PhysicalWaveSum.preterminal) :
    ContDiffOn ℝ ∞ (R3CompactCandidate.pressure P) preSingularDomain := by
  have hsub : preSingularDomain ⊆ PhysicalWaveSum.preterminal :=
    fun z hz ↦ (Set.mem_prod.1 hz).1.2
  exact TimeLocalization.activatedPressure_smooth _
    ((SpatialLocalization.spatialCutoff_contDiff.comp contDiff_snd).contDiffOn.mul (hP.mono hsub))

/-- The compact velocity of Proposition 10.1 is divergence free for `0 ≤ t < 1` when the
potential and the direct field are smooth for `t < 1` and the cut direct field is divergence
free. -/
theorem compactVelocity_divergence_free {A D : VelocityField}
    (hA : ContDiffOn ℝ ∞ A PhysicalWaveSum.preterminal)
    (hD : ContDiffOn ℝ ∞ D PhysicalWaveSum.preterminal)
    (hd : ∀ t < 1, ∀ x : ℝ^3, spatialDivergence (SpatialLocalization.cutPotential D) t x = 0) :
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3,
      spatialDivergence (R3CompactCandidate.velocity A D) t x = 0 := by
  have hsub : preSingularDomain ⊆ PhysicalWaveSum.preterminal :=
    fun z hz ↦ (Set.mem_prod.1 hz).1.2
  have hcA : ContDiffOn ℝ ∞ (SpatialLocalization.cutPotential A) preSingularDomain :=
    (SpatialLocalization.spatialCutoff_contDiff.comp contDiff_snd).contDiffOn.smul (hA.mono hsub)
  have hcD : ContDiffOn ℝ ∞ (SpatialLocalization.cutPotential D) preSingularDomain :=
    (SpatialLocalization.spatialCutoff_contDiff.comp contDiff_snd).contDiffOn.smul (hD.mono hsub)
  have hcurl : ContDiffOn ℝ ∞ (SpatialLocalization.cutVelocity A) preSingularDomain :=
    SpatialCurl.contDiffOn_spatialCurl hcA (by simp)
  refine TimeLocalization.activatedVelocity_divergence_free _ (hcurl.add hcD) fun t ht x ↦ ?_
  have h1 : spatialDivergence (SpatialLocalization.cutVelocity A) t x = 0 :=
    SpatialCurl.spatialDivergence_spatialCurl_on (hcA.of_le (by simp)) ht x
  rw [MixedPeriodicAssembly.spatialDivergence_add
    ((hcurl.contDiff_prodMk_right ht).differentiable (by simp) x)
    ((hcD.contDiff_prodMk_right ht).differentiable (by simp) x), h1, hd t ht.2 x, add_zero]

end Compact

/-! ## The cut fields -/

section Fields

variable (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (a : ℕ → ℕ) (J : ℕ)

/-- The compact velocity of Proposition 10.1 built from the cut sums of the potential and direct
stages `0, …, J` of the construction with budget `B` and threshold `N0`, for the schedule `a` of
cutoff scales: the velocity of the stage sum cut after `J` correction cycles. -/
abbrev velocity : VelocityField :=
  R3CompactCandidate.velocity
    (SolenoidalDiagonal.potentialSum (fun j ↦ ((a j : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h)
      (truncate J (SelectedCandidateAssembly.potentialStages B N0 hN)))
    (SolenoidalDiagonal.potentialSum (fun j ↦ ((a j : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h)
      (truncate J (SelectedCandidateAssembly.directStages B N0 hN)))

/-- The compact pressure of Proposition 10.1 built from the cut sum of the pressure stages
`0, …, J`, for the schedule `a`. -/
abbrev pressure : PressureField :=
  R3CompactCandidate.pressure
    (SolenoidalDiagonal.potentialSum (fun j ↦ ((a j : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h)
      (truncate J (SelectedCandidateAssembly.pressureStages B N0 hN)))

/-- The force of the stage sum cut after `J` correction cycles: the Navier–Stokes residual, at
viscosity one, of its velocity and pressure, at every point of space-time. For a `Schedule` the
cut fields are smooth for `t < 1` (`velocity_contDiffOn`, `pressure_contDiffOn`), and there this
is the force that makes them a solution. -/
def force : VelocityField :=
  fun z ↦ navierStokesResidual (velocity B N0 hN a J) (pressure B N0 hN a J) z.1 z.2

end Fields

variable {B N0 : ℕ} (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {a : ℕ → ℕ}

/-! ## Smoothness, divergence, rest and the origin -/

/-- The similarity coordinate `q` of the construction is continuous at every point before time
one. -/
theorem physicalQ_continuousAt {w : SpaceTime} (hw : w.1 < 1) :
    ContinuousAt (PhysicalWaveSum.physicalQ SelectedPrimary.h) w :=
  (PhysicalWaveSum.physicalQ_smoothAt SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half hw).continuousAt

/-- For a schedule and stages that are smooth where `q < q_big`, the cut sum of the truncated
sequence is smooth for `t < 1`: it is a finite sum of cut stages, and each cutoff vanishes where
`q ≥ q_big`. -/
theorem contDiffOn_potentialSum_truncate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Schedule B N0 a) {A : ℕ → SpaceTime → V}
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) (CutStageEstimates.physicalSublevel SelectedPrimary.h
      (SelectedCandidateConstruction.qbig B N0))) (J : ℕ) :
    ContDiffOn ℝ ∞ (SolenoidalDiagonal.potentialSum (fun j ↦ ((a j : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h) (truncate J A))
      PhysicalWaveSum.preterminal := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have hq : ContDiffOn ℝ ∞ (PhysicalWaveSum.physicalQ SelectedPrimary.h)
      PhysicalWaveSum.preterminal :=
    fun w hw ↦ (PhysicalWaveSum.physicalQ_smoothAt hh hh1 hw).contDiffWithinAt
  have hstage : ∀ j, ContDiffOn ℝ ∞ (SolenoidalDiagonal.cutStage (fun j ↦ ((a j : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h) A j) PhysicalWaveSum.preterminal := by
    intro j
    exact CutStageEstimates.cut_product_smooth_of_sublevel PhysicalWaveSum.preterminal_open hq
      (hA j) (S.cast_pos j)
      (by simpa only [mul_comm] using (div_lt_iff₀ (S.cast_pos j)).mp (S.small j))
  have he : SolenoidalDiagonal.potentialSum (fun j ↦ ((a j : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h) (truncate J A) =
      fun w ↦ ∑ j ∈ Finset.range (J + 1), SolenoidalDiagonal.cutStage (fun j ↦ ((a j : ℕ) : ℝ))
        (PhysicalWaveSum.physicalQ SelectedPrimary.h) A j w :=
    funext fun w ↦ potentialSum_truncate _ _ A J w
  rw [he]
  exact ContDiffOn.sum fun j _ ↦ hstage j

/-- The angular data of the direct stages cut after stage `J`: the data of the stages
`0, …, J`, then zero data. -/
def directData (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J j : ℕ) :
    DirectAngularDiagonal.AngularData (LocalAngularDiagonal.localSlowDomain SelectedPrimary.h
      (SelectedCandidateConstruction.qbig B N0)) :=
  if j ≤ J then SelectedCandidateAssembly.directData B N0 hN j else StageWindow.zeroAngular _

/-- The raw series of the truncated angular data is the truncated sequence of direct stages. -/
theorem rawSeries_directData (J : ℕ) :
    LocalAngularDiagonal.rawSeries (directData B N0 hN J) =
      truncate J (SelectedCandidateAssembly.directStages B N0 hN) := by
  funext j
  by_cases hj : j ≤ J
  · rw [truncate_of_le hj]
    simp only [LocalAngularDiagonal.rawSeries, directData, hj, ↓reduceIte,
      SelectedCandidateAssembly.directStages]
  · rw [truncate_of_lt (not_le.1 hj)]
    funext w
    simp [LocalAngularDiagonal.rawSeries, directData, hj, StageWindow.zeroAngular,
      DirectAngularDiagonal.angularField]

/-- The spatially cut sum of the direct stages `0, …, J` is divergence free for `t < 1`: it is
an azimuthal field with an axisymmetric coefficient. -/
theorem cutDirect_divergence (S : Schedule B N0 a) (J : ℕ) (t : ℝ) (ht : t < 1) (x : ℝ^3) :
    spatialDivergence (SpatialLocalization.cutPotential
      (SolenoidalDiagonal.potentialSum (fun j ↦ ((a j : ℕ) : ℝ))
        (PhysicalWaveSum.physicalQ SelectedPrimary.h)
        (truncate J (SelectedCandidateAssembly.directStages B N0 hN)))) t x = 0 := by
  have hat : Tendsto (fun j ↦ ((a j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.mono.tendsto_atTop
  rw [← rawSeries_directData hN J]
  exact LocalAngularDiagonal.spatialCut_angularSum_divergence
    SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half
    (directData B N0 hN J) hat (S.cast_pos 0) (fun j ↦ S.cast_monotone (Nat.zero_le j))
    (S.small 0) t ht x

/-- The cut velocity is smooth for `0 ≤ t < 1`. -/
theorem velocity_contDiffOn (S : Schedule B N0 a) (J : ℕ) :
    ContDiffOn ℝ ∞ (velocity B N0 hN a J) preSingularDomain :=
  compactVelocity_contDiffOn
    (contDiffOn_potentialSum_truncate S ((SelectedCandidateAssembly.estimates B N0 hN).smooth 0) J)
    (contDiffOn_potentialSum_truncate S ((SelectedCandidateAssembly.estimates B N0 hN).smooth 1) J)

/-- The cut pressure is smooth for `0 ≤ t < 1`. -/
theorem pressure_contDiffOn (S : Schedule B N0 a) (J : ℕ) :
    ContDiffOn ℝ ∞ (pressure B N0 hN a J) preSingularDomain :=
  compactPressure_contDiffOn
    (contDiffOn_potentialSum_truncate S ((SelectedCandidateAssembly.estimates B N0 hN).smooth 2) J)

/-- The cut velocity vanishes outside the support cylinder, at every time.

Why it matters: the cut flow has its support in space in one compact set.
Proof idea: the spatial cutoff of Proposition 10.1 vanishes there
(`R3CompactCandidate.velocity_supported`). -/
theorem velocity_supported (a : ℕ → ℕ) (J : ℕ) (t : ℝ) {x : ℝ^3}
    (hx : x ∉ SpatialLocalization.supportCylinder) : velocity B N0 hN a J (t, x) = 0 :=
  R3CompactCandidate.velocity_supported _ _ t x hx

/-- The cut pressure vanishes outside the support cylinder, at every time.

Why it matters: with `velocity_supported`, the cut fields have their support in space in one
compact set.
Proof idea: the spatial cutoff of Proposition 10.1 (`R3CompactCandidate.pressure_supported`). -/
theorem pressure_supported (a : ℕ → ℕ) (J : ℕ) (t : ℝ) {x : ℝ^3}
    (hx : x ∉ SpatialLocalization.supportCylinder) : pressure B N0 hN a J (t, x) = 0 :=
  R3CompactCandidate.pressure_supported _ t x hx

/-- **Rest before the first cutoff.** The cut velocity and pressure vanish at every time
`t < 1 - 1 / a₀`.

Why it matters: the cut flow starts from rest and as late as the first cutoff scale says, like
the full flow.
Proof idea: `NavierStokes.GappedFlow.Schedule.rest` for the truncated stage sequences. -/
theorem rest (S : Schedule B N0 a) (J : ℕ) {t : ℝ} (ht : t < 1 - 1 / (a 0 : ℝ)) (x : ℝ^3) :
    velocity B N0 hN a J (t, x) = 0 ∧ pressure B N0 hN a J (t, x) = 0 :=
  S.rest _ _ _ ht x

/-- **The force is smooth before the singular time.** For a schedule the force of the cut flow
is smooth on the open set `0 < t < 1` of space-time.

Why it matters: the force is continuous on the cylinders of the moment theorems, so a finite
iterated integral is membership in a Lebesgue class (`memLp_force`).
Proof idea: the residual of fields that are smooth on an open set is smooth there. -/
theorem force_contDiffOn (S : Schedule B N0 a) (J : ℕ) :
    ContDiffOn ℝ ∞ (force B N0 hN a J) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ^3)) :=
  ResidualRegularity.contDiffOn_residual (isOpen_Ioo.prod isOpen_univ)
    ((velocity_contDiffOn hN S J).mono (prod_mono Ioo_subset_Ico_self subset_rfl))
    ((pressure_contDiffOn hN S J).mono (prod_mono Ioo_subset_Ico_self subset_rfl))

/-- **The force vanishes outside the support cylinder**, at every time: the cut fields vanish
on the complement of the cylinder, which is open.

Why it matters: this is the support of the force in space at every time. Compact support in
space-time is not established, because the force is not studied at `t ≥ 1`. -/
theorem force_supported (a : ℕ → ℕ) (J : ℕ) (t : ℝ) {x : ℝ^3}
    (hx : x ∉ SpatialLocalization.supportCylinder) : force B N0 hN a J (t, x) = 0 := by
  have hopen :
      {z : SpaceTime | z.2 ∉ SpatialLocalization.supportCylinder} ∈ 𝓝 ((t, x) : SpaceTime) :=
    (SpatialLocalization.isClosed_supportCylinder.isOpen_compl.preimage continuous_snd).mem_nhds hx
  exact ResidualRegularity.residual_eq_zero_of_eventually_zero (z := (t, x))
    (by filter_upwards [hopen] with z hz using velocity_supported hN a J z.1 hz)
    (by filter_upwards [hopen] with z hz using pressure_supported hN a J z.1 hz)

/-- **The force vanishes before the first cutoff.** For a schedule the force of the cut flow
vanishes at every time `t < 1 - 1 / a₀`.

Why it matters: the force vanishes until the fluid starts to move, `1 / a₀` before the singular
time.
Proof idea: the fields vanish on the open set `t < 1 - 1 / a₀` (`rest`), so their residual
vanishes there. -/
theorem force_rest (S : Schedule B N0 a) (J : ℕ) {t : ℝ} (ht : t < 1 - 1 / (a 0 : ℝ)) (x : ℝ^3) :
    force B N0 hN a J (t, x) = 0 := by
  have hopen : {z : SpaceTime | z.1 < 1 - 1 / (a 0 : ℝ)} ∈ 𝓝 ((t, x) : SpaceTime) :=
    ((isOpen_Iio (a := 1 - 1 / (a 0 : ℝ))).preimage continuous_fst).mem_nhds ht
  exact ResidualRegularity.residual_eq_zero_of_eventually_zero (z := (t, x))
    (by filter_upwards [hopen] with z hz using (rest hN S J hz z.2).1)
    (by filter_upwards [hopen] with z hz using (rest hN S J hz z.2).2)

/-- **The core.** There are `c > 0` and `T < 1` such that for `T < t < 1` and `‖x‖ < c √(1 - t)`
the cut velocity is the base velocity at `(t, x)`, whatever `J` is.

Why it matters: near the axis the cut flow is the base flow, so the blowup at the origin does
not depend on the number of cycles that are kept.
Proof idea: `NavierStokes.AxisymmetricCore.exists_core` for the truncated stage sequences, which
have the exterior description of the stages (`exteriorStages_truncate`). -/
theorem exists_core (S : Schedule B N0 a) (J : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ x : ℝ^3,
      ‖x‖ < c * Real.sqrt (1 - t) →
      velocity B N0 hN a J (t, x) =
        AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (t, x) :=
  AxisymmetricCore.exists_core
    (exteriorStages_truncate (SelectedCandidateAssembly.exteriorStages B N0 hN) J) S.mono (S.pos 0)

/-- **The velocity at the origin.** There is `T < 1` such that for `T < t < 1` the cut velocity
at the origin is `j (1 - t)^(-(1/2 + h)) e_z`, with `h` the exponent and `j` the axis amplitude
of the construction: the value of the flow of Theorem 1.1, whatever `J` is.

Why it matters: the cut flow blows up at the origin at the rate of the full flow, for every
number of cycles; what the cut changes is the force.
Proof idea: `NavierStokes.CriticalNorms.exists_velocity_origin` for the truncated stage
sequences. -/
theorem origin (S : Schedule B N0 a) (J : ℕ) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → velocity B N0 hN a J (t, 0) =
      (SelectedPrimary.nominal.axis.j * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h))) •
        NavierStokes.ProblemStatement.coordinateVector 2 :=
  CriticalNorms.exists_velocity_origin
    (exteriorStages_truncate (SelectedCandidateAssembly.exteriorStages B N0 hN) J) S.mono (S.pos 0)

/-- A velocity whose speed at the origin tends to infinity as `t ↑ 1` has unbounded speed at
time one. -/
theorem speedUnbounded_of_origin {u : VelocityField}
    (hb : Tendsto (fun t : ℝ ↦ ‖u (t, 0)‖) (𝓝[<] 1) atTop) : SpeedUnboundedAtOne u := by
  intro M _ δ hδ
  have hlow : Ioi (max 0 (1 - δ)) ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (max_lt (by norm_num) (by linarith)))
  have hlarge := hb.eventually (eventually_gt_atTop M)
  have hbefore : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
  obtain ⟨t, ht, hMt, hlo⟩ := (hbefore.and (hlarge.and hlow)).exists
  exact ⟨t, 0, ⟨(le_max_left _ _).trans_lt hlo, ht⟩, (le_max_right _ _).trans_lt hlo, hMt⟩

/-- The speed of the cut velocity is unbounded as `t ↑ 1`: at the origin it is the speed of the
base flow. -/
theorem speed_unbounded (S : Schedule B N0 a) (J : ℕ) :
    SpeedUnboundedAtOne (velocity B N0 hN a J) := by
  obtain ⟨c, hc0, T, hT, hcore⟩ := exists_core hN S J
  refine speedUnbounded_of_origin ((AnnularSlowBase.axis_tendsto SelectedPrimary.certificate
    SelectedPrimary.modulation SelectedPrimary.upper B).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)]
    with t ht hTt
  have h0 : ‖(0 : ℝ^3)‖ < c * Real.sqrt (1 - t) := by
    rw [norm_zero]
    exact mul_pos hc0 (Real.sqrt_pos.2 (sub_pos.2 (mem_Iio.1 ht)))
  rw [hcore t (mem_Ioi.1 hTt) (mem_Iio.1 ht) 0 h0]

/-- **The cut fields are a flow before the singular time.** For every schedule and every `J` the
velocity and the pressure of the stage sum cut after `J` correction cycles are smooth for
`0 ≤ t < 1`, the velocity vanishes at `t = 0` and is divergence free, the Navier–Stokes equations
at viscosity one hold for `0 < t < 1` with the force `force B N0 hN a J`, and the speed is
unbounded as `t ↑ 1`. The force is the residual by definition; nothing is said about it for
`t ≥ 1`. Not shown: a smooth extension of that force through `t = 1`, and an energy bound. The
fields vanish outside a compact set (`velocity_supported`, `pressure_supported`), and the
velocity at the origin is `j (1 - t)^(-(1/2 + h)) e_z` at late times (`origin`).

Why it matters: this is what is left of the blowup when the construction is cut after `J`
correction cycles: a smooth flow before the singular time whose speed is unbounded, for every
`J` and every schedule. What the cut costs is seen in its force (`force_norm_le_log`).
Proof idea: a finite sum of cut stages is smooth for `t < 1`, with no estimate of the stages.
The direct part is an azimuthal field with an axisymmetric coefficient, so it is divergence
free, and the potential part is a curl. Near the axis the velocity is the base velocity, whose
speed at the origin is unbounded. -/
@[answers truncation : family]
theorem properties (S : Schedule B N0 a) (J : ℕ) :
    R3CompactCandidate.Properties (velocity B N0 hN a J) (pressure B N0 hN a J)
      (force B N0 hN a J) where
  velocity_smooth := velocity_contDiffOn hN S J
  pressure_smooth := pressure_contDiffOn hN S J
  zero_initial_velocity := fun x ↦ TimeLocalization.activatedVelocity_zero_initial _ x
  divergence_free := compactVelocity_divergence_free
    (contDiffOn_potentialSum_truncate S ((SelectedCandidateAssembly.estimates B N0 hN).smooth 0) J)
    (contDiffOn_potentialSum_truncate S ((SelectedCandidateAssembly.estimates B N0 hN).smooth 1) J)
    (cutDirect_divergence hN S J)
  navier_stokes := fun _ _ _ ↦ rfl
  speed_unbounded := speed_unbounded hN S J

/-! ## Below the last cutoff: the uncut stage field -/

/-- **Below the last cutoff the force is the residual of the uncut stage-`J` field.** At a point
`(t, x)` with `3/4 < t < 1`, `x` on the plateau of the spatial cutoff and `a_J q < 1/2`, the
force of the stage sum cut after `J` cycles is the Navier–Stokes residual of the uncut
stage-`J` field. No condition on the next cutoff is needed: there are no later stages.

Why it matters: below the last cutoff the force of the cut flow is the residual of one stage,
so the upper and lower bounds for the stage residuals are bounds for this force.
Proof idea: near the point the cutoffs of the kept stages are one
(`potentialSum_truncate_eventuallyEq_uncutPrefix`), and at a late point of the plateau the
localization of Proposition 10.1 does nothing (`residual_compact_eq`). -/
theorem force_eq_stageResidual (S : Schedule B N0 a) (J : ℕ) {t : ℝ} {x : ℝ^3} (ht : 3 / 4 < t)
    (ht1 : t < 1) (hx : x ∈ SpatialLocalization.plateau)
    (hlo : (a J : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < 1 / 2) :
    force B N0 hN a J (t, x) = navierStokesResidual (StageOscillation.velocity B N0 hN J)
      (StageOscillation.pressure B N0 hN J) t x := by
  have hw : ((t, x) : SpaceTime) ∈ PhysicalWaveSum.preterminal := ht1
  have hq := physicalQ_continuousAt (w := (t, x)) ht1
  have hqpos := PhysicalWaveSum.physicalQ_pos SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half hw
  exact residual_compact_eq ht hx
    (potentialSum_truncate_eventuallyEq_uncutPrefix S.cast_pos S.cast_monotone hq hqpos _ J hlo)
    (potentialSum_truncate_eventuallyEq_uncutPrefix S.cast_pos S.cast_monotone hq hqpos _ J hlo)
    (potentialSum_truncate_eventuallyEq_uncutPrefix S.cast_pos S.cast_monotone hq hqpos _ J hlo)

/-- **The force below the last cutoff on the plane `z = 0`.** At a point of the plane `z = 0`
with `3/4 < t < 1`, `r² < 1/32` and `a_J (1 - t) < 1/2` the force of the stage sum cut after `J`
cycles is the residual of the uncut stage-`J` field: on that plane the similarity scale is
`1 - t`. Unlike `GappedFlow.Flow.eq_residual_of_scale` this has no condition on the next
cutoff.

Why it matters: on this plane the condition on the cutoff is a condition on the time alone, and
the points of the oscillation of the stage residuals lie on it. -/
theorem force_eq_residual_of_scale (S : Schedule B N0 a) (J : ℕ) {t r : ℝ} (ht34 : 3 / 4 < t)
    (ht : t < 1) (hr2 : r ^ 2 < 1 / 32) (hlo : (a J : ℝ) * (1 - t) < 1 / 2) (φ : ℝ) :
    force B N0 hN a J (point t r φ 0) = residual (StageOscillation.velocity B N0 hN J)
      (StageOscillation.pressure B N0 hN J) (point t r φ 0) := by
  have h1 : (a J : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (point t r φ 0) < 1 / 2 := by
    rw [StageWindow.physicalQ_point ht r φ]
    exact hlo
  exact force_eq_stageResidual hN S J
    (x := AxisymmetricResidual.pack (r * Real.cos φ) (r * Real.sin φ) 0) ht34 ht
    (StageWindow.point_mem_plateau t hr2 φ) h1

/-- **The force on a band below the last cutoff.** Let `4 a_J ≤ 2ⁿ`. At every point of the plane
`z = 0` with `3/4 < t < 1`, `r² < 1/32` and slow time `(1 - t) / Q_n < 2` the force of the stage
sum cut after `J` cycles is the residual of the uncut stage-`J` field.

Why it matters: the schedule enters the lower bound only through `4 a_J ≤ 2ⁿ`, so every band
beyond the last cutoff is covered, for every schedule.
Proof idea: `force_eq_residual_of_scale`, since `a_J (1 - t) < 2 a_J Q_n ≤ 1/2`. -/
theorem force_eq_residual_of_band (S : Schedule B N0 a) (J : ℕ) {n : ℕ} (hlo : 4 * a J ≤ 2 ^ n)
    {t r : ℝ} (ht34 : 3 / 4 < t) (ht : t < 1) (hr2 : r ^ 2 < 1 / 32)
    (hT : (1 - t) / ChartScales.Q n < 2) (φ : ℝ) :
    force B N0 hN a J (point t r φ 0) = residual (StageOscillation.velocity B N0 hN J)
      (StageOscillation.pressure B N0 hN J) (point t r φ 0) := by
  have hP : (0 : ℝ) < 2 ^ n := by positivity
  have hQ : ChartScales.Q n = 1 / 2 ^ n := by
    rw [eq_div_iff hP.ne']
    exact StageWindow.Q_mul_pow n
  have hq2 : 1 - t < 2 * ChartScales.Q n := (div_lt_iff₀ (ChartScales.Q_pos n)).1 hT
  have hlo' : (4 : ℝ) * (a J : ℝ) ≤ 2 ^ n := by exact_mod_cast hlo
  refine force_eq_residual_of_scale hN S J ht34 ht hr2 ?_ φ
  calc (a J : ℝ) * (1 - t) < a J * (2 * ChartScales.Q n) :=
        mul_lt_mul_of_pos_left hq2 (S.cast_pos J)
    _ ≤ 1 / 2 := by
      rw [hQ, mul_one_div, mul_div_assoc', div_le_iff₀ hP]
      linarith

/-! ## The force near the singular point -/

/-- Near the singular point `(1, 0)`, before time one, the force of the stage sum cut after `J`
cycles is the residual of the uncut stage-`J` field. -/
theorem eventually_force_eq (S : Schedule B N0 a) (J : ℕ) :
    ∀ᶠ w in GlobalBaseError.originPast,
      force B N0 hN a J w = StageResidual.stageResidual B N0 hN J w := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have haJ := S.cast_pos J
  have h34 : ∀ᶠ w in GlobalBaseError.originPast, 3 / 4 < w.1 := by
    have h : ∀ᶠ w in 𝓝 ((1 : ℝ), (0 : ℝ^3)), 3 / 4 < w.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))
    exact h.filter_mono nhdsWithin_le_nhds
  have hc (i : Fin 3) : Continuous fun y : ℝ^3 ↦ y i := (EuclideanSpace.proj i).continuous
  have hpl : IsOpen SpatialLocalization.plateau :=
    (isOpen_lt (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (hc 2)) continuous_const)
  have hplateau : ∀ᶠ w in GlobalBaseError.originPast, w.2 ∈ SpatialLocalization.plateau := by
    have h : ∀ᶠ w in 𝓝 ((1 : ℝ), (0 : ℝ^3)), w.2 ∈ SpatialLocalization.plateau :=
      continuous_snd.continuousAt.eventually
        (hpl.mem_nhds SpatialLocalization.zero_mem_plateau)
    exact h.filter_mono nhdsWithin_le_nhds
  have hsmall : ∀ᶠ w in GlobalBaseError.originPast,
      PhysicalWaveSum.physicalQ SelectedPrimary.h w < 1 / (2 * (a J : ℝ)) :=
    (GlobalBaseError.originPast_q_tendsto_zero hh hh1).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [GlobalBaseError.originPast_before, h34, hplateau, hsmall] with w hw1 hw34 hwp hws
  refine force_eq_stageResidual hN S J (t := w.1) (x := w.2) hw34 hw1 hwp ?_
  calc (a J : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (w.1, w.2)
      < a J * (1 / (2 * (a J : ℝ))) := mul_lt_mul_of_pos_left hws haJ
    _ = 1 / 2 := by
      field_simp

/-- **The force after `J` correction cycles, from above, with constants that do not depend on
the schedule.** For every `J` there are `C ≥ 0` and `k` such that, for every schedule, the force
of the stage sum cut after `J` cycles satisfies
`‖force w‖ ≤ C q(w)^(exponent h J) (1 + |log q(w)|)^k` for `w` near the singular point `(1, 0)`
before time one, with `exponent h J = h J / 10 - (3/2 + 13 h / 10)`. The neighbourhood depends
on the schedule: it lies below the cutoff `a_J`. This is an upper bound, of the form of (9.18)
at order zero with the constant of `NavierStokes.StageResidual`; no lower bound of this size is
proved.

Why it matters: the size of the force after `J` cycles is a property of the stage, not of the
schedule of cutoff scales.
Proof idea: near the singular point the force is the residual of the uncut stage-`J` field
(`eventually_force_eq`), which has the bound
`NavierStokes.StageResidual.stage_norm_residual_le_log`. -/
theorem exists_force_norm_le_log (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ a : ℕ → ℕ, Schedule B N0 a →
      ∀ᶠ w in GlobalBaseError.originPast, ‖force B N0 hN a J w‖ ≤
        C * PhysicalWaveSum.physicalQ SelectedPrimary.h w ^
            StageResidual.exponent SelectedPrimary.h J *
          (1 + |Real.log (PhysicalWaveSum.physicalQ SelectedPrimary.h w)|) ^ k := by
  obtain ⟨C, hC, k, hb⟩ := StageResidual.stage_norm_residual_le_log (B := B) hN J
  exact ⟨C, hC, k, fun a S ↦ (hb.and (eventually_force_eq hN S J)).mono fun w hw ↦ by
    rw [hw.2]
    exact hw.1⟩

/-- **The force after `J` correction cycles, from above.** For every schedule and every `J`
there are `C ≥ 0` and `k` such that the force of the stage sum cut after `J` cycles satisfies
`‖force w‖ ≤ C q(w)^(exponent h J) (1 + |log q(w)|)^k` for `w` near the singular point `(1, 0)`
before time one, with `exponent h J = h J / 10 - (3/2 + 13 h / 10)`. This is an upper bound, of
the form of (9.18) at order zero with the constant of `NavierStokes.StageResidual`; no lower
bound of this size is proved. The force tends to zero at the singular point when the exponent
is positive (`force_tendsto_zero`).

Why it matters: it says what the force of the construction cut after `J` cycles costs near the
singular point: every cycle gains the power `h / 10` of the similarity scale.
Proof idea: `exists_force_norm_le_log` for the given schedule. -/
@[answers truncation : family]
theorem force_norm_le_log (S : Schedule B N0 a) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ᶠ w in GlobalBaseError.originPast, ‖force B N0 hN a J w‖ ≤
      C * PhysicalWaveSum.physicalQ SelectedPrimary.h w ^
          StageResidual.exponent SelectedPrimary.h J *
        (1 + |Real.log (PhysicalWaveSum.physicalQ SelectedPrimary.h w)|) ^ k := by
  obtain ⟨C, hC, k, h⟩ := exists_force_norm_le_log (B := B) hN J
  exact ⟨C, hC, k, h a S⟩

/-- **Enough cycles give a force that tends to zero.** For every schedule, if `J > 15 / h + 13`,
with `h` the exponent of the construction, the force of the stage sum cut after `J` cycles
tends to zero at the singular point `(1, 0)` from times before one. The number of cycles is
sufficient for this and is not shown to be needed: for `J ≤ 15 / h + 13` no limit is proved.
The bound `force_norm_le_log` holds for every `J`.

Why it matters: after that many cycles the force of the cut flow is bounded near the singular
point, where the speed of the flow is unbounded.
Proof idea: `NavierStokes.StageResidual.stage_residual_tendsto_zero` and
`eventually_force_eq`. -/
theorem force_tendsto_zero (S : Schedule B N0 a) {J : ℕ}
    (hJ : 15 / SelectedPrimary.h + 13 < J) :
    Tendsto (force B N0 hN a J) GlobalBaseError.originPast (𝓝 0) :=
  (StageResidual.stage_residual_tendsto_zero (B := B) hN hJ).congr'
    ((eventually_force_eq hN S J).mono fun _ h ↦ h.symm)

/-- Near the singular point `(1, 0)`, before time one, the force of the stage sum cut after `J`
cycles has the germ of the residual of the uncut stage-`J` field: the set of these points is
open. -/
theorem eventually_force_eventuallyEq (S : Schedule B N0 a) (J : ℕ) :
    ∀ᶠ w in GlobalBaseError.originPast,
      force B N0 hN a J =ᶠ[𝓝 w] StageResidual.stageResidual B N0 hN J := by
  have h := eventually_force_eq hN S J
  rw [GlobalBaseError.originPast, eventually_nhdsWithin_iff] at h ⊢
  filter_upwards [h.eventually_nhds] with w hw hmem
  filter_upwards [hw, (SpacetimeEndpoint.openPast_isOpen 1).mem_nhds hmem] with y hy hy'
  exact hy hy'

/-- Near the singular point `(1, 0)`, before time one, the derivatives of every order of the
force of the cut flow, jointly in `(t, x)`, are those of the residual of the uncut stage-`J`
field. -/
theorem eventually_iteratedFDeriv_force_eq (S : Schedule B N0 a) (J m : ℕ) :
    ∀ᶠ w in GlobalBaseError.originPast, iteratedFDeriv ℝ m (force B N0 hN a J) w =
      iteratedFDeriv ℝ m (StageResidual.stageResidual B N0 hN J) w :=
  (eventually_force_eventuallyEq hN S J).mono fun _ h ↦ (h.iteratedFDeriv ℝ m).eq_of_nhds

/-- **The derivatives of the force after `J` correction cycles, from above.** For every `J`
and every order `m` there is `C ≥ 0` such that, for every schedule, the derivative of order
`m`, jointly in `(t, x)`, of the force of the stage sum cut after `J` cycles has norm at most
`C q(w)^(jetExponent h J m)` for `w` near the singular point `(1, 0)` before time one, where
`StageResidual.jetExponent h J m = h J / 10 - (5/2 + 13 h / 10) - m (m + 2 + 2h)`
(`StageResidual.stage_iteratedFDeriv_residual_le`). The constant does not depend on the
schedule; the neighbourhood does. An upper bound, with the derivative loss of this library,
which is quadratic in the order and is not the loss (9.19) of the paper; at order zero
`force_norm_le_log` is better by one power of `q`.

Why it matters: it is the bound behind the number of cycles after which the derivatives of the
force tend to zero (`force_iteratedFDeriv_tendsto_zero`).
Proof idea: near the singular point the force has the germ of the residual of the uncut
stage-`J` field (`eventually_iteratedFDeriv_force_eq`). -/
theorem exists_force_iteratedFDeriv_le (J m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℕ → ℕ, Schedule B N0 a → ∀ᶠ w in GlobalBaseError.originPast,
      ‖iteratedFDeriv ℝ m (force B N0 hN a J) w‖ ≤
        C * PhysicalWaveSum.physicalQ SelectedPrimary.h w ^
          StageResidual.jetExponent SelectedPrimary.h J m := by
  obtain ⟨C, hC, hb⟩ := StageResidual.stage_iteratedFDeriv_residual_le (B := B) hN J m
  exact ⟨C, hC, fun a S ↦ (hb.and (eventually_iteratedFDeriv_force_eq hN S J m)).mono
    fun w hw ↦ by
      rw [hw.2]
      exact hw.1⟩

/-- **Enough cycles give a force whose derivatives up to a given order tend to zero.** For every
schedule, if `J > (25 + 10 M (M + 2)) / h + 13 + 20 M`, with `h` the exponent of the construction,
then for every order `m ≤ M` the derivative of order `m`, jointly in `(t, x)`, of the force of the
stage sum cut after `J` cycles tends to zero at the singular point `(1, 0)` from times before one. A
sufficient number of cycles from an upper bound, with the derivative loss of this library (quadratic
in the order), which is not the loss (9.19) of the paper; the count is sufficient for this bound and
is not shown to be needed (at order zero `force_tendsto_zero` needs fewer cycles). Nothing is said
about the singular time itself or later times.

Why it matters: it gives a number of cycles after which the force of the cut flow and its
derivatives up to the order `M` are bounded near the singular point and tend to zero there. It
is a property of the upper bound of the library, with its loss evaluated.
Proof idea: `NavierStokes.StageResidual.stage_iteratedFDeriv_residual_tendsto_zero` and
`eventually_iteratedFDeriv_force_eq`. -/
@[answers truncation : family]
theorem force_iteratedFDeriv_tendsto_zero (S : Schedule B N0 a) {J M : ℕ}
    (hJ : (25 + 10 * (M : ℝ) * ((M : ℝ) + 2)) / SelectedPrimary.h + 13 + 20 * (M : ℝ) < J)
    {m : ℕ} (hm : m ≤ M) :
    Tendsto (iteratedFDeriv ℝ m (force B N0 hN a J)) GlobalBaseError.originPast (𝓝 0) :=
  (StageResidual.stage_iteratedFDeriv_residual_tendsto_zero (B := B) hN hJ hm).congr'
    ((eventually_iteratedFDeriv_force_eq hN S J m).mono fun _ h ↦ h.symm)

/-- **The force after `J` cycles outside the active cone, with its derivatives.** For every
order `m` and every real `β` there is `D ≥ 0` such that, for every `J` and every schedule, the
derivative of order `m`, jointly in `(t, x)`, of the force has norm at most `D q(w)^β` at the
points `w` near the singular point `(1, 0)`, before time one, outside the active cone
`X_a ≤ r² / (2 q) ≤ X_b`: there the cut fields are the base fields, whose residual has every
rate at every order (`StageResidual.norm_iteratedFDeriv_residual_le_exterior`). The constant is
that of the base flow and does not depend on `J` or on the schedule; the neighbourhood does.

Why it matters: outside the active cone the number of cycles plays no role, so the bounds in
the cone decide the size of the force. -/
theorem exists_force_iteratedFDeriv_le_exterior (m : ℕ) (β : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (J : ℕ) (a : ℕ → ℕ), Schedule B N0 a →
      ∀ᶠ w in GlobalBaseError.originPast, w ∉ SelectedPolarCoverage.active →
        ‖iteratedFDeriv ℝ m (force B N0 hN a J) w‖ ≤
          D * PhysicalWaveSum.physicalQ SelectedPrimary.h w ^ β := by
  obtain ⟨D, hD, hb⟩ := StageResidual.norm_iteratedFDeriv_residual_le_exterior B m β
  exact ⟨D, hD, fun J a S ↦
    ((hb _ _ _ _ _ (SelectedCandidateAssembly.physicalData B N0 hN J)).and
      (eventually_iteratedFDeriv_force_eq hN S J m)).mono fun w hw hs ↦ by
        rw [hw.2]
        exact hw.1 hs⟩

/-- **The force after `J` cycles outside the active cone.** The case `m = 0` of
`exists_force_iteratedFDeriv_le_exterior` for one schedule and one `J` (that theorem also says that
the constant depends on neither): for every schedule, every `J` and every real `β` there is `D ≥ 0`
with `‖force w‖ ≤ D q(w)^β` at the points `w` near the singular point `(1, 0)`, before time one,
outside the active cone. For `β = 0`: the force is bounded there.

Why it matters: the moments of the force need this bound beyond the cone
(`lintegral_force_lt_top`). -/
theorem force_norm_le_exterior (S : Schedule B N0 a) (J : ℕ) (β : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ w in GlobalBaseError.originPast, w ∉ SelectedPolarCoverage.active →
      ‖force B N0 hN a J w‖ ≤ D * PhysicalWaveSum.physicalQ SelectedPrimary.h w ^ β := by
  obtain ⟨D, hD, hout⟩ := exists_force_iteratedFDeriv_le_exterior (B := B) hN 0 β
  exact ⟨D, hD, (hout J a S).mono fun w hw hs ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hw hs⟩

open MeasureTheory in
/-- **The moments of the force after `J` correction cycles.** For every schedule and every `J` there
are `T₀ < 1` and `ρ₀ > 0` such that for every `p ≥ 0` with `p · (-exponent h J) < 5/2 - h`, where
`exponent h J = h J / 10 - (3/2 + 13 h / 10)`, the iterated lower integral of the `p`-th power of
the force of the stage sum cut after `J` cycles, over the closed ball of radius `ρ₀` around the
origin and then over the times `T₀ < t < 1`, is finite. For `p > 0` the condition is
`J > 15 / h + 13 - (25 - 10 h) / (h p)` (`StageResidual.mul_neg_exponent_lt_iff`); for
`exponent h J ≥ 0` it holds for every `p`. The proof uses the bound `q^(exponent h J)` up to
logarithms (`force_norm_le_log`), the boundedness beyond the cone `r² / (2 q) ≤ X_b`
(`force_norm_le_exterior`) and the count `ScaleMoments.lintegral_lt_top_of_log_bound` (through
`StageResidual.lintegral_lt_top_of_bounds`); near the singular point the force is the residual of
the uncut stage-`J` field, for which `StageResidual.stage_lintegral_residual_lt_top` is the same
statement. This is a sufficient condition from an upper bound: nothing says that the moment is
infinite when it fails. The integral is over a small cylinder near the singular point, space first;
no measurability is used.

Why it matters: it says which moments of the force of the cut flow are finite near the singular
point; more cycles allow larger exponents `p`. -/
theorem lintegral_force_lt_top (S : Schedule B N0 a) (J : ℕ) :
    ∃ T₀ : ℝ, T₀ < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ p : ℝ, 0 ≤ p →
      p * -StageResidual.exponent SelectedPrimary.h J < 5 / 2 - SelectedPrimary.h →
      ∫⁻ t in Ioo T₀ 1, ∫⁻ x in Metric.closedBall (0 : ℝ^3) ρ₀,
        ‖force B N0 hN a J (t, x)‖ₑ ^ p < ⊤ := by
  obtain ⟨C, hC, k, hin⟩ := force_norm_le_log hN S J
  obtain ⟨D, -, hout⟩ := force_norm_le_exterior hN S J 0
  exact StageResidual.lintegral_lt_top_of_bounds hC hin hout

open MeasureTheory in
/-- **The Lebesgue classes of the force after `J` correction cycles.** For every schedule and
every `J` there are `T₀ < 1` and `ρ₀ > 0` such that for every `p > 0` with
`p · (-exponent h J) < 5/2 - h` the force of the stage sum cut after `J` cycles is in `L^p` of
the cylinder `T₀ < t < 1`, `‖x‖ ≤ ρ₀`, for the Lebesgue measure of space-time (`MemLp`: almost
everywhere strongly measurable with a finite `L^p` functional, a quasinorm for `p < 1`). This
is `lintegral_force_lt_top` with Tonelli's theorem (`ScaleMoments.memLp_iff_of_continuousOn`);
the force is continuous on the cylinder (`force_contDiffOn`). A sufficient condition: nothing
is said when it fails, and nothing about the singular time or later times. With
`exponent h J = h J / 10 - (3/2 + 13 h / 10)` the condition reads
`p (3/2 + 13 h / 10 - h J / 10) < 5/2 - h`; for `p = 5/3` it holds when `J ≥ 20`
(`memLp_force_five_thirds`), and nothing is decided for `J ≤ 19`.

Why it matters: it places the force of the cut flow in Lebesgue classes of space-time near the
singular point; `5/3` is the exponent that the scaling of the equations leaves invariant.
Proof idea: the cylinder of `lintegral_force_lt_top`, shortened to times after `1/2` so that
the force is continuous on it; then Tonelli's theorem. -/
@[answers truncation : family]
theorem memLp_force (S : Schedule B N0 a) (J : ℕ) :
    ∃ T₀ : ℝ, T₀ < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ p : ℝ, 0 < p →
      p * -StageResidual.exponent SelectedPrimary.h J < 5 / 2 - SelectedPrimary.h →
      MemLp (force B N0 hN a J) (ENNReal.ofReal p)
        (volume.restrict (Ioo T₀ 1 ×ˢ Metric.closedBall (0 : ℝ^3) ρ₀)) := by
  obtain ⟨T₀, hT₀, ρ₀, hρ₀, hfin⟩ := lintegral_force_lt_top hN S J
  refine ⟨max T₀ (1 / 2), max_lt hT₀ (by norm_num), ρ₀, hρ₀, fun p hp hlt ↦ ?_⟩
  rw [ScaleMoments.memLp_iff_of_continuousOn measurableSet_Ioo measurableSet_closedBall
    ((force_contDiffOn hN S J).continuousOn.mono (prod_mono
      (Ioo_subset_Ioo ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_right _ _)) le_rfl)
      (subset_univ _))) hp]
  exact lt_of_le_of_lt (lintegral_mono_set (Ioo_subset_Ioo (le_max_left _ _) le_rfl))
    (hfin p hp.le hlt)

open MeasureTheory in
/-- **After twenty cycles the force is in `L^(5/3)` near the singular point.** For every schedule
and every `J ≥ 20` there are `T₀ < 1` and `ρ₀ > 0` such that the force of the stage sum cut after
`J` cycles is in `L^(5/3)` of the cylinder `T₀ < t < 1`, `‖x‖ ≤ ρ₀`, for the Lebesgue measure of
space-time. The number `5/3` is the exponent for which the `L^p` norm of a force over space-time is
invariant under the scaling of the equations; the number `20` does not depend on `h`
(`StageResidual.mul_neg_exponent_five_thirds_lt_iff`). For comparison, the residual of the base flow
alone is in `L^(5/3)` of no such cylinder (`ForceThreshold.not_memLp_residual_five_thirds`). The
number `20` comes from an upper bound: membership in `L^(5/3)` is not decided for `J ≤ 19`, and the
base flow alone is not the case `J = 0` (stage `0` is the initialized state of the cycles). The
statement is about a small cylinder and about times before one; no smooth extension of the force to
time one is established.

Why it matters: twenty correction cycles are enough for the scale-invariant class, whatever the
exponent `h` of the construction is.
Proof idea: `memLp_force` at `p = 5/3`, where the condition is `J > 19`. -/
theorem memLp_force_five_thirds (S : Schedule B N0 a) {J : ℕ} (hJ : 20 ≤ J) :
    ∃ T₀ : ℝ, T₀ < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      MemLp (force B N0 hN a J) (5 / 3 : ENNReal)
        (volume.restrict (Ioo T₀ 1 ×ˢ Metric.closedBall (0 : ℝ^3) ρ₀)) := by
  obtain ⟨T₀, hT₀, ρ₀, hρ₀, h⟩ := memLp_force hN S J
  exact ⟨T₀, hT₀, ρ₀, hρ₀, ScaleMoments.ofReal_five_thirds ▸ h (5 / 3) (by norm_num)
    ((StageResidual.mul_neg_exponent_five_thirds_lt_iff
      SelectedPrimary.outgoing.data.h_pos J).2 (by exact_mod_cast hJ))⟩

/-- **The force after `J` correction cycles, from below, on the bands below the last cutoff.**
There is `C ≥ 1`, and for every `J` there is `N`, such that for every schedule the force of the
stage sum cut after `J` cycles oscillates in the angle in every band `n ≥ N` with `4 a_J ≤ 2ⁿ`:
there are a time `t < 1`, a radius `r > 0` and two different angles at which its radial
components, on the plane `z = 0` at the scale of band `n`, differ by at least `exp (-C n²)` in
the residual unit `Q_n^(-(3/2 + 2h))` of the band. The constant `C` does not depend on `J` or on
the schedule, and `N` does not depend on the schedule. There is no condition on the next cutoff
and no gap in the schedule is needed, unlike for the full stage sum (`GappedFlow.Flow.window`,
`GappedFlow.exists_flow`): the cut sum has no later stages.

Why it matters: the constant of the lower bound is uniform in the number of cycles and in the
schedule, and the bands are named: all bands beyond the last cutoff, from a band on.
Proof idea: the oscillation of the residual of stage `J`
(`NavierStokes.StageOscillation.exists_physical_oscillation_ge`) at points where the force is
that residual (`force_eq_residual_of_band`). -/
theorem exists_oscillates_of_band :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ J : ℕ, ∃ N : ℕ, ∀ a : ℕ → ℕ, Schedule B N0 a → ∀ n : ℕ, N ≤ n →
      4 * a J ≤ 2 ^ n → Oscillates 1 (force B N0 hN a J) C n := by
  obtain ⟨N₁, hN₁⟩ := StageWindow.exists_band_neighbourhood
  obtain ⟨C, hC, hall⟩ := StageOscillation.exists_physical_oscillation_ge (B := B) hN
  refine ⟨C, hC, fun J ↦ ?_⟩
  obtain ⟨Nst, hNst⟩ := hall J
  refine ⟨max Nst N₁, fun a S n hn hlo ↦ ?_⟩
  obtain ⟨t, r, θ, θ', ht, hr, hθ, hT, hρ, hb⟩ := hNst n ((le_max_left _ _).trans hn)
  obtain ⟨ht34, hr2⟩ := hN₁ n ((le_max_right _ _).trans hn) t r ht hr hT hρ.2
  refine ⟨t, r, θ, θ', ht, hr, hθ, hT, ?_, ?_⟩
  · rw [Real.sqrt_one, div_one]
    exact hρ
  · rw [Real.sqrt_one, one_mul, force_eq_residual_of_band hN S J hlo ht34 ht hr2 hT.2 θ,
      force_eq_residual_of_band hN S J hlo ht34 ht hr2 hT.2 θ']
    exact hb

/-- **The force after `J` correction cycles, from below, in every large band.** For every
schedule and every `J` there are `C ≥ 1` and `n₁` such that in every band `n ≥ n₁` the force of
the stage sum cut after `J` cycles oscillates in the angle: there are a time `t < 1`, a radius
`r > 0` and two different angles at which its radial components, on the plane `z = 0` at the
scale of band `n`, differ by at least `exp (-C n²)` in the residual unit `Q_n^(-(3/2 + 2h))` of
the band. So the force is not zero near the singular point. By `exists_oscillates_of_band`, `C`
does not depend on `J` or on the schedule; `n₁` depends on both.

Why it matters: cutting the iteration after any number of cycles does not remove the force near
the singular point. The oscillation of the stage residuals, which comes from the terms that the
time cutoff of the pulses leaves in the residual, is still there in every large band.
Proof idea: `exists_oscillates_of_band`; every band `n ≥ 4 a_J` has `4 a_J ≤ 2ⁿ`. -/
@[answers truncation force : family]
theorem exists_oscillates (S : Schedule B N0 a) (J : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → Oscillates 1 (force B N0 hN a J) C n := by
  obtain ⟨C, hC, hall⟩ := exists_oscillates_of_band (B := B) hN
  obtain ⟨N, hband⟩ := hall J
  exact ⟨C, hC, max N (4 * a J), fun n hn ↦ hband a S n ((le_max_left _ _).trans hn)
    (((le_max_right _ _).trans hn).trans Nat.lt_two_pow_self.le)⟩

/-! ## Existence -/

/-- **The flow of the construction cut after `J` correction cycles.** Above the geometric
threshold, for every `J` and every `lower` there is a schedule `a` of cutoff scales with
`lower ≤ a₀` such that the stage sum cut after `J` cycles, localized as in Proposition 10.1,

* is a flow before the singular time at viscosity one with the force `force B N0 hN a J`
  (smooth for `0 ≤ t < 1`, from rest, divergence free, unbounded speed as `t ↑ 1`);
* vanishes outside the support cylinder, a compact set
  (`SpatialLocalization.isCompact_supportCylinder`), and at every time `t < 1 - 1 / a₀`;
* has velocity `j (1 - t)^(-(1/2 + h)) e_z` at the origin for `t` close to `1`;
* has a force with `‖force‖ ≤ C q^(exponent h J) (1 + |log q|)^k` near the singular point before
  time one, which tends to zero there if `J > 15 / h + 13`;
* has a force that oscillates in the angle in every band `n ≥ n₁`, by at least `exp (-C' n²)` in
  the residual unit of the band.

All of these hold for every schedule with `Schedule B N0 a` (`properties`, `velocity_supported`,
`pressure_supported`, `rest`, `origin`, `force_norm_le_log`, `force_tendsto_zero`,
`exists_oscillates`). The upper bound is of the form of (9.18), with the constant of
`NavierStokes.StageResidual`; no lower bound of that size is proved, and the force is studied
for `t < 1` only.

Why it matters: the statements of this module have an instance for every `J`, with the first
cutoff above any bound.
Proof idea: the arithmetic progression of `GappedFlow.exists_schedule` is a schedule, and the
clauses are the theorems named above for it. -/
theorem exists_truncatedFlow (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (J lower : ℕ) :
    ∃ a : ℕ → ℕ, lower ≤ a 0 ∧ Schedule B N0 a ∧
      R3CompactCandidate.Properties (velocity B N0 hN a J) (pressure B N0 hN a J)
        (force B N0 hN a J) ∧
      (∀ t : ℝ, ∀ x : ℝ^3, x ∉ SpatialLocalization.supportCylinder →
        velocity B N0 hN a J (t, x) = 0 ∧ pressure B N0 hN a J (t, x) = 0) ∧
      (∀ t : ℝ, t < 1 - 1 / (a 0 : ℝ) → ∀ x : ℝ^3,
        velocity B N0 hN a J (t, x) = 0 ∧ pressure B N0 hN a J (t, x) = 0) ∧
      (∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → velocity B N0 hN a J (t, 0) =
        (SelectedPrimary.nominal.axis.j * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h))) •
          NavierStokes.ProblemStatement.coordinateVector 2) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ᶠ w in GlobalBaseError.originPast, ‖force B N0 hN a J w‖ ≤
        C * PhysicalWaveSum.physicalQ SelectedPrimary.h w ^
            StageResidual.exponent SelectedPrimary.h J *
          (1 + |Real.log (PhysicalWaveSum.physicalQ SelectedPrimary.h w)|) ^ k) ∧
      (15 / SelectedPrimary.h + 13 < J →
        Tendsto (force B N0 hN a J) GlobalBaseError.originPast (𝓝 0)) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → Oscillates 1 (force B N0 hN a J) C n := by
  obtain ⟨a, hlower, S⟩ := exists_schedule B N0 lower
  exact ⟨a, hlower, S, properties hN S J,
    fun t _ hx ↦ ⟨velocity_supported hN a J t hx, pressure_supported hN a J t hx⟩,
    fun _ ht x ↦ rest hN S J ht x, origin hN S J, force_norm_le_log hN S J,
    fun hJ ↦ force_tendsto_zero hN S hJ, exists_oscillates hN S J⟩

/-! ## Every positive viscosity -/

section Viscosity

open NavierStokesR3.ViscosityScaling (rescale scaledVelocity scaledPressure)

open NavierStokesR3.ViscosityScaling (rescale_smooth_on rescale_speed_unbounded)

/-- `R3CompactCandidate.Properties` at viscosity `ν`: the velocity `u` and the pressure `p` are
smooth for `0 ≤ t < 1`, `u` vanishes at `t = 0` and is divergence free, the Navier–Stokes
equations at viscosity `ν` hold with the force `f` for `0 < t < 1`, and the speed is unbounded as
`t ↑ 1`. Nothing is asked of `f` beyond the equation. -/
structure PropertiesAt (ν : ℝ) (u : VelocityField) (p : PressureField) (f : VelocityField) :
    Prop where
  /-- The velocity is smooth for `0 ≤ t < 1`. -/
  velocity_smooth : ContDiffOn ℝ ∞ u preSingularDomain
  /-- The pressure is smooth for `0 ≤ t < 1`. -/
  pressure_smooth : ContDiffOn ℝ ∞ p preSingularDomain
  /-- The velocity vanishes at time zero. -/
  zero_initial_velocity : ∀ x : ℝ^3, u (0, x) = 0
  /-- The velocity is divergence free for `0 ≤ t < 1`. -/
  divergence_free : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3, spatialDivergence u t x = 0
  /-- The Navier–Stokes equations at viscosity `ν` hold with the force `f` for `0 < t < 1`. -/
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ^3,
    NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t x = f (t, x)
  /-- The speed is unbounded as `t ↑ 1`. -/
  speed_unbounded : SpeedUnboundedAtOne u

/-- At viscosity one `PropertiesAt` is `R3CompactCandidate.Properties`.

Why it matters: the predicate at viscosity `ν` extends the predicate of the library and does
not replace it.
Proof idea: the residual at viscosity one is the residual of the library; the other fields are
the same. -/
theorem propertiesAt_one_iff {u f : VelocityField} {p : PressureField} :
    PropertiesAt 1 u p f ↔ R3CompactCandidate.Properties u p f := by
  refine ⟨fun h ↦ ⟨h.velocity_smooth, h.pressure_smooth, h.zero_initial_velocity,
    h.divergence_free, fun t ht x ↦ ?_, h.speed_unbounded⟩, fun h ↦ ⟨h.velocity_smooth,
    h.pressure_smooth, h.zero_initial_velocity, h.divergence_free, fun t ht x ↦ ?_,
    h.speed_unbounded⟩⟩
  · rw [← NavierStokesR3.ProblemStatement.residual_at_viscosity_one]
    exact h.navier_stokes t ht x
  · rw [NavierStokesR3.ProblemStatement.residual_at_viscosity_one]
    exact h.navier_stokes t ht x

/-- **The rescaling (10.22) of a flow before the singular time.** If `(u, p)` has
`R3CompactCandidate.Properties` with the force `f` at viscosity one, then for `ν > 0` the fields
`u_ν (t, x) = √ν u (t, x/√ν)`, `p_ν (t, x) = ν p (t, x/√ν)` have `PropertiesAt ν` with the force
`f_ν (t, x) = √ν f (t, x/√ν)`.

Why it matters: a flow before the singular time at viscosity one gives one at every positive
viscosity, so the cut flow exists at every viscosity.
Proof idea: the rescaling keeps smoothness, rest, the divergence and unbounded speed, and it
maps the residual at viscosity one to the residual at viscosity `ν`
(`NavierStokesR3.ViscosityScaling.rescale_residual`). -/
theorem propertiesAt_scaled {u f : VelocityField} {p : PressureField}
    (h : R3CompactCandidate.Properties u p f) {ν : ℝ} (hν : 0 < ν) :
    PropertiesAt ν (scaledVelocity ν u) (scaledPressure ν p) (scaledVelocity ν f) := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  refine ⟨rescale_smooth_on h.velocity_smooth _ _, rescale_smooth_on h.pressure_smooth _ _,
    fun x ↦ ?_, fun t ht x ↦ ?_, fun t ht x ↦ ?_, rescale_speed_unbounded h.speed_unbounded hs⟩
  · simp only [scaledVelocity, rescale, h.zero_initial_velocity, smul_zero]
  · unfold scaledVelocity
    rw [NavierStokesR3.ViscosityScaling.rescale_divergence, h.divergence_free t ht, mul_zero]
  · have h1 := NavierStokesR3.ViscosityScaling.rescale_residual 1 (Real.sqrt ν) hs.ne' u p t x
    rw [Real.sq_sqrt hν.le, mul_one, NavierStokesR3.ProblemStatement.residual_at_viscosity_one,
      h.navier_stokes t ht] at h1
    exact h1

/-- The spatial dilation by a factor `b` keeps the approach to the singular point `(1, 0)` from
times before one. -/
theorem tendsto_dilate_originPast (b : ℝ) :
    Tendsto (fun w : SpaceTime ↦ ((w.1, b • w.2) : SpaceTime)) GlobalBaseError.originPast
      GlobalBaseError.originPast := by
  have hc : Continuous fun w : SpaceTime ↦ ((w.1, b • w.2) : SpaceTime) :=
    continuous_fst.prodMk (continuous_snd.const_smul b)
  have h0 : Tendsto (fun w : SpaceTime ↦ ((w.1, b • w.2) : SpaceTime))
      (𝓝 ((1 : ℝ), (0 : ℝ^3))) (𝓝 ((1 : ℝ), (0 : ℝ^3))) := by
    have h := hc.tendsto ((1 : ℝ), (0 : ℝ^3))
    simpa only [smul_zero] using h
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (h0.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact ⟨hw.1, mem_univ _⟩

/-- A field that tends to zero at the singular point from times before one still does after the
rescaling (10.22).

Why it matters: the limit zero of the force of the cut flow passes to every viscosity.
Proof idea: the dilation of space keeps the approach to the singular point
(`tendsto_dilate_originPast`), and the factor `√ν` keeps the limit zero. -/
theorem scaledVelocity_tendsto_zero {g : VelocityField}
    (hg : Tendsto g GlobalBaseError.originPast (𝓝 0)) (ν : ℝ) :
    Tendsto (scaledVelocity ν g) GlobalBaseError.originPast (𝓝 0) := by
  have h := (hg.comp (tendsto_dilate_originPast (Real.sqrt ν)⁻¹)).const_smul (Real.sqrt ν)
  rw [smul_zero] at h
  exact h

/-- The rescaled velocity vanishes at `(t, x)` when the velocity vanishes at `(t, x/√ν)`. -/
theorem scaledVelocity_eq_zero {u : VelocityField} {ν t : ℝ} {x : ℝ^3}
    (h : u (t, (Real.sqrt ν)⁻¹ • x) = 0) : scaledVelocity ν u (t, x) = 0 := by
  have he : scaledVelocity ν u (t, x) = Real.sqrt ν • u (t, (Real.sqrt ν)⁻¹ • x) := rfl
  rw [he, h, smul_zero]

/-- The rescaled pressure vanishes at `(t, x)` when the pressure vanishes at `(t, x/√ν)`. -/
theorem scaledPressure_eq_zero {p : PressureField} {ν t : ℝ} {x : ℝ^3}
    (h : p (t, (Real.sqrt ν)⁻¹ • x) = 0) : scaledPressure ν p (t, x) = 0 := by
  have he : scaledPressure ν p (t, x) = ν • p (t, (Real.sqrt ν)⁻¹ • x) := rfl
  rw [he, h, smul_zero]

/-- At viscosity `ν > 0` the rescaled force of the cut flow is, at every point, the
Navier–Stokes residual at viscosity `ν` of the rescaled cut fields. -/
theorem scaled_force_eq_residual (a : ℕ → ℕ) (J : ℕ) {ν : ℝ} (hν : 0 < ν) (t : ℝ) (x : ℝ^3) :
    scaledVelocity ν (force B N0 hN a J) (t, x) =
      NavierStokesR3.ProblemStatement.navierStokesResidual ν
        (scaledVelocity ν (velocity B N0 hN a J)) (scaledPressure ν (pressure B N0 hN a J))
        t x := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  have h1 := NavierStokesR3.ViscosityScaling.rescale_residual 1 (Real.sqrt ν) hs.ne'
    (velocity B N0 hN a J) (pressure B N0 hN a J) t x
  rw [Real.sq_sqrt hν.le, mul_one, NavierStokesR3.ProblemStatement.residual_at_viscosity_one]
    at h1
  exact h1.symm

/-- The velocity at the origin at viscosity `ν`: for `t` close to `1` the rescaled cut velocity
at the origin is `√ν j (1 - t)^(-(1/2 + h)) e_z`.

Why it matters: the rate of the blowup at the origin is the same at every viscosity; only the
factor `√ν` changes.
Proof idea: `origin`; the rescaling fixes the origin and multiplies the value by `√ν`. -/
theorem scaled_origin (S : Schedule B N0 a) (J : ℕ) (ν : ℝ) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
      scaledVelocity ν (velocity B N0 hN a J) (t, 0) =
        (Real.sqrt ν *
          (SelectedPrimary.nominal.axis.j * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h)))) •
          NavierStokes.ProblemStatement.coordinateVector 2 := by
  obtain ⟨T, hT, h⟩ := origin hN S J
  refine ⟨T, hT, fun t hTt ht ↦ ?_⟩
  have he : scaledVelocity ν (velocity B N0 hN a J) (t, 0) =
      Real.sqrt ν • velocity B N0 hN a J (t, (Real.sqrt ν)⁻¹ • (0 : ℝ^3)) := rfl
  rw [he, smul_zero, h t hTt ht, smul_smul]

/-- **The force at viscosity `ν`, from above.** For every schedule, every `J` and every `ν`
there are `C ≥ 0` and `k` such that the rescaled force of the stage sum cut after `J` cycles
satisfies `‖f_ν (t, x)‖ ≤ C q^(exponent h J) (1 + |log q|)^k` near the singular point before
time one, where `q` is the similarity coordinate at the point `(t, x/√ν)`. This is an upper
bound only.

Why it matters: the bound for the force of the cut flow holds at every viscosity, in the
rescaled variables.
Proof idea: `force_norm_le_log` at the dilated point, times `√ν`. -/
theorem scaled_force_norm_le_log (S : Schedule B N0 a) (J : ℕ) (ν : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ᶠ w in GlobalBaseError.originPast,
      ‖scaledVelocity ν (force B N0 hN a J) w‖ ≤
        C * PhysicalWaveSum.physicalQ SelectedPrimary.h (w.1, (Real.sqrt ν)⁻¹ • w.2) ^
            StageResidual.exponent SelectedPrimary.h J *
          (1 + |Real.log (PhysicalWaveSum.physicalQ SelectedPrimary.h
            (w.1, (Real.sqrt ν)⁻¹ • w.2))|) ^ k := by
  obtain ⟨C, hC, k, hb⟩ := force_norm_le_log hN S J
  have hs : 0 ≤ Real.sqrt ν := Real.sqrt_nonneg ν
  refine ⟨Real.sqrt ν * C, mul_nonneg hs hC, k, ?_⟩
  filter_upwards [(tendsto_dilate_originPast (Real.sqrt ν)⁻¹).eventually hb] with w hw
  have he : scaledVelocity ν (force B N0 hN a J) w =
      Real.sqrt ν • force B N0 hN a J (w.1, (Real.sqrt ν)⁻¹ • w.2) := rfl
  rw [he, norm_smul, Real.norm_of_nonneg hs, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact hw) hs

/-- **The flow cut after `J` correction cycles, at every positive viscosity.** Above the
geometric threshold, for every `J` and every `lower` there is a schedule `a` with `lower ≤ a₀`
such that for every viscosity `ν > 0` the fields of the stage sum cut after `J` cycles, rescaled by
(10.22) to `u_ν (t, x) = √ν u (t, x/√ν)`, `p_ν (t, x) = ν p (t, x/√ν)`,
`f_ν (t, x) = √ν f (t, x/√ν)`,

* are a flow before the singular time at viscosity `ν` with the force `f_ν` (`PropertiesAt ν`);
* have velocity `u_ν` and pressure `p_ν` that vanish at the points `x` with `x/√ν` outside the
  support cylinder, and at every time `t < 1 - 1 / a₀`;
* have velocity `√ν j (1 - t)^(-(1/2 + h)) e_z` at the origin for `t` close to `1`;
* have a force with `‖f_ν (t, x)‖ ≤ C q^(exponent h J) (1 + |log q|)^k` near the singular point
  before time one, with `q` the similarity coordinate at `(t, x/√ν)`, which tends to zero there
  if `J > 15 / h + 13`;
* have a force that oscillates in the angle in every band `n ≥ n₁`, by at least
  `√ν exp (-C' n²)` in the residual unit of the band (`GappedFlow.Oscillates ν`).

The schedule does not depend on `ν`. The upper bound is of the form of (9.18), with the constant
of `NavierStokes.StageResidual`; no lower bound of that size is proved. The force `f_ν` is
studied for `t < 1` only.

Why it matters: what the cut after `J` cycles leaves of the blowup and of the force does not
depend on the viscosity.
Proof idea: the schedule of `exists_truncatedFlow`, and each clause carried by the rescaling
(`propertiesAt_scaled`, `scaled_origin`, `scaled_force_norm_le_log`,
`scaledVelocity_tendsto_zero`, `GappedFlow.Oscillates.at_viscosity`). -/
theorem exists_truncatedFlow_at_viscosity (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J lower : ℕ) :
    ∃ a : ℕ → ℕ, lower ≤ a 0 ∧ Schedule B N0 a ∧ ∀ ν : ℝ, 0 < ν →
        PropertiesAt ν (scaledVelocity ν (velocity B N0 hN a J))
          (scaledPressure ν (pressure B N0 hN a J)) (scaledVelocity ν (force B N0 hN a J)) ∧
        (∀ t : ℝ, ∀ x : ℝ^3, (Real.sqrt ν)⁻¹ • x ∉ SpatialLocalization.supportCylinder →
          scaledVelocity ν (velocity B N0 hN a J) (t, x) = 0 ∧
            scaledPressure ν (pressure B N0 hN a J) (t, x) = 0) ∧
        (∀ t : ℝ, t < 1 - 1 / (a 0 : ℝ) → ∀ x : ℝ^3,
          scaledVelocity ν (velocity B N0 hN a J) (t, x) = 0 ∧
            scaledPressure ν (pressure B N0 hN a J) (t, x) = 0) ∧
        (∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
          scaledVelocity ν (velocity B N0 hN a J) (t, 0) =
            (Real.sqrt ν *
              (SelectedPrimary.nominal.axis.j * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h)))) •
              NavierStokes.ProblemStatement.coordinateVector 2) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ᶠ w in GlobalBaseError.originPast,
          ‖scaledVelocity ν (force B N0 hN a J) w‖ ≤
            C * PhysicalWaveSum.physicalQ SelectedPrimary.h (w.1, (Real.sqrt ν)⁻¹ • w.2) ^
                StageResidual.exponent SelectedPrimary.h J *
              (1 + |Real.log (PhysicalWaveSum.physicalQ SelectedPrimary.h
                (w.1, (Real.sqrt ν)⁻¹ • w.2))|) ^ k) ∧
        (15 / SelectedPrimary.h + 13 < J →
          Tendsto (scaledVelocity ν (force B N0 hN a J)) GlobalBaseError.originPast (𝓝 0)) ∧
        ∃ C : ℝ, 1 ≤ C ∧ ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n →
          Oscillates ν (scaledVelocity ν (force B N0 hN a J)) C n := by
  obtain ⟨a, hlower, S⟩ := exists_schedule B N0 lower
  obtain ⟨C, hC, n₁, hosc⟩ := exists_oscillates hN S J
  exact ⟨a, hlower, S, fun ν hν ↦ ⟨propertiesAt_scaled (properties hN S J) hν,
    fun t _ hx ↦ ⟨scaledVelocity_eq_zero (velocity_supported hN a J t hx),
      scaledPressure_eq_zero (pressure_supported hN a J t hx)⟩,
    fun _ ht _ ↦ ⟨scaledVelocity_eq_zero (rest hN S J ht _).1,
      scaledPressure_eq_zero (rest hN S J ht _).2⟩,
    scaled_origin hN S J ν, scaled_force_norm_le_log hN S J ν,
    fun hJ ↦ scaledVelocity_tendsto_zero (force_tendsto_zero hN S hJ) ν,
    C, hC, n₁, fun n hn ↦ (hosc n hn).at_viscosity hν⟩⟩

end Viscosity

/-! ## The norms and the analyticity of the cut velocity -/

/-- **The cut velocity concentrates like the velocity of Theorem 1.1.** For every schedule and
every `J` the velocity of the stage sum cut after `J` cycles concentrates with speed exponent
`1/2 + h`, volume exponent `3/2 - h` and constant `j/8` (`CriticalNorms.Concentrates`). So the
lower bounds of `NavierStokes.CriticalNorms` for the Lebesgue norms hold for it.

Why it matters: the lower bounds for the Lebesgue norms of the velocity are those of the full
flow; the number of cycles does not enter.
Proof idea: `NavierStokes.CriticalNorms.exists_concentrates` for the truncated stage
sequences. -/
theorem exists_concentrates (S : Schedule B N0 a) (J : ℕ) :
    ∃ V T : ℝ, CriticalNorms.Concentrates (velocity B N0 hN a J) MeasureTheory.volume
      (1 / 2 + SelectedPrimary.h) (3 / 2 - SelectedPrimary.h)
      (SelectedPrimary.nominal.axis.j / 8) V T :=
  CriticalNorms.exists_concentrates
    (exteriorStages_truncate (SelectedCandidateAssembly.exteriorStages B N0 hN) J) S.mono (S.pos 0)

/-- **Late, the cut velocity is not analytic on a ball that reaches beyond the parabolic
scale.** For every schedule and every `J` there is `T < 1` such that for `T < t < 1` the
velocity of the stage sum cut after `J` cycles, as a function of `x`, is not analytic on any
open ball around the origin of radius greater than `√(2 K) √(1 - t)`, with the constant
`K = AnalyticCore.swirlThreshold` of the profile, whatever `J` is.

Why it matters: the velocity of the cut flow is not analytic beyond the parabolic scale, as for
the full flow.
Proof idea: `NavierStokes.AnalyticCore.not_analyticOnNhd_ball_of_scale` for the truncated stage
sequences. -/
theorem not_analyticOnNhd_ball_of_scale (S : Schedule B N0 a) (J : ℕ) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ R : ℝ,
      Real.sqrt (2 * AnalyticCore.swirlThreshold) * Real.sqrt (1 - t) < R →
      ¬ AnalyticOnNhd ℝ (fun x : ℝ^3 ↦ velocity B N0 hN a J (t, x)) (Metric.ball (0 : ℝ^3) R) :=
  AnalyticCore.not_analyticOnNhd_ball_of_scale
    (exteriorStages_truncate (SelectedCandidateAssembly.exteriorStages B N0 hN) J) S.mono (S.pos 0)

/-- **Late, the cut velocity is not analytic on a ball of fixed radius around the origin.** For
every schedule, every `J` and every `R > 0` there is `T < 1`, depending on `R`, such that for
`T < t < 1` the velocity of the stage sum cut after `J` cycles, as a function of `x`, is not
analytic on the open ball of radius `R` around the origin.

Why it matters: no ball of fixed radius around the origin is a domain of analyticity of the cut
velocity up to the singular time.
Proof idea: `NavierStokes.AnalyticCore.not_analyticOnNhd_ball` for the truncated stage
sequences. -/
theorem not_analyticOnNhd_ball (S : Schedule B N0 a) (J : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
      ¬ AnalyticOnNhd ℝ (fun x : ℝ^3 ↦ velocity B N0 hN a J (t, x)) (Metric.ball (0 : ℝ^3) R) :=
  AnalyticCore.not_analyticOnNhd_ball
    (exteriorStages_truncate (SelectedCandidateAssembly.exteriorStages B N0 hN) J) S.mono (S.pos 0)
    hR

end NavierStokes.TruncatedFlow
