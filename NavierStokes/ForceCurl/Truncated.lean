/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.ForceCurl.Viscosity
import NavierStokes.Quantitative.TruncatedFlow
import Questions.NavierStokes

/-!
# The stage sum cut after `J` cycles: the curl of the residual, for every schedule

## Motivation

Questions `truncation` and `force` (Hou's fourth and second questions; thought experiments
`truncate-cycles`, `no-force`): if only the first `J` correction cycles of the construction
are kept, what is left of the force, and can a pressure remove it near the singular point? The
speed of the cut velocity is still unbounded at time one
(`NavierStokes.TruncatedFlow.properties`). This module shows that its force stays: for EVERY
schedule of cutoff scales, every `J`, every positive viscosity and every pressure with `C²`
spatial slices, the curl of the residual of the cut velocity is bounded below at a point of
every large band below the last cutoff, and with no such pressure does the cut velocity solve
the unforced equations on a backward cylinder below the singular point.

## The idea

The stage sum cut after `J` correction cycles has no later stages. Near the singular point,
below its last cutoff (`a_J q < 1/2`, with `q` the similarity scale), its force is the
Navier–Stokes residual of the uncut stage-`J` field, with no condition on a next cutoff. The
curl of that residual is bounded below at a point of every large band, with one constant for
all stages. So the curl of the force of the cut flow is bounded below for every schedule: no
gap hypothesis is needed, unlike for the full stage sum. The cut sums of a schedule for which
the gap hypotheses are not established are covered, and so are schedules that fail them.

The curl of the residual does not change when the pressure is replaced by one whose spatial
slices are `C²`, so the bound holds for the residual of the cut velocity with every such
pressure. The rescaling to a viscosity `ν` does not change the curl at the dilated point, so
the bound holds at every viscosity for the rescaled cut velocity. The points of the bands
enter every backward parabolic cylinder below the singular point. So no pressure that is
smooth on such a cylinder makes the residual of the cut velocity vanish there, and the cut
velocity with any pressure is not an unforced local singularity: that definition asks for a
smooth pressure on the cylinder.

In Lean: for a schedule `a` (`GappedFlow.Schedule`: positive, strictly increasing, with
`1 / a_j < q_big`) the cut velocity `TruncatedFlow.velocity B N0 hN a J` is named, and the
force `TruncatedFlow.force B N0 hN a J` is by definition the Navier–Stokes residual, at
viscosity one, of the cut velocity and the cut pressure. The bound for the stages is
`exists_curl_ge_near`, the rescaling is (10.22), and `a_j = L + j` of
`GappedFlow.exists_schedule` is a schedule without gaps.

## Main results

For every schedule `a` with `GappedFlow.Schedule B N0 a`, above the geometric threshold, and
every `J`:

* **family** `NavierStokes.ForceCurl.exists_curl_ge_truncated_viscosity`: there is `C ≥ 1`,
  and for every `J` there is `N`, such that for EVERY schedule `a` (no gap hypothesis), every
  viscosity `ν > 0`, every band `n ≥ N` with `4 a_J ≤ 2ⁿ` and EVERY pressure `q` whose spatial
  slices at the times `0 < t < 1` are `C²`, `CurlLowerAt ν` holds for the residual at viscosity
  `ν` of the rescaled cut velocity with the pressure `q`: there is a point of the plane `z = 0`
  with `0 < t < 1` where `exp (-C n²) ≤ Q_n^(2 + 2h) ‖curl‖`. `C` and `N` depend on `B` and
  `N0`; `C` does not depend on `J`, on the schedule, on `ν` or on `q`, and `N` depends on `J`
  only.
* **family** `NavierStokes.ForceCurl.exists_curl_ge_truncated`: the same bound for the force of
  the cut flow itself (the cut pressure, viscosity one):
  `CurlLowerAt 1 (TruncatedFlow.force B N0 hN a J) C n` in every band `n ≥ N` with
  `4 a_J ≤ 2ⁿ`, for every schedule.
* **family** `NavierStokes.ForceCurl.exists_curl_ge_truncated_pressure`: the case `ν = 1` of
  the first statement, for the cut velocity itself and every pressure with `C²` slices.
* **family** `NavierStokes.ForceCurl.exists_residual_ne_zero_truncated_viscosity`: for every
  schedule, every `J`, every viscosity `ν > 0`, every radius `r > 0` and every pressure `q`
  whose spatial slices are `C²` at the points of the backward parabolic cylinder of radius `r`
  below `(1, 0)` (in particular every pressure that is smooth on that cylinder), the residual
  at viscosity `ν` of the rescaled cut velocity with the pressure `q` is not zero at some point
  of that cylinder. `NavierStokes.ForceCurl.exists_residual_ne_zero_truncated` is the case
  `ν = 1`, for the cut velocity itself.
* **family** `NavierStokes.ForceCurl.not_localSingularity_truncated_viscosity`: for every
  schedule, every `J`, every viscosity `ν > 0`, every pressure `q` and every radius `r`, the
  rescaled cut velocity with the pressure `q` is not an unforced local singularity at viscosity
  `ν` on the backward parabolic cylinder of radius `r` below `(1, 0)`.
  `NavierStokes.ForceCurl.not_localSingularity_truncated` is the case `ν = 1`, for the cut
  velocity itself.
* **family** `NavierStokes.ForceCurl.spatialCurl_truncated_eq_residual`: in a band `n` with
  `4 a_J ≤ 2ⁿ`, at the points of the plane `z = 0` near the singular point (`3/4 < t < 1`,
  `r² < 1/32`, slow time `(1 - t) / Q_n < 2`), the spatial curl of the force of the cut flow is
  the spatial curl of the residual of the uncut stage-`J` field.

## Relations

* The statements of this module are `NavierStokes.ForceCurl.exists_curl_ge_near` read below
  the last cutoff, where the force of the cut flow is the residual of the uncut stage field
  (`NavierStokes.TruncatedFlow.force_eq_stageResidual`). They are elementary consequences of it
  and of `NavierStokes.ForceCurl.spatialCurl_residual_congr`, and one result with
  `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps`, not a second one.
* Inside the module: `exists_curl_ge_truncated` is `exists_curl_ge_near` with
  `spatialCurl_truncated_eq_residual`. `exists_curl_ge_truncated_viscosity` follows from it by
  the rescaling (`NavierStokes.ForceCurl.CurlLowerAt.at_viscosity`) and by
  `spatialCurl_residual_congr`; in the other direction `exists_curl_ge_truncated` is its case
  `ν = 1` with the cut pressure, which an `example` of `NavierStokes.ForceCurl.Relations`
  proves. `exists_residual_ne_zero_truncated_viscosity` is
  `NavierStokes.ForceCurl.exists_residual_ne_zero_of_residual_curlLowerAt` for this bound, and
  `not_localSingularity_truncated_viscosity` is its corollary by
  `NavierStokes.ForceCurl.not_localSingularity_of_exists_residual_ne_zero`. The three
  statements at viscosity one are the cases `ν = 1`.
* The facts on residuals that these proofs use do not depend on the construction. They are in
  `NavierStokes.ForceCurl.Gauge` and `NavierStokes.ForceCurl.Viscosity`.
* Earlier: `NavierStokes.TruncatedFlow.exists_oscillates_of_band` has the oscillation in the
  angle of the radial component of the force of the cut flow. That statement is not invariant
  under a change of the pressure; the bound for the curl is.
* The schedule enters the statements only through the condition `4 a_J ≤ 2ⁿ`, so the
  uniformity in the schedule is automatic. "Every schedule" means that no gap hypothesis is
  asked: schedules exist (`GappedFlow.exists_schedule`), also schedules that satisfy no gap
  condition (`a_j = L + j`). The threshold half of the gap hypotheses remains, as `n ≥ N(J)`.

## What stays open

The cut flow is not shown to be a flow of Theorem 1.1. Its force is defined as the residual and
is studied at the times `t < 1` only: a smooth extension to the time one and compact support in
space-time are not established, and for `J ≤ 15 / h + 13` the force is not shown to be bounded
near the singular point (`NavierStokes.TruncatedFlow`). So the statements of this file are about
the named cut velocity and the residuals of its pressures, not about a force with the properties
of Theorem 1.1, and nothing is said here about Gevrey classes or analyticity at the singular
point. A bound for the energy of the cut velocity is not proved either, so the cut velocity is
not shown to have the energy clause of `NavierStokesR3.Reduction.LocalSingularity`; the
statements on local singularities do not rest on that clause
(`exists_residual_ne_zero_truncated_viscosity`).

The cut is in the number of correction cycles, in every band: every band is kept, so nothing
here is a statement about finitely many scales.

Nothing is proved here about the full stage sum of a schedule, and nothing here is progress on
the full stage sum of a schedule without gaps. For the full sum the lower bound for the curl of
the force is proved under gap hypotheses (`NavierStokes.ForceCurl.Force`), and the gap
hypotheses have not been established for the schedule selected by
`NavierStokesR3.breakdown`. Whether the hypotheses of the regularity theorems of the
References hold for the cut flows was not examined. The cut flow depends on the schedule
through the scales `a₀, …, a_J` and on `J`; the number `N` may grow with `J`, and the bands with
`2ⁿ < 4 a_J` are not covered.

The lower bound holds at one point of each covered band, on the plane `z = 0`. Every scale of a
schedule exceeds `2^(5 × 10⁶⁹)` (`GappedFlow.Schedule.two_zpow_lt`), so the covered bands have
`n > 5 × 10⁶⁹` (this step is arithmetic, not a Lean statement). The number `exp (-C n²)` decays
faster than every power of `Q_n`, and `Q_n^(-(2 + 2h))` is the factor between the curl in the
chart of band `n` and the curl in space (`chartCurl_point`), not growth. The constants `C` and
`N` depend on the budget `B` and the threshold `N0`; they come from existence statements and are
not evaluated. The pressures of the lower bound have `C²` spatial slices at the times
`0 < t < 1`; for a pressure without this regularity no lower bound is stated. At a viscosity `ν`
the velocity is the rescaling of the cut velocity of viscosity one; nothing is proved for a
velocity that is not such a rescaling. The statements on local singularities are for the point
`(1, 0)` and for the definition `NavierStokesR3.Reduction.LocalSingularity`, which asks that the
velocity and the pressure are smooth and solve the unforced equations on the whole backward
cylinder; nothing is said about other points `(1, x₀)` of the cut flow, or about weaker notions
of a solution near the point.

## Implementation notes

The cut flow is not shown to have the properties of Theorem 1.1, so the statements for forces
of `NavierStokes.ForceCurl.Gauge` and `NavierStokes.ForceCurl.Viscosity` do not apply to it. The
proofs use the statements for residuals, which ask for no force and no equation. Each statement
exists once, for every viscosity; the statements at viscosity one are the case `ν = 1`, read
without the rescaling (`scaledVelocity_one`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 9.4: the partial sums (9.15); Section 9.5: Proposition 9.9 and the sum (9.21);
  Section 10.1: Proposition 10.1; Section 10.4: the rescaling (10.22).
* P. Constantin, M. Ignatova, V. Vicol, *Regularity of asymptotically axisymmetric solutions to
  the 3D Navier–Stokes equations with analytic forcing*, arXiv:2609.20803.
* B. Ingimarson, I. Kukavica, Q. Xu, *Regularity of asymptotically axisymmetric Navier–Stokes
  flows with rotationally invariant curl of the force*, arXiv:2610.25531. Theorem 1.
* D. Giménez, *A quasianalytic obstruction for flat forcing at the singular point of the OpenAI
  Navier–Stokes construction*, Zenodo, doi:10.5281/zenodo.22925482.
* D. Giménez, *Rotation invariance of the curl of the force replaces analyticity in the
  regularity theorem of Constantin, Ignatova and Vicol*, Zenodo, doi:10.5281/zenodo.23021281.
  Corollaries 3 and 4. For the flows with gaps `NavierStokes.ForceCurl.Viscosity` says what
  these papers give on paper; for the cut flows their hypotheses were not examined.
-/

noncomputable section

namespace NavierStokes.ForceCurl

open Set Filter ProblemStatement CorrectionInitialization
open PhysicalOscillation (point)
open PhysicalResidualJetBounds (residual)
open GappedFlow (Schedule)
open NavierStokes.SpatialCurl (spatialCurl)
open NavierStokesR3.ViscosityScaling (scaledVelocity scaledPressure)
open scoped Topology

variable {B N0 : ℕ} {hN : SelectedCarrierGeometry.geometricThreshold ≤ N0} {a : ℕ → ℕ}

/-! ## The curl of the force of the cut flow in the bands below the last cutoff -/

/-- **The curl of the force of the cut flow below the last cutoff.** Let `4 a_J ≤ 2ⁿ`. At every
point of the plane `z = 0` with `3/4 < t < 1`, `r² < 1/32` and slow time `(1 - t) / Q_n < 2`, the
spatial curl of the force of the stage sum cut after `J` cycles is the spatial curl of the
Navier–Stokes residual of the uncut stage-`J` field. The conditions of
`TruncatedFlow.force_eq_stageResidual` are open, so the force is that residual on a
neighbourhood of the point. There is no condition on the next cutoff.

Why it matters: below the last cutoff the force of the cut flow is the residual of one uncut
stage, and the schedule enters only through `4 a_J ≤ 2ⁿ`. So the lower bound for the curl of
the stages (`exists_curl_ge_near`) applies to the cut flow of every schedule. -/
theorem spatialCurl_truncated_eq_residual (S : Schedule B N0 a) (J : ℕ) {n : ℕ}
    (hlo : 4 * a J ≤ 2 ^ n) {t r : ℝ} (ht34 : 3 / 4 < t) (ht : t < 1) (hr2 : r ^ 2 < 1 / 32)
    (hT : (1 - t) / ChartScales.Q n < 2) (φ : ℝ) :
    spatialCurl (TruncatedFlow.force B N0 hN a J) (point t r φ 0) =
      spatialCurl (residual (StageOscillation.velocity B N0 hN J)
        (StageOscillation.pressure B N0 hN J)) (point t r φ 0) := by
  -- on the plane `z = 0` the similarity scale is `1 - t`, and `a_J (1 - t) < 1/2`
  have hscale :
      (a J : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (point t r φ 0) < 1 / 2 := by
    have h1 : (4 : ℝ) * (a J : ℝ) ≤ 2 ^ n := by exact_mod_cast hlo
    have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 ht.le)
    rw [← GappedFlow.sub_mul_two_pow] at hT
    rw [StageWindow.physicalQ_point ht r φ]
    linarith
  -- the conditions of `TruncatedFlow.force_eq_stageResidual` hold near the point
  have h1 : ∀ᶠ w in 𝓝 (point t r φ 0),
      (a J : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h w < 1 / 2 :=
    (continuousAt_const.mul (TruncatedFlow.physicalQ_continuousAt (w := point t r φ 0)
      ht)).eventually_lt continuousAt_const hscale
  have h2 : ∀ᶠ w : SpaceTime in 𝓝 (point t r φ 0), 3 / 4 < w.1 :=
    continuousAt_const.eventually_lt continuousAt_fst ht34
  have h3 : ∀ᶠ w : SpaceTime in 𝓝 (point t r φ 0), w.1 < 1 :=
    continuousAt_fst.eventually_lt continuousAt_const ht
  have h4 : ∀ᶠ w : SpaceTime in 𝓝 (point t r φ 0), w.2 ∈ SpatialLocalization.plateau :=
    continuousAt_snd (isOpen_plateau.mem_nhds (StageWindow.point_mem_plateau t hr2 φ))
  refine SpatialCurl.spatialCurl_eq_of_eventuallyEq ?_
  filter_upwards [h1, h2, h3, h4] with w hw1 hw2 hw3 hw4
  exact TruncatedFlow.force_eq_stageResidual hN S J hw2 hw3 hw4 hw1

/-- **The curl of the force of the cut flow, from below, in the bands below the last cutoff.**
Above the geometric threshold there is a constant `C ≥ 1`, and for every `J` there is `N`, such
that for EVERY schedule `a` (`GappedFlow.Schedule`) the force of the stage sum cut after `J`
cycles satisfies `CurlLowerAt 1 (TruncatedFlow.force B N0 hN a J) C n` in every band `n ≥ N`
with `4 a_J ≤ 2ⁿ`: there is a point of the plane `z = 0` with `0 < t < 1`, at the scale of band
`n`, where `exp (-C n²) ≤ Q_n^(2 + 2h) ‖curl force‖`, the curl taken in space. The constants `C`
and `N` depend on the budget `B` and the threshold `N0`; `C` does not depend on `J` or on the
schedule, and `N` does not depend on the schedule; neither is evaluated. No gap in the schedule
is asked and there is no condition on the next cutoff, unlike for the full stage sum
(`exists_curl_ge_of_gaps`): the cut sum has no later stages, and the schedule enters only
through the condition `4 a_J ≤ 2ⁿ`. The force is, by definition, the residual at viscosity one
of the cut velocity and the cut pressure. `exists_curl_ge_truncated_viscosity` treats every
viscosity `ν > 0`, with the velocity rescaled to `ν`, and every pressure with `C²` spatial
slices at the times `0 < t < 1`.

Why it matters: after any finite number of correction cycles the force that is left has
nonzero curl at a point of every large band below the last cutoff, for every schedule. Cutting
the construction does not remove the force near the singular point.
Proof idea: `exists_curl_ge_near` at the slow time one gives a point of the band where the curl
of the residual of stage `J` is bounded below. For `4 a_J ≤ 2ⁿ` the force of the cut flow is
that residual near the point (`spatialCurl_truncated_eq_residual`). -/
@[answers truncation : family]
theorem exists_curl_ge_truncated (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ J : ℕ, ∃ N : ℕ, ∀ a : ℕ → ℕ, Schedule B N0 a → ∀ n : ℕ, N ≤ n →
      4 * a J ≤ 2 ^ n → CurlLowerAt 1 (TruncatedFlow.force B N0 hN a J) C n := by
  obtain ⟨N₁, hN₁⟩ := StageWindow.exists_band_neighbourhood
  obtain ⟨C, hC, hall⟩ := exists_curl_ge_near (B := B) hN
  refine ⟨C, hC, fun J ↦ ?_⟩
  -- any slow time will do: the cut sum has no later cutoff
  obtain ⟨Nst, hNst⟩ := hall 1 ⟨by norm_num, by norm_num⟩ 1 one_pos J
  refine ⟨max Nst N₁, fun a S n hn hlo ↦ ?_⟩
  obtain ⟨t, r, θ, ht, hr, -, hT, hρ, hb⟩ := hNst n ((le_max_left _ _).trans hn)
  obtain ⟨ht34, hr2⟩ := hN₁ n ((le_max_right _ _).trans hn) t r ht hr hT hρ.2
  refine ⟨t, r, θ, by linarith, ht, hr, hT, ?_, ?_⟩
  · rwa [Real.sqrt_one, div_one]
  · rw [spatialCurl_truncated_eq_residual S J hlo ht34 ht hr2 hT.2 θ]
    exact hb

/-! ## Every schedule, every viscosity, every pressure with `C²` spatial slices -/

/-- The spatial slices of the rescaled cut pressure at the times `0 < t < 1` are `C²`. -/
private theorem contDiff_scaledPressure_slice (S : Schedule B N0 a) (J : ℕ) {ν : ℝ}
    (hν : 0 < ν) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContDiff ℝ 2 fun y : ℝ^3 ↦ scaledPressure ν (TruncatedFlow.pressure B N0 hN a J) (t, y) :=
  contDiff_slice_of_contDiffOn
    (TruncatedFlow.propertiesAt_scaled (TruncatedFlow.properties hN S J) hν).pressure_smooth ht

/-- **Every schedule, every viscosity, every pressure with `C²` spatial slices: the curl of the
residual of the rescaled cut velocity.** Above the geometric threshold there is a constant
`C ≥ 1`, and for every `J` there is `N`, with the following property. Let `a` be ANY schedule
(`GappedFlow.Schedule`; no gap hypothesis), let `ν > 0`, and write `u_ν` for the velocity of the
stage sum cut after `J` cycles, rescaled by (10.22):
`scaledVelocity ν (TruncatedFlow.velocity B N0 hN a J)`. Then for every band `n ≥ N` with
`4 a_J ≤ 2ⁿ` and EVERY pressure `q` whose spatial slices at the times `0 < t < 1` are `C²` (in
particular every pressure that is smooth before the time one), `CurlLowerAt ν` holds for the
Navier–Stokes residual of `(u_ν, q)` at viscosity `ν`: there is a point of the plane `z = 0` with
`0 < t < 1`, at the scale of band `n` after the dilation by `√ν`, where
`exp (-C n²) ≤ Q_n^(2 + 2h) ‖curl‖`, the curl of this residual taken in space.

The constants `C` and `N` depend on the budget `B` and the threshold `N0`. For fixed `B` and
`N0`, the constant `C` does not depend on `J`, on the schedule, on `ν` or on the pressure, and
`N` depends on `J` only; neither is evaluated. With the rescaled cut pressure the residual is
the rescaled force of the cut flow (`TruncatedFlow.scaled_force_eq_residual`), whose curl is
bounded below by `exists_curl_ge_truncated`; another pressure with `C²` spatial slices changes
the residual by a gradient (`spatialCurl_residual_congr`). The cut velocity is named. The cut
flow is not shown to be a flow of Theorem 1.1: its force is the residual, studied at the times
`t < 1` only. Nothing is said about the full stage sum of the schedule, for which the lower
bound is proved under gap hypotheses that have not been established for the schedule selected
by `NavierStokesR3.breakdown`.

Why it matters: the bound for the cut sums does not depend on the choice of the pressure or on
the viscosity. It is a statement about the cut velocity, for every schedule and every number
of cycles.
Proof idea: `exists_curl_ge_truncated` for the force of the cut flow, the rescaling
(`CurlLowerAt.at_viscosity`), and the invariance of the curl of the residual under a change of
the pressure (`spatialCurl_residual_congr`). -/
@[answers truncation force : family]
theorem exists_curl_ge_truncated_viscosity (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ J : ℕ, ∃ N : ℕ, ∀ a : ℕ → ℕ, Schedule B N0 a → ∀ ν : ℝ, 0 < ν →
      ∀ n : ℕ, N ≤ n → 4 * a J ≤ 2 ^ n → ∀ q : PressureField,
        (∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ 2 fun y : ℝ^3 ↦ q (t, y)) →
        CurlLowerAt ν (fun z ↦ NavierStokesR3.ProblemStatement.navierStokesResidual ν
          (scaledVelocity ν (TruncatedFlow.velocity B N0 hN a J)) q z.1 z.2) C n := by
  obtain ⟨C, hC, hall⟩ := exists_curl_ge_truncated B N0 hN
  refine ⟨C, hC, fun J ↦ ?_⟩
  obtain ⟨N, hband⟩ := hall J
  refine ⟨N, fun a S ν hν n hn hlo q hq ↦ ?_⟩
  -- the rescaled force is the residual of the rescaled cut fields, at every point
  have hforce : scaledVelocity ν (TruncatedFlow.force B N0 hN a J) = fun z ↦
      NavierStokesR3.ProblemStatement.navierStokesResidual ν
        (scaledVelocity ν (TruncatedFlow.velocity B N0 hN a J))
        (scaledPressure ν (TruncatedFlow.pressure B N0 hN a J)) z.1 z.2 :=
    funext fun z ↦ TruncatedFlow.scaled_force_eq_residual hN a J hν z.1 z.2
  have hlow := (hband a S n hn hlo).at_viscosity hν
  rw [hforce] at hlow
  -- another pressure changes the residual by a gradient
  exact hlow.congr fun t ht x ↦ spatialCurl_residual_congr ν _
    (contDiff_scaledPressure_slice S J hν ht).contDiffAt (hq t ht).contDiffAt

/-- **Viscosity one.** The case `ν = 1` of `exists_curl_ge_truncated_viscosity`, stated for the
velocity `TruncatedFlow.velocity B N0 hN a J` of the stage sum cut after `J` cycles itself: the
rescaling to viscosity one is the identity (`scaledVelocity_one`). Above the geometric threshold
there is a constant `C ≥ 1`, and for every `J` there is `N`, such that for EVERY schedule `a`
(`GappedFlow.Schedule`; no gap hypothesis), every band `n ≥ N` with `4 a_J ≤ 2ⁿ` and EVERY
pressure `q` whose spatial slices at the times `0 < t < 1` are `C²`, `CurlLowerAt 1` holds for
the Navier–Stokes residual, at viscosity one, of the cut velocity with the pressure `q`: a point
of the plane `z = 0` with `0 < t < 1` where `exp (-C n²) ≤ Q_n^(2 + 2h) ‖curl‖`. With `q` the cut
pressure the residual is `TruncatedFlow.force B N0 hN a J`, and this is
`exists_curl_ge_truncated`. See `exists_curl_ge_truncated_viscosity` for what the constants
depend on and for what is not proved.

Why it matters: at viscosity one the statement is about the cut velocity itself and reads
without the rescaling.
Proof idea: `exists_curl_ge_truncated_viscosity` at `ν = 1`, where the rescaling is the
identity (`scaledVelocity_one`). -/
theorem exists_curl_ge_truncated_pressure (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ J : ℕ, ∃ N : ℕ, ∀ a : ℕ → ℕ, Schedule B N0 a → ∀ n : ℕ, N ≤ n →
      4 * a J ≤ 2 ^ n → ∀ q : PressureField,
        (∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ 2 fun y : ℝ^3 ↦ q (t, y)) →
        CurlLowerAt 1 (residual (TruncatedFlow.velocity B N0 hN a J) q) C n := by
  obtain ⟨C, hC, hall⟩ := exists_curl_ge_truncated_viscosity B N0 hN
  refine ⟨C, hC, fun J ↦ ?_⟩
  obtain ⟨N, hband⟩ := hall J
  refine ⟨N, fun a S n hn hlo q hq ↦ ?_⟩
  have h := hband a S 1 one_pos n hn hlo q hq
  simp only [scaledVelocity_one, NavierStokesR3.ProblemStatement.residual_at_viscosity_one] at h
  exact h

/-! ## No smooth unforced realization below the singular point -/

/-- **No smooth pressure makes the rescaled cut velocity solve the unforced equations below the
singular point.** For EVERY schedule `a` (`GappedFlow.Schedule`; no gap hypothesis), every `J`,
every viscosity `ν > 0`, every radius `r > 0` and every pressure `q` whose spatial slices are
`C²` at the points of the backward parabolic cylinder of radius `r` below the point `(1, 0)` (in
particular every pressure that is smooth on that cylinder), there is a point of that cylinder
where the Navier–Stokes residual, at viscosity `ν`, of the rescaled cut velocity
`scaledVelocity ν (TruncatedFlow.velocity B N0 hN a J)` with the pressure `q` is not zero. The
spatial curl of the residual of the rescaled cut fields is bounded below at a point of every
large band (`exists_curl_ge_truncated_viscosity`), these points enter every cylinder below
`(1, 0)`, and on a cylinder where the residual with `q` vanished this curl would vanish
(`exists_residual_ne_zero_of_residual_curlLowerAt`). The cut velocity is named. This is not a
statement about a flow of Theorem 1.1, which the cut flow is not shown to be, and not about the
full stage sum of the schedule.

Why it matters: a construction that is cut after finitely many correction cycles still needs
a force near the singular point. With no pressure that has `C²` slices on a backward cylinder
below `(1, 0)` does the cut velocity solve the unforced equations there, for any schedule,
number of cycles and viscosity.
Proof idea: the bound of `exists_curl_ge_truncated_viscosity` for the rescaled cut pressure, in
every band from some band on, and `exists_residual_ne_zero_of_residual_curlLowerAt`. -/
@[answers truncation force : family]
theorem exists_residual_ne_zero_truncated_viscosity (S : Schedule B N0 a) (J : ℕ) {ν : ℝ}
    (hν : 0 < ν) {q : PressureField} {r : ℝ} (hr : 0 < r)
    (hq : ∀ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) r,
      ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ q (w.1, y)) w.2) :
    ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) r,
      NavierStokesR3.ProblemStatement.navierStokesResidual ν
        (scaledVelocity ν (TruncatedFlow.velocity B N0 hN a J)) q w.1 w.2 ≠ 0 := by
  obtain ⟨C, -, hall⟩ := exists_curl_ge_truncated_viscosity B N0 hN
  obtain ⟨N, hband⟩ := hall J
  have hp := fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ contDiff_scaledPressure_slice (hN := hN) S J hν ht
  exact exists_residual_ne_zero_of_residual_curlLowerAt hν hp (n₁ := max N (4 * a J))
    (fun n hn ↦ hband a S ν hν n ((le_max_left _ _).trans hn)
      (((le_max_right _ _).trans hn).trans Nat.lt_two_pow_self.le) _ hp) hr hq

/-- **Viscosity one.** The case `ν = 1` of `exists_residual_ne_zero_truncated_viscosity`, stated
for the cut velocity itself: for EVERY schedule `a` (`GappedFlow.Schedule`; no gap hypothesis),
every `J`, every radius `r > 0` and every pressure `q` whose spatial slices are `C²` at the
points of the backward parabolic cylinder of radius `r` below `(1, 0)` (in particular every
pressure that is smooth on that cylinder), there is a point of that cylinder where the
Navier–Stokes residual, at viscosity one, of the cut velocity `TruncatedFlow.velocity B N0 hN a J`
with the pressure `q` is not zero. With `q` the cut pressure this residual is the force
`TruncatedFlow.force B N0 hN a J`.

Why it matters: at viscosity one the statement is about the cut velocity itself and reads
without the rescaling.
Proof idea: `exists_residual_ne_zero_truncated_viscosity` at `ν = 1`, where the rescaling is
the identity (`scaledVelocity_one`). -/
theorem exists_residual_ne_zero_truncated (S : Schedule B N0 a) (J : ℕ) {q : PressureField}
    {r : ℝ} (hr : 0 < r)
    (hq : ∀ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) r,
      ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ q (w.1, y)) w.2) :
    ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) r,
      residual (TruncatedFlow.velocity B N0 hN a J) q w ≠ 0 := by
  have h := exists_residual_ne_zero_truncated_viscosity (hN := hN) S J one_pos hr hq
  simp only [scaledVelocity_one, NavierStokesR3.ProblemStatement.residual_at_viscosity_one] at h
  exact h

/-- **The rescaled cut velocity is not an unforced local singularity, for any pressure, at
every viscosity.** For EVERY schedule `a` (`GappedFlow.Schedule`; no gap hypothesis), every `J`,
every viscosity `ν > 0`, every pressure `q` and every radius `r`, the velocity of the stage sum
cut after `J` cycles, rescaled by (10.22) to
`scaledVelocity ν (TruncatedFlow.velocity B N0 hN a J)`, with the pressure `q` is not an unforced
local singularity at viscosity `ν` on the backward parabolic cylinder of radius `r` below the
point `(1, 0)` (`NavierStokesR3.Reduction.LocalSingularity`: a radius `r > 0` and fields that are
smooth and divergence free on the cylinder and solve the equations without force there, with
bounded energy in the ball and unbounded speed below the point).

The proof uses three clauses of the definition only: `r > 0`, the pressure is smooth on the
cylinder, and the residual vanishes there (`not_localSingularity_of_exists_residual_ne_zero`).
So this is a corollary of `exists_residual_ne_zero_truncated_viscosity`: no pressure that is
smooth on a backward parabolic cylinder below `(1, 0)` makes the rescaled cut velocity solve the
unforced equations on that cylinder. A bound for the energy of the cut velocity is not proved
(`NavierStokes.TruncatedFlow`), so the cut velocity is not shown to have the energy clause of
the definition, and this statement alone would not exclude that it fails for that reason; the
stronger statement does. The cut velocity is named. This is not a statement about a flow of
Theorem 1.1, which the cut flow is not shown to be, and not about the full stage sum of the
schedule.

Why it matters: it states the result in the terms of the definition of an unforced local
singularity. The construction cut after finitely many cycles is not one, for any pressure. -/
theorem not_localSingularity_truncated_viscosity (S : Schedule B N0 a) (J : ℕ) {ν : ℝ}
    (hν : 0 < ν) (q : PressureField) (r : ℝ) :
    ¬ NavierStokesR3.Reduction.LocalSingularity ν
      (scaledVelocity ν (TruncatedFlow.velocity B N0 hN a J)) q ((1 : ℝ), (0 : ℝ^3)) r :=
  not_localSingularity_of_exists_residual_ne_zero fun hr hq ↦
    exists_residual_ne_zero_truncated_viscosity S J hν hr hq

/-- **The cut velocity is not an unforced local singularity, for any pressure.** The case
`ν = 1` of `not_localSingularity_truncated_viscosity`, stated for the cut velocity itself: for
EVERY schedule `a` (`GappedFlow.Schedule`; no gap hypothesis), every `J`, every pressure `q` and
every radius `r`, the velocity `TruncatedFlow.velocity B N0 hN a J` of the stage sum cut after
`J` cycles, with the pressure `q`, is not an unforced local singularity at viscosity one on the
backward parabolic cylinder of radius `r` below the point `(1, 0)`. As there, the proof uses
three clauses of the definition only (`r > 0`, a pressure that is smooth on the cylinder, a
residual that vanishes there), the energy clause is not proved for the cut velocity, and the
stronger statement is `exists_residual_ne_zero_truncated`. The cut velocity is named; this is
not a statement about a flow of Theorem 1.1 or about the full stage sum of the schedule.

Why it matters: at viscosity one the statement is about the cut velocity itself and reads
without the rescaling. -/
theorem not_localSingularity_truncated (S : Schedule B N0 a) (J : ℕ) (q : PressureField)
    (r : ℝ) :
    ¬ NavierStokesR3.Reduction.LocalSingularity 1 (TruncatedFlow.velocity B N0 hN a J) q
      ((1 : ℝ), (0 : ℝ^3)) r := by
  simpa only [scaledVelocity_one] using
    not_localSingularity_truncated_viscosity (hN := hN) S J one_pos q r

end NavierStokes.ForceCurl
