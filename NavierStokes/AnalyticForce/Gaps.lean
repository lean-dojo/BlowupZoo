/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.AnalyticForce.CurlReduction
import NavierStokes.ForceCurl.Viscosity
import Questions.NavierStokes

/-!
# Schedules with gaps: no force of the velocity is analytic at the point `(1, 0)`

## Motivation

Question `analytic` (Hou's third question, "Could this blowup be built with a real-analytic
force?", thought experiment `analytic-force`): is there a velocity of the construction for
which no smooth pressure gives a force, smooth on space-time, that is real-analytic at the
singular point `(1, 0)`? For the velocity of the construction with a cutoff schedule with gaps,
`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` excludes such a force for every pressure,
force and compact set that give the velocity the properties of Theorem 1.1. This module removes
the restriction to that class: it states the exclusion for the larger class
`NavierStokes.AnalyticForce.IsForce`, every pressure that is smooth before time one and every
force that is smooth on space-time, with the equation for `0 < t < 1`, and no support, energy
or decay condition.

## The idea

The fields of the construction, rescaled to the viscosity `ν`, have a force `f₀` with the properties
of Theorem 1.1. By the lower bound for the curl of the force for schedules with gaps, its spatial
curl is flat at `(1, 0)` and has a positive lower bound, which depends on the band, at one point
with `0 < t < 1` in every late band. These points enter every backward parabolic cylinder below
`(1, 0)`. For `0 < t < 1` the curl of the force does not depend on the pressure. If some force
`f` of the velocity, for any smooth pressure, were real-analytic at `(1, 0)`, the curl of `f₀`
would vanish at the points before time one near `(1, 0)`. This contradicts the lower bound. In
Lean the lower bound is `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` and the vanishing is
`spatialCurl_eq_zero_of_analyticAt`.

## Main results

* **family** `NavierStokes.AnalyticForce.not_analyticAt_of_gaps`: for every schedule with the
  gap hypotheses of `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` (the fields of the
  schedule have the properties of Theorem 1.1 at viscosity one with a force that is flat at
  `(1, 0)`, consecutive scales have a ratio of at least one fixed `γ > 2`, and each scale lies
  above the threshold of its stage), every viscosity `ν > 0` and every pressure `p` and force
  `f` of the rescaled velocity in the sense of `IsForce`, the force `f` is not real-analytic at
  `(1, 0)` as a function of `(t, x)`.
* **construction** `NavierStokes.AnalyticForce.exists_flow_not_analyticAt`: above every lower
  bound and with every prescribed gap function there is a schedule with `Flow` and ratio `3`
  for which the conclusion of the first statement holds at every `ν > 0`. The statement is
  existential: the proof takes a schedule with the hypotheses of the first statement from
  `NavierStokes.GappedFlow.exists_flow_of_gaps`; the statement does not repeat the thresholds.
  So the first statement has instances.

## Relations

Used here: `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` (the lower bound for the curl
on the bands and the flatness of the curl, for the rescaled force of the construction),
`NavierStokes.ForceCurl.CurlLowerAt.frequently` and
`NavierStokes.ForceCurl.exists_mem_cylinder_of_band` (the points of the bands enter every
cylinder below `(1, 0)`), `NavierStokesR3.ViscosityScaling.candidate_at_viscosity` (the rescaled
fields have the properties of Theorem 1.1 at the viscosity `ν`),
`NavierStokes.GappedFlow.exists_flow_of_gaps` (schedules with the gap hypotheses exist), and
from this folder `spatialCurl_eq_zero_of_analyticAt` and `isForce_of_candidate`
(`NavierStokes.AnalyticForce.CurlReduction`).

Generalized here: the clause "the force is not real-analytic at `(1, 0)`" of
`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` is the case of `not_analyticAt_of_gaps` for
the forces with the properties of Theorem 1.1;
`NavierStokes.AnalyticForce.not_analyticAt_of_gaps_of_candidate` in
`NavierStokes.AnalyticForce.Relations` proves this link. For these velocities, at the viscosity
`ν` of the rescaling, the premise of the reductions of
`NavierStokes.AnalyticForce.CurlReduction` and of
`NavierStokes.AnalyticForce.localSingularity_of_analyticAt` is false.

Used later: `NavierStokes.AnalyticForce.Relations`.

## What stays open

The statement is for the schedules with gaps only: the fields of the schedule have the
properties of Theorem 1.1 at viscosity one with a force that is flat at `(1, 0)`, consecutive
scales have a ratio of at least one fixed `γ > 2`, and each scale lies above the threshold of
its stage, which depends on `γ` and is not evaluated. These hypotheses have not been established
for the schedule that the proof of `NavierStokesR3.breakdown` selects, and nothing is proved
here for its fields. Analyticity is meant jointly in `(t, x)`, at the one point `(1, 0)`.
Nothing is said about analyticity in the space variable at a fixed time (see
`NavierStokes.AnalyticForce.Potential`), about a Gevrey class of a force in the sense of
`IsForce`, or about the forces of another velocity: a companion of
`NavierStokes.AnalyticForce.Companion` has another velocity. The lower bound for the curl is not
proved here; it is the theorem of `NavierStokes.ForceCurl`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.AnalyticForce

open NavierStokesR3.ProblemStatement CorrectionInitialization
open NavierStokes.SpatialCurl (spatialCurl)
open NavierStokes.GappedFlow (Flow)
open NavierStokesR3.ViscosityScaling (scaledVelocity)

/-- **Schedules with gaps: no force of the velocity is real-analytic at the point `(1, 0)`, for
every smooth pressure.** Fix the budget `B` and a threshold `N0` above the geometric threshold.
For every ratio `γ > 2` there are thresholds `N J` such that the following holds for every
schedule `a` with `Flow B N0 hN a f₀` for some force `f₀` (the fields of the schedule have the
properties of Theorem 1.1 at viscosity one, with a force that is flat at `(1, 0)`),
`2 ^ (N J) ≤ a_J` and `γ a_J ≤ a_(J+1)`, and for every viscosity `ν > 0`. Let `u` be the velocity
`StageWindow.velocity B N0 hN a` of the schedule, rescaled to the viscosity `ν`. For EVERY
pressure `p` and force `f` of `u` at viscosity `ν` in the sense of `IsForce` (the pressure is
smooth on `[0, 1) × ℝ³`, the force is smooth on space-time, the equation holds for `0 < t < 1`;
no support, energy or decay condition), the force `f` is not real-analytic at `(1, 0)` as a
function of `(t, x)`.

The proof takes the thresholds from `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps`, which
states the exclusion for the forces that give `u` the properties of Theorem 1.1. This is its
corollary for the class `IsForce`, through `spatialCurl_eq_zero_of_analyticAt`: a force that is
real-analytic at `(1, 0)` would make the curl of the force of the construction vanish near
`(1, 0)` before time one, where that theorem bounds it from below on the bands. The statement is
for the schedules with gaps only; these hypotheses have not been established for the schedule
that the proof of `NavierStokesR3.breakdown` selects. Analyticity is jointly in `(t, x)`, at
the one point `(1, 0)`.

Why it matters: for these velocities the question "does some pressure give an analytic force
at the singular point" has the answer no, with no condition beyond smoothness: the pressure is
smooth on `[0, 1) × ℝ³` and the force is smooth on space-time.
Proof idea: an analytic force would make the curl of the force of the construction vanish in a
small cylinder below `(1, 0)`; a point of a late band lies in that cylinder, and the curl is
bounded below there. -/
@[answers analytic : family]
theorem not_analyticAt_of_gaps (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∀ γ : ℝ, 2 < γ → ∃ N : ℕ → ℕ, ∀ (a : ℕ → ℕ) (f₀ : VelocityField),
      Flow B N0 hN a f₀ → (∀ J, 2 ^ N J ≤ a J) → (∀ J, γ * (a J : ℝ) ≤ a (J + 1)) →
      ∀ ν : ℝ, 0 < ν → ∀ (p : PressureField) (f : VelocityField),
        IsForce ν (scaledVelocity ν (StageWindow.velocity B N0 hN a)) p f →
          ¬ AnalyticAt ℝ f ((1 : ℝ), (0 : Space)) := by
  obtain ⟨C, -, hall⟩ := ForceCurl.exists_not_gevreyAt_of_gaps B N0 hN
  intro γ hγ
  obtain ⟨N, hgaps⟩ := hall γ hγ
  refine ⟨N, fun a f₀ F hbig hgap ν hν p f hf ha ↦ ?_⟩
  obtain ⟨K, hc⟩ := F.candidate
  -- the force of the construction, rescaled: it has the properties of Theorem 1.1 at `ν`
  have hcν := NavierStokesR3.ViscosityScaling.candidate_at_viscosity hc hν
  obtain ⟨hbands, hflat, -⟩ := (hgaps a f₀ F hbig hgap ν hν).1 _ _ _ hcν
  -- an analytic force makes the curl of that force vanish near `(1, 0)` before time one
  obtain ⟨r, hr, hzero⟩ :=
    spatialCurl_eq_zero_of_analyticAt (isForce_of_candidate hcν) hflat hf ha
  have hρ : 0 < min r 1 := lt_min hr one_pos
  have hρ1 : min r 1 ≤ 1 := min_le_right _ _
  -- a point of a late band in the cylinder of radius `min r 1`, where the curl is not zero
  obtain ⟨l, w, hw, hb⟩ := ForceCurl.exists_mem_cylinder_of_band
    (P := fun l w ↦ Real.exp (-C * (l : ℝ) ^ 2) ≤ ‖spatialCurl (scaledVelocity ν f₀) w‖)
    SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half
    (mul_nonneg hν.le (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le)
    (ForceCurl.CurlLowerAt.frequently (n₁ := 3 * a 0) hν fun n hn ↦ hbands n
      ((hn.trans_lt Nat.lt_two_pow_self).trans
        (Nat.pow_lt_pow_right one_lt_two n.lt_succ_self))) hρ
  have hwt : 1 - r < w.1 := by
    have h1 : (1 : ℝ) - min r 1 ^ 2 < w.1 := hw.1.1
    have h2 : min r 1 ^ 2 ≤ min r 1 := by nlinarith
    linarith [min_le_left r 1]
  have h0 : spatialCurl (scaledVelocity ν f₀) w = 0 :=
    hzero w.1 w.2 hwt hw.1.2 ((mem_ball_zero_iff.1 hw.2).trans_le (min_le_left r 1))
  rw [h0, norm_zero] at hb
  exact absurd hb (not_le.2 (Real.exp_pos _))

/-- **Schedules with these properties exist.** Above the geometric threshold, for every natural
number `lower` and every gap function `G` there is a schedule `a` of cutoff scales with
`lower ≤ a₀`, `G j (a_j) ≤ a_(j+1)` and `3 a_j ≤ a_(j+1)` for every `j`, whose fields have the
properties of Theorem 1.1 at viscosity one with a force that is flat at `(1, 0)`
(`Flow B N0 hN a f₀` for some `f₀`), such that for every viscosity `ν > 0` no force of the
rescaled velocity in the sense of `IsForce`, with any smooth pressure, is real-analytic at
`(1, 0)` as a function of `(t, x)`. For every `ν > 0` the rescaled pressure and force of the
construction satisfy `IsForce` for the rescaled velocity (`isForce_of_candidate`), so the
statement is not empty.

The schedule is that of `NavierStokes.GappedFlow.exists_flow_of_gaps` at the ratio `3`, above
the thresholds of `not_analyticAt_of_gaps`; the statement does not repeat the thresholds. It is
not claimed to be the schedule that the proof of `NavierStokesR3.breakdown` selects, and the
schedule is not evaluated.

Why it matters: it shows that the hypotheses of `not_analyticAt_of_gaps` can be met.
Proof idea: take the thresholds of `not_analyticAt_of_gaps` at the ratio `3` and a schedule
above them. -/
@[answers analytic : construction]
theorem exists_flow_not_analyticAt (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (lower : ℕ) (G : ℕ → ℕ → ℕ) :
    ∃ a : ℕ → ℕ, lower ≤ a 0 ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧ (∀ j, 3 * a j ≤ a (j + 1)) ∧
      (∃ f₀ : VelocityField, Flow B N0 hN a f₀) ∧
      ∀ ν : ℝ, 0 < ν → ∀ (p : PressureField) (f : VelocityField),
        IsForce ν (scaledVelocity ν (StageWindow.velocity B N0 hN a)) p f →
          ¬ AnalyticAt ℝ f ((1 : ℝ), (0 : Space)) := by
  obtain ⟨N, hgaps⟩ := not_analyticAt_of_gaps B N0 hN 3 (by norm_num)
  obtain ⟨a, hlower, hG, hbig, hgap, f₀, F⟩ :=
    GappedFlow.exists_flow_of_gaps B N0 hN 3 N lower G
  exact ⟨a, hlower, hG, fun j ↦ by exact_mod_cast hgap j, ⟨f₀, F⟩,
    fun ν hν p f hf ↦ hgaps a f₀ F hbig hgap ν hν p f hf⟩

end NavierStokes.AnalyticForce
