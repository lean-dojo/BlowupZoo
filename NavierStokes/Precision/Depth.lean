/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Experiments.Shift
import NavierStokes.LeiRen.HeatExterior
import NavierStokes.Quantitative.Theorem
import NavierStokes.Robustness.SlotScale
import Questions.NavierStokes

/-!
# When this formalization's compact velocity and admissible forces start

## Motivation

Question `zoom` (Hou's fifth question, which also holds the results on the depth of the first
band and on when the motion starts) and the thought experiment `depth` ask: when does the flow
start, how deep is the first pulse band as a function of the free parameters, and what do the
symmetries do to these numbers? This module answers for the named compact fields of this library:
the fields of the proof of Theorem 1.1 summed with a schedule `a` of cutoff scales,
`NavierStokes.StageWindow.velocity B N0 hN a` and `NavierStokes.StageWindow.pressure B N0 hN a`.

The scope, before any conclusion. In these named fields the stage-zero base term also carries the
library cutoff `χ(a₀ q)`; the paper leaves the base term of the sum (9.21) uncut. The start time
`1 - 1 / a₀` that is proved below is a property of these fields, not of every version of the
construction. The scale `a₀` is existential and only bounded below, so no number for the start time
is given. The result does not identify the time at which the first wave starts.

## The idea

Three arguments, one for each part of the question.

The start. Every term of the sum (9.21) carries a cutoff `χ(a_j q)` of the similarity scale `q`,
which is zero for `a_j q ≥ 1`, so the fields are at rest until `1 / a₀` before the singular time
`t = 1` (`NavierStokes.GappedFlow.Schedule.rest`). For the other side look at the origin. There
`q = 1 - t`, and `q` is even in `x`, so its spatial derivative vanishes at the origin: the cut adds
no gradient term to the curl of the potential. The later stages vanish near the origin. So the
velocity at the origin is the cutoff of stage zero times the velocity of the base flow,
`χ(a₀ (1 - t)) j (1 - t)^(-(1/2 + h)) e_z`. For the schedules and the times `t < 1` considered here
the argument `a₀ (1 - t)` is nonnegative, and the cutoff is positive precisely when
`a₀ (1 - t) < 1`. So for `t < 1` the velocity at the origin is not zero precisely when
`1 - 1 / a₀ < t`. A force with the properties of Theorem 1.1 vanishes while velocity and pressure
are at rest, and a flow does not start before its force (uniqueness of the rest state), so every
such force has the same start time.

The depth. Every pulse band `n` satisfies the conditions `LargeBand h M u n`. Its clause `small`
compares the slow scale `n²` with `√M` times `phaseConstant M`, a polynomial of degree four in
`frequencyBound M`, which has degree five in the constant `M`. This gives `n ≥ 32 M^(41/4)`; and
`M ≥ 1 / (2 r₀)` for the slot radius `r₀`.

The symmetries. If a field `g'` vanishes identically at the time `t` exactly when `g` does at the
time `τ t`, for an order isomorphism `τ` of the time axis, then `s` is the start time of `g'`
exactly when `τ s` is the start time of `g`. The rescaling to another viscosity, the parabolic
dilation, the time shift and the affine parabolic retiming about the time one are such changes of
the time variable, when their amplitude and scaling factors are not zero.

## Main results

* **definition** `RestBefore g s`: the field `g` vanishes at every point of every time `t < s`.
* **definition** `IsStart g s`: `s` is the largest time with `RestBefore g s`; it identifies the
  end of the initial rest interval and does not assert activity at every later time; a field has
  at most one start time (`IsGreatest.unique`).
* **definition** `Retimed τ g' g`, for an order isomorphism `τ` of the time axis: `g'` vanishes
  identically at the time `t` exactly when `g` vanishes identically at the time `τ t`.
* **definition** `clockIso hl`: the clock `t ↦ l² (t - 1) + 1` of Corollary 10.6, `l ≠ 0`, as an
  order isomorphism of the time axis.

The statements marked "general lemma" are for arbitrary fields `g : SpaceTime → V`, with no
construction and no equation.
The four instances require nonzero amplitude and spatial scaling factors (the shift has none).

* **general lemma** `isStart_of_ne`: if `s₀ < s₁`, a field at rest before `s₀` that is not zero
  somewhere at every time of `(s₀, s₁)` has the start time `s₀`.
* **general lemma** `Retimed.restBefore_iff`, `Retimed.isStart_iff`: if `Retimed τ g' g`, then `g'`
  is at rest before `s` exactly when `g` is at rest before `τ s`, and `s` is the start time of `g'`
  exactly when `τ s` is the start time of `g`.
* **general lemma** `isStart_rescale`: for `a ≠ 0` and `b ≠ 0`, the spatial rescaling
  `a • g (t, b x)` of (10.22) keeps the start time.
* **general lemma** `isStart_dilate`: for `a ≠ 0` and `l ≠ 0`, the parabolic dilation
  `a • g (l² t, l x)` about the time zero has the start time `s / l²`
  (`IsStart (dilate a l g) s ↔ IsStart g (l² s)`).
* **general lemma** `isStart_later`: the shift `g (d + t, x)` has the start time `s - d`
  (`IsStart (later d g) s ↔ IsStart g (d + s)`).
* **general lemma** `isStart_pull`: for `a ≠ 0` and `l ≠ 0`, the affine parabolic retiming
  `a • g (l² (t - 1) + 1, l x)` about the time one, a compression when `|l| > 1`, has the start
  time `1 - (1 - s) / l²` (`IsStart (pull a l g) s ↔ IsStart g (clock l s)`).

The onset laws combine with the existing theorems on the transformation of a blowup when the
additional hypotheses and the field scalings of those theorems hold
(`NavierStokesR3.blowupAt_dilate` needs `l > 0` and its own amplitudes; the parabolic velocity
`NavierStokesR3.ParabolicScaling.velocity` applies `zeroBefore` before `pull`, a case that is not
treated here). For a flow with start time `s` and singular time `T`: the rescaling (10.22) keeps
`s` and `T`; the dilation about the time zero sends `(s, T)` to `(s / l², T / l²)`, so it keeps the
quiet fraction `s / T` and the active fraction `(T - s) / T` (`div_div_div_cancel_right₀`); a shift
sends `(s, T)` to `(s - d, T - d)` and preserves the active duration `T - s`
(`sub_sub_sub_cancel_right`); it need not preserve the fractions measured from the time zero: the
active fraction becomes `(T - s) / (T - d)`. For the terminal time one, the raw pull sends the
active duration `1 - s` to `(1 - s) / l²` (`NavierStokesR3.ParabolicScaling.one_sub_clock`); when
`s < 1` and `l² ≠ 1`, both this duration and the quiet fraction change.

The statements marked "family" hold for every member of a class that is named in the statement.

* **family** `origin_cut`: for all stage sequences with `ExteriorStages B Nr` and every strictly
  increasing schedule, at every time `t` with `3/4 ≤ t < 1` and `1 - t < Q_Nr` the compact
  velocity at the origin is `χ(a₀ (1 - t)) j (1 - t)^(-(1/2 + h)) e_z`.
* **family** `origin_of_scale`: where also `2 a₀ (1 - t) < 1` the cutoff is one, and the value is
  `j (1 - t)^(-(1/2 + h)) e_z`.
* **family** `pow_le_band`: every band `n` with `LargeBand h M u n`, `M ≥ 1`, has
  `2²⁰ M⁴¹ ≤ n⁴`, that is `n ≥ 32 M^(41/4)`.
* **family** `le_band`: the threshold form: if `1 ≤ M₀ ≤ M` and `N⁴ ≤ 2²⁰ M₀⁴¹`, every band `n`
  with `LargeBand h M u n` has `N ≤ n`.
* **one example** the two `example`s after `le_band`: `M ≥ 4,557,000` gives `n ≥ 5708 × 10⁶⁶`,
  and `M ≥ 816,761,195,712` gives `n ≥ 4 × 10¹²³`.
* **family** `prepared_pow_le`: every band `n` from the threshold of prepared data with slot
  radius `r₀ > 0` has `2²⁰ ≤ (2 r₀)⁴¹ n⁴`, that is `n ≥ 32 (2 r₀)^(-41/4)`; a smaller radius
  raises this necessary lower bound.

The statements marked "construction" concern the selected stages and, from `origin_cut_schedule`
to `isStart_force`, the named fields of every schedule `a` with `GappedFlow.Schedule B N0 a`
(positive, strictly increasing, `1 / a_j < q_big`); the schedule of every flow with
`GappedFlow.Flow` is one (`GappedFlow.Flow.toSchedule`). From `exteriorStages_firstBand` to
`isStart_force` they assume `geometricThreshold ≤ N0`.

* **construction** `exteriorStages_firstBand`: the selected stages satisfy the exterior
  identities throughout the preterminal region outside the active cone with `q < q_big`.
* **construction** `origin_cut_schedule`: the velocity at the origin is
  `χ(a₀ (1 - t)) j (1 - t)^(-(1/2 + h)) e_z` for `1 - 1 / a₀ < t < 1`.
* **construction** `origin`: it is `j (1 - t)^(-(1/2 + h)) e_z` for `1 - 1 / (2 a₀) < t < 1`.
* **construction** `origin_scaled`: for `scaledVelocity ν` it is `√ν j (1 - t)^(-(1/2 + h)) e_z`
  there. This algebraic identity holds for every real `ν`; its reading as the rescaling to the
  viscosity `ν` requires `ν > 0`.
* **construction** `origin_ne_zero`, `origin_ne_zero_iff`: for `t < 1` the velocity at the origin
  is not zero exactly when `1 - 1 / a₀ < t`.
* **construction** `restBefore`: the velocity and the pressure are at rest before `1 - 1 / a₀`.
* **construction** `isStart`, `isStart_scaled`: for EVERY schedule the start time of the velocity
  is `1 - 1 / a₀`, at viscosity one and rescaled to every viscosity `ν > 0`.
* **construction** `isStart_force`: for every schedule and `ν > 0`, EVERY admissible force for
  the named velocity and pressure, rescaled to the viscosity `ν`, has the same start time
  `1 - 1 / a₀`. This identifies the onset; it does not assert a nonzero force at every later
  time.
* **construction** `schedule_of_gaps`: a sequence with `2^n₁ < a₀` and `3 a_j ≤ a_(j+1)` is a
  schedule.
* **construction** `breakdown_isStart`: so the schedules of
  `NavierStokesR3.breakdown_quantitative` with `lower > 2^n₁` have a velocity and forces that
  start at `1 - 1 / a₀`, at every viscosity. This is an existence statement for the selected
  budget and threshold; `a₀` is not evaluated.
* **construction** `firstBand_pow_le`: the first band `n₁` of the construction has
  `2²⁰ ≤ (2 r₀)⁴¹ n₁⁴`, with `r₀` the radius of its slot system.

## Relations

Earlier results that the proofs use. For the start: `NavierStokes.GappedFlow.Schedule.rest` (the
lower side; `restBefore` states it with `RestBefore`),
`LeiRen.HeatExterior.mem_exteriorDomain_of_scale`, `StageWindow.physicalQ_of_plane`,
`AxisPreservation.potentialSum_eq_first_near`,
`TailGaugePotential.entranceAlignedPotential_sameCurl`, `AnnularSlowBase.origin`,
`SmoothCutoffs.cutoff_support`, `SmoothCutoffs.cutoff_zero_of_one_le`,
`NavierStokesR3.coordinateVector_ne_zero`; for the force
`NavierStokesR3.ProblemStatement.CandidateProperties.force_eq_zero_of_rest` and
`Experiments.Shift.velocity_eq_zero_of_force`; for the existence statement
`NavierStokesR3.breakdown_quantitative`. For the depth: `SlotScale.scale_ge` (the slow scale of a
large band, `1024 √M M²⁰ ≤ n²`, from the clause `small` through `FirstBand.scale_lower` and
`SlotScale.pow_five_le_frequencyBound`) and the fields `large`, `one_le_M`, `length_bound` of
`PrimaryGeometryAssembly.Prepared`. For the symmetries: the definitions
`NavierStokesR3.ViscosityScaling.rescale`, `NavierStokesR3.dilate`,
`NavierStokesR3.Reduction.later`, `NavierStokesR3.ParabolicScaling.pull` and
`NavierStokesR3.ParabolicScaling.clock`.

Older statements that are special cases or weaker forms. `CriticalNorms.exists_velocity_origin`
gives the formula of `origin_of_scale` at every time after an existential threshold below one; that
link is not proved here as a corollary. `GappedFlow.Flow.origin` is `origin` with an existential
time: the `example` after `origin` derives its conclusion with the witness `T = 1 - 1 / (2 a₀)`.
`GappedFlow.Schedule.rest`, `GappedFlow.Flow.rest` and the field `rest` of
`NavierStokesR3.QuantitativeProperties` give rest before `1 - 1 / a₀`, which is one direction only:
it is the lower half of `isStart` and cannot by itself give the exact onset.
`Experiments.Orders.band_ge` and `LeiRen.SlotDepth.band_lower` are instances of `le_band`: the two
`example`s after it. `SelectedCandidateAssembly.exteriorStages`, for the residual band, is the
restriction of `exteriorStages_firstBand` to the smaller domain `q < q_big / 2`: the `example`
after it. `exteriorStages_firstBand` repeats the proof of that theorem on the larger domain; the
clean fix is to prove the stronger statement in `NavierStokes.Actual.Iteration.Candidate.Assembly`
and to derive the old one by restriction. A public `ExteriorStages.mono` would remove the five
repeated restrictions of the `example`.

Corollaries inside the file. `origin_of_scale` of `origin_cut`; `origin_cut_schedule` of
`origin_cut` and `exteriorStages_firstBand`; `origin` of `origin_of_scale`; `origin_scaled` of
`origin`; `origin_ne_zero` of `origin_cut_schedule`; `origin_ne_zero_iff` of `origin_ne_zero`,
`GappedFlow.Schedule.rest` and `origin_cut`; `isStart` of `isStart_of_ne` and `origin_ne_zero`;
`isStart_scaled` of `isStart` and `isStart_rescale`; `breakdown_isStart` of `schedule_of_gaps`,
`isStart_scaled` and `isStart_force`; `pow_le_band` is the square of `SlotScale.scale_ge`, a
statement without the root; `le_band` and `prepared_pow_le` of `pow_le_band`; `firstBand_pow_le` of
`prepared_pow_le`; the four laws `isStart_rescale`, `isStart_dilate`, `isStart_later`,
`isStart_pull` of `Retimed.isStart_iff`.

Further lemmas of other modules: `localized_eq_raw` of `NavierStokes.Local.Angular.Growth` in
`origin_cut` (on the spatial plateau after the time `3/4` the localization multipliers are one; the
summation cutoffs remain present); `initial_exterior`, `positive_exterior`, `potentialStages_zero`
and `pressureStages_zero` of `NavierStokes.Actual.Iteration.Candidate.Assembly` in
`exteriorStages_firstBand`.

Other modules of this folder. `NavierStokes.Precision.Exponent`, which this module does not import
and which does not import this module, has `Exponent.time_left_lt`: for every flow with
`RefinedProperties`, a time `t < 1` at which the velocity or the pressure is not zero has
`1 - t < 2^(-5 × 10⁶⁹)`. It also shows that such a time exists, from `RefinedProperties.typeII`.
`origin_ne_zero` is the explicit form for the named fields: every time of `(1 - 1 / a₀, 1)` is such
a time.

## What stays open

The scale `a₀` is not evaluated. It is bounded below (`1 / a₀ < q_big = 2^(-n₁)` with `n₁` the
first band, `GappedFlow.Schedule.small`). Schedules that have a force exist with `a₀` above any
requested lower bound (`NavierStokesR3.breakdown_quantitative`); no exact prescribed value is
supplied and no upper bound for the `a₀` of a schedule that has a force is proved, so no number for
the start time is given. For the pressure only the lower side is known (`restBefore`): it is not
shown to be nonzero after `1 - 1 / a₀`. The value at the origin is the value of the cut base flow:
nothing is said here about the time at which the first wave starts. `isStart_force` identifies the
onset of the force and does not assert a nonzero force at every later time; its forces are the
forces with the properties of Theorem 1.1 for the named velocity and the named pressure, at a
viscosity `ν > 0`, and the statement uses the uniqueness of the rest state
(`Experiments.Shift.velocity_eq_zero_of_force`). The bounds for the first band are lower bounds; no
upper bound for the first band is proved. For stage sequences other than those of the construction
only `origin_cut` and `origin_of_scale` are proved. The onset law for the parabolic velocity
`NavierStokesR3.ParabolicScaling.velocity`, which applies `zeroBefore` before `pull`, is not
derived. `exteriorStages_firstBand` stays a repeated proof until the stronger statement is proved
in `NavierStokes.Actual.Iteration.Candidate.Assembly`.

Which numbers belong to the construction. None of the numbers of this file is a property of every
version of the construction. The start time `1 - 1 / a₀` belongs to this formalization: the library
cuts the base term of (9.21) with `χ(a₀ q)`, where the paper leaves the base term uncut and has
rest on an initial time interval `[0, 1 - τ₀]` (Section 3.5; Proposition 10.1, (10.2); see the
module docstrings of `NavierStokes.Quantitative.Theorem` and `NavierStokes.Robustness.Theorem`).
The cutoff's nonzero locus is `(-1, 1)` (`SmoothCutoffs.cutoff_support`); its topological support
is `[-1, 1]`. The time `1 - 1 / (2 a₀)` of `origin` comes from the inner radius `1/2` of that
cutoff, and the time `3/4` of `origin_cut` from the time localization of the library. The exponent
`41/4` comes from `frequencyBound M`, of degree five in `M`, and `phaseConstant M`, of degree four
in `frequencyBound M` and degree twenty in `M`, and from the constant `M` of this formalization, a
maximum that contains `1 / (2 r₀)`. The default selected slot system satisfies the radius upper
bound `r₀ < 1.0973 × 10⁻⁷`, which comes from the `2250` colours and the slot centres of
`NavierStokes.SlotRadius`, and gives `5.7 × 10⁶⁹`. The larger band bound `4 × 10¹²³` applies to
prepared data using the explicit slot radius `1 / 1,633,522,391,424` of
`NavierStokes.LeiRen.ExplicitSlots`; this module does not replace the selected slot system with
that system. The other known lower bound for the bands, `n ≥ 8 / h`, comes from the clause
`epsilon` of `LargeBand` (`Experiments.Thresholds.eight_le_of_largeBand`) and is not restated here.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.9, Step 2: the sum (9.21); Proposition 10.1; Section 10.4: the rescaling
  (10.22); Section 6.1: the band scales.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.Precision.Depth

open ProblemStatement CorrectionInitialization BasePhaseGeometry
open GappedFlow (Schedule)
open NavierStokesR3.ViscosityScaling (rescale scaledVelocity scaledPressure)
open NavierStokesR3.Reduction (later)
open NavierStokesR3 (dilate)

/-! ### Fields at rest before a time -/

section Rest

variable {V W : Type*}

/-- The field `g` vanishes at every point of every time before `s`. -/
def RestBefore [Zero V] (g : SpaceTime → V) (s : ℝ) : Prop :=
  ∀ t : ℝ, t < s → ∀ x : Space, g (t, x) = 0

/-- `s` is the start time of the field `g`: `g` vanishes at every time before `s`, and `s` is the
largest time with this property. `IsStart g s` does not assert `g (s, x) ≠ 0` or activity at every
later time; it identifies the end of the initial rest interval. A field has at most one start time
(`IsGreatest.unique`). A field that vanishes identically has no start time, and neither has a field
that is not zero at arbitrarily early times. -/
def IsStart [Zero V] (g : SpaceTime → V) (s : ℝ) : Prop :=
  IsGreatest {r : ℝ | RestBefore g r} s

/-- **A criterion for the start time (all fields).** If the field `g` is at rest before `s₀`, and
at every time of `(s₀, s₁)`, `s₀ < s₁`, it is not zero at some point, then `s₀` is the start time
of `g`. Why it matters: one nonzero value at each later time pins the start time exactly. Proof
idea: if `g` were at rest before a later time `s`, a time between `s₀` and `min s s₁` would carry a
nonzero value. -/
theorem isStart_of_ne [Zero V] {g : SpaceTime → V} {s₀ s₁ : ℝ} (h01 : s₀ < s₁)
    (h0 : RestBefore g s₀) (hne : ∀ t : ℝ, s₀ < t → t < s₁ → ∃ x : Space, g (t, x) ≠ 0) :
    IsStart g s₀ := by
  refine ⟨h0, fun s hs ↦ ?_⟩
  by_contra hcon
  obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min (not_le.1 hcon) h01)
  obtain ⟨x, hx⟩ := hne t ht1 (ht2.trans_le (min_le_right _ _))
  exact hx (hs t (ht2.trans_le (min_le_left _ _)) x)

/-- `Retimed τ g' g`, for an order isomorphism `τ` of the time axis: the field `g'` vanishes
at every point of the time `t` exactly when the field `g` vanishes at every point of the time
`τ t`. The rescaling (10.22), the parabolic dilation, the time shift and the compression about
the time one are instances (`retimed_rescale`, `retimed_dilate`, `retimed_later`,
`retimed_pull`). -/
def Retimed [Zero V] [Zero W] (τ : ℝ ≃o ℝ) (g' : SpaceTime → W) (g : SpaceTime → V) : Prop :=
  ∀ t : ℝ, (∀ x : Space, g' (t, x) = 0) ↔ ∀ x : Space, g (τ t, x) = 0

/-- **Rest under a change of time (all fields).** If `Retimed τ g' g`, then `g'` is at rest before
`s` exactly when `g` is at rest before `τ s`. Why it matters: it is the one statement behind the
four symmetry laws. Proof idea: `τ` is a bijection of the time axis that keeps the order, so the
times before `s` correspond to the times before `τ s`. -/
theorem Retimed.restBefore_iff [Zero V] [Zero W] {τ : ℝ ≃o ℝ} {g' : SpaceTime → W}
    {g : SpaceTime → V} (h : Retimed τ g' g) (s : ℝ) :
    RestBefore g' s ↔ RestBefore g (τ s) := by
  constructor
  · intro hs t ht
    have h1 : τ.symm t < s := by
      rw [← τ.lt_iff_lt, τ.apply_symm_apply]
      exact ht
    have h2 := (h (τ.symm t)).1 (hs _ h1)
    rwa [τ.apply_symm_apply] at h2
  · intro hs t ht
    exact (h t).2 (hs (τ t) (τ.lt_iff_lt.2 ht))

/-- **The start time under a change of time (all fields).** If `Retimed τ g' g`, then `s` is the
start time of `g'` exactly when `τ s` is the start time of `g`. Why it matters: a symmetry that
changes the time variable moves the start time by the same change, so the laws for the rescaling,
the dilation, the shift and the compression are one-line instances. Proof idea:
`Retimed.restBefore_iff` carries the set of times before which the field is at rest to its image
under `τ`, and `τ` keeps the order, hence the greatest element. -/
@[answers zoom : lemma]
theorem Retimed.isStart_iff [Zero V] [Zero W] {τ : ℝ ≃o ℝ} {g' : SpaceTime → W}
    {g : SpaceTime → V} (h : Retimed τ g' g) (s : ℝ) : IsStart g' s ↔ IsStart g (τ s) := by
  constructor
  · rintro ⟨hs, hmax⟩
    refine ⟨(h.restBefore_iff s).1 hs, fun r hr ↦ ?_⟩
    have hr' : RestBefore g (τ (τ.symm r)) := by
      rw [τ.apply_symm_apply]
      exact hr
    have h3 := τ.monotone (hmax ((h.restBefore_iff _).2 hr'))
    rwa [τ.apply_symm_apply] at h3
  · rintro ⟨hs, hmax⟩
    exact ⟨(h.restBefore_iff s).2 hs,
      fun r hr ↦ τ.le_iff_le.1 (hmax ((h.restBefore_iff r).1 hr))⟩

/-- For `a ≠ 0` and `b ≠ 0`, the function `x ↦ a • k (b • x)` vanishes identically exactly when
`k` does. -/
theorem forall_smul_eq_zero_iff [AddCommGroup V] [Module ℝ V] {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) (k : Space → V) : (∀ x : Space, a • k (b • x) = 0) ↔ ∀ x : Space, k x = 0 := by
  constructor
  · intro h x
    have h1 := h (b⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hb, one_smul] at h1
    have h2 : a⁻¹ • a • k x = a⁻¹ • (0 : V) := congrArg (a⁻¹ • ·) h1
    rwa [inv_smul_smul₀ ha, smul_zero] at h2
  · intro h x
    rw [h, smul_zero]

/-- The spatial rescaling `a • g (t, b x)` of (10.22), `a ≠ 0`, `b ≠ 0`, does not change the
times at which a field vanishes identically. -/
theorem retimed_rescale [AddCommGroup V] [Module ℝ V] {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (g : SpaceTime → V) : Retimed (OrderIso.refl ℝ) (rescale a b g) g :=
  fun t ↦ forall_smul_eq_zero_iff ha hb fun x ↦ g (t, x)

/-- The parabolic dilation `a • g (l² t, l x)`, `a ≠ 0`, `l ≠ 0`, vanishes identically at the
time `t` exactly when `g` does at the time `l² t`. -/
theorem retimed_dilate [AddCommGroup V] [Module ℝ V] {a l : ℝ} (ha : a ≠ 0) (hl : l ≠ 0)
    (g : SpaceTime → V) :
    Retimed (OrderIso.mulLeft₀ (l ^ 2) (sq_pos_iff.2 hl)) (dilate a l g) g :=
  fun t ↦ forall_smul_eq_zero_iff ha hl fun x ↦ g (l ^ 2 * t, x)

/-- The shifted field `g (d + t, x)` vanishes identically at the time `t` exactly when `g` does
at the time `d + t`. -/
theorem retimed_later [Zero V] (d : ℝ) (g : SpaceTime → V) :
    Retimed (OrderIso.addLeft d) (later d g) g :=
  fun _ ↦ Iff.rfl

/-- The clock `t ↦ l² (t - 1) + 1` of Corollary 10.6 (`NavierStokesR3.ParabolicScaling.clock`)
as an order isomorphism of the time axis, for `l ≠ 0`. -/
def clockIso {l : ℝ} (hl : l ≠ 0) : ℝ ≃o ℝ :=
  (OrderIso.subRight (1 : ℝ)).trans
    ((OrderIso.mulLeft₀ (l ^ 2) (sq_pos_iff.2 hl)).trans (OrderIso.addRight 1))

/-- The compression `a • g (l² (t - 1) + 1, l x)` about the time one, `a ≠ 0`, `l ≠ 0`, vanishes
identically at the time `t` exactly when `g` does at the time `l² (t - 1) + 1`. -/
theorem retimed_pull [AddCommGroup V] [Module ℝ V] {a l : ℝ} (ha : a ≠ 0) (hl : l ≠ 0)
    (g : SpaceTime → V) : Retimed (clockIso hl) (NavierStokesR3.ParabolicScaling.pull a l g) g :=
  fun t ↦ forall_smul_eq_zero_iff ha hl fun x ↦ g (NavierStokesR3.ParabolicScaling.clock l t, x)

/-- **The rescaling (10.22) keeps the start time (all fields).** For `a ≠ 0` and `b ≠ 0`, `s` is
the start time of `a • g (t, b x)` exactly when it is the start time of `g`. The velocity, the
pressure and the force rescaled to a viscosity `ν > 0` are instances (`scaledVelocity`,
`scaledPressure`). Why it matters: the start time is the same at every viscosity. Proof idea: the
instance `retimed_rescale` of `Retimed.isStart_iff`, with the identity as change of time. -/
@[answers zoom : lemma]
theorem isStart_rescale [AddCommGroup V] [Module ℝ V] {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (g : SpaceTime → V) (s : ℝ) : IsStart (rescale a b g) s ↔ IsStart g s :=
  (retimed_rescale ha hb g).isStart_iff s

/-- **The parabolic dilation divides the start time by `l²` (all fields).** For `a ≠ 0` and
`l ≠ 0`, `s` is the start time of `a • g (l² t, l x)` exactly when `l² s` is the start time of `g`.
Why it matters: where `NavierStokesR3.blowupAt_dilate` applies (`l > 0`, with its amplitudes), the
singular time is divided by `l²` too, so the ratio of the start time to the singular time is kept
by the scaling symmetry of the equations. Proof idea: the instance `retimed_dilate` of
`Retimed.isStart_iff`, with `t ↦ l² t` as change of time. -/
@[answers zoom : lemma]
theorem isStart_dilate [AddCommGroup V] [Module ℝ V] {a l : ℝ} (ha : a ≠ 0) (hl : l ≠ 0)
    (g : SpaceTime → V) (s : ℝ) : IsStart (dilate a l g) s ↔ IsStart g (l ^ 2 * s) :=
  (retimed_dilate ha hl g).isStart_iff s

/-- **A time shift moves the start time by the shift (all fields).** `s` is the start time of
`g (d + t, x)` exactly when `d + s` is the start time of `g`. Why it matters: a shift sends the
start time and the singular time `(s, T)` to `(s - d, T - d)` and preserves the active duration; it
need not preserve the fractions measured from the time zero. Proof idea: the instance
`retimed_later` of `Retimed.isStart_iff`, with `t ↦ d + t` as change of time. -/
@[answers zoom : lemma]
theorem isStart_later [Zero V] (d : ℝ) (g : SpaceTime → V) (s : ℝ) :
    IsStart (later d g) s ↔ IsStart g (d + s) :=
  (retimed_later d g).isStart_iff s

/-- **The affine parabolic retiming about the time one (all fields).** For `a ≠ 0` and `l ≠ 0`, `s`
is the start time of `a • g (l² (t - 1) + 1, l x)` exactly when `l² (s - 1) + 1` is the start time
of `g`. The time one is fixed and `1 - (l² (s - 1) + 1) = l² (1 - s)`
(`NavierStokesR3.ParabolicScaling.one_sub_clock`). Why it matters: for the terminal time one the
raw pull sends the active duration `1 - s` to `(1 - s) / l²`; when `s < 1` and `l² ≠ 1`, both this
duration and the quiet fraction change. The parabolic velocity
`NavierStokesR3.ParabolicScaling.velocity` applies `zeroBefore` before `pull`; that case is not
treated here. Proof idea: the instance `retimed_pull` of `Retimed.isStart_iff`, with the clock as
change of time. -/
@[answers zoom : lemma]
theorem isStart_pull [AddCommGroup V] [Module ℝ V] {a l : ℝ} (ha : a ≠ 0) (hl : l ≠ 0)
    (g : SpaceTime → V) (s : ℝ) :
    IsStart (NavierStokesR3.ParabolicScaling.pull a l g) s ↔
      IsStart g (NavierStokesR3.ParabolicScaling.clock l s) :=
  (retimed_pull ha hl g).isStart_iff s

end Rest

/-! ### The velocity at the origin, with explicit conditions -/

section Stages

open NavierStokes.LocalAngularGrowth (localized_eq_raw)

variable {B Nr : ℕ} {A D : ℕ → VelocityField} {P : ℕ → PressureField} {a : ℕ → ℕ}

/-- The similarity scale `q (τ, z)` is even in the axial variable `z`. -/
private theorem coordinateQ_neg {b T : ℝ} (hb : 0 < b) (hb1 : b < 1) (hT : 0 < T) (z : ℝ) :
    SimilarityCoordinates.coordinateQ b (T, -z) = SimilarityCoordinates.coordinateQ b (T, z) := by
  obtain ⟨hq, he⟩ := SimilarityCoordinates.coordinateQ_spec hb hb1 (p := (T, -z)) hT
  refine SimilarityCoordinates.eq_coordinateQ hb hb1 (p := (T, z)) hT hq ?_
  simpa only [SimilarityCoordinates.forwardScalar, neg_sq] using he

/-- At the origin the spatial derivative of the similarity scale is zero, at every time
`t < 1`: the scale is differentiable and even in `x`. -/
private theorem hasFDerivAt_physicalQ_origin {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {t : ℝ}
    (ht : t < 1) :
    HasFDerivAt (fun y : ℝ^3 ↦ PhysicalWaveSum.physicalQ h (t, y)) (0 : ℝ^3 →L[ℝ] ℝ) 0 := by
  have hpre : ((t, 0) : SpaceTime) ∈ PhysicalWaveSum.preterminal := ht
  -- The scale is differentiable in `x` at the origin.
  have hd : DifferentiableAt ℝ (fun y : ℝ^3 ↦ PhysicalWaveSum.physicalQ h (t, y)) 0 :=
    ((PhysicalWaveSum.physicalQ_smoothAt hh hh1 hpre).differentiableAt (by simp)).comp
      (0 : ℝ^3) ((differentiableAt_const t).prodMk differentiableAt_id)
  -- It is even in `x`: it depends on `x` through the square of the axial coordinate.
  have hev : (fun y : ℝ^3 ↦ PhysicalWaveSum.physicalQ h (t, -y)) =
      fun y ↦ PhysicalWaveSum.physicalQ h (t, y) := by
    funext y
    change SimilarityCoordinates.coordinateQ (2 * h) (1 - t, -(y 2)) =
      SimilarityCoordinates.coordinateQ (2 * h) (1 - t, y 2)
    exact coordinateQ_neg (by linarith) (by linarith) (sub_pos.2 ht) _
  -- The derivative `L` at the origin is also the derivative of the reflected function, `-L`.
  obtain ⟨L, hL⟩ := hd
  have hL' : HasFDerivAt (fun y : ℝ^3 ↦ PhysicalWaveSum.physicalQ h (t, y)) L (-(0 : ℝ^3)) := by
    rw [neg_zero]
    exact hL
  have hcomp : HasFDerivAt (fun y : ℝ^3 ↦ PhysicalWaveSum.physicalQ h (t, -y))
      (L.comp (-ContinuousLinearMap.id ℝ ℝ^3)) 0 :=
    hL'.comp (0 : ℝ^3) (hasFDerivAt_id (0 : ℝ^3)).neg
  rw [hev] at hcomp
  have hneg : L.comp (-ContinuousLinearMap.id ℝ ℝ^3) = -L := by
    ext v
    simp
  have e : -L = L := hneg.symm.trans (hcomp.unique hL)
  -- So `2 L = 0`.
  have h2 : (2 : ℝ) • L = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← e]
    exact neg_add_cancel L
  rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero] at hL
  exact hL

/-- **The compact velocity at the origin (family).** For stage sequences with `ExteriorStages B Nr`
and every strictly increasing schedule `a`, at every time `t` with `3/4 ≤ t < 1` and
`1 - t < Q_Nr`, the compact velocity built from the cut sums is
`χ(a₀ (1 - t)) j (1 - t)^(-(1/2 + h)) e_z` at the origin: the cutoff of stage zero times the
velocity of the base flow, with `h` the exponent and `j` the axis amplitude of the selected
profile. No condition on `a₀ (1 - t)` is needed. Why it matters: the formula holds through the zone
where the cutoff is between zero and one, and that pins the start time. Proof idea: near the origin
the later stages vanish (`ExteriorStages`) and the cut sum is the cutoff times the base potential;
the similarity scale is even in `x`, so the cutoff has zero spatial derivative at the origin and
the curl of the product is the cutoff times the curl of the base potential, which is
`AnnularSlowBase.origin`. -/
@[answers zoom : family]
theorem origin_cut (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P) (hmono : StrictMono a)
    {t : ℝ} (ht34 : 3 / 4 ≤ t) (ht : t < 1) (hQ : 1 - t < ChartScales.Q Nr) :
    R3CompactCandidate.velocity
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, 0) =
      (SmoothCutoffs.cutoff ((a 0 : ℝ) * (1 - t)) *
        (SelectedPrimary.nominal.axis.j * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h)))) •
        coordinateVector 2 := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  -- At the origin `q = 1 - t`; the origin is off the active cone, in the exterior domain.
  have hq : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, (0 : ℝ^3)) = 1 - t :=
    StageWindow.physicalQ_of_plane hh hh1 ht (by simp)
  have hX : AxisymmetricFields.radialEnergy (0 : ℝ^3) <
      NominalConeAssembly.activeLeft SelectedPrimary.nominal *
        PhysicalWaveSum.physicalQ SelectedPrimary.h (t, (0 : ℝ^3)) := by
    have h0 : AxisymmetricFields.radialEnergy (0 : ℝ^3) = 0 := by
      simp [AxisymmetricFields.radialEnergy]
    rw [hq, h0]
    exact mul_pos (NominalConeAssembly.activeLeft_pos SelectedPrimary.nominal) (sub_pos.2 ht)
  have hw : ((t, 0) : SpaceTime) ∈ SelectedExteriorPrefix.exteriorDomain Nr :=
    LeiRen.HeatExterior.mem_exteriorDomain_of_scale ht (hq.trans_lt hQ) (Or.inl hX)
  have hpre : ((t, 0) : SpaceTime) ∈ PhysicalWaveSum.preterminal := ht
  have hat : Tendsto (fun j ↦ ((a j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  -- Near the origin the later stages vanish: the cut sum is the cutoff times the base potential.
  have hzero : ∀ j : ℕ, j ≠ 0 → A j =ᶠ[𝓝 ((t, 0) : SpaceTime)] fun _ ↦ 0 := by
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact SelectedExteriorPrefix.eqOn_exterior_germ (E.potential_succ k) hw
  have hcut : SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h) A =ᶠ[𝓝 ((t, 0) : SpaceTime)]
      fun y ↦ SmoothCutoffs.cutoff ((a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h y) •
        TailGaugePotential.entranceAlignedPotential SelectedPrimary.certificate
          SelectedPrimary.modulation SelectedPrimary.upper B y := by
    filter_upwards [AxisPreservation.potentialSum_eq_first_near hat
      (PhysicalWaveSum.physicalQ_smoothAt hh hh1 hpre).continuousAt
      (PhysicalWaveSum.physicalQ_pos hh hh1 hpre) hzero,
      SelectedExteriorPrefix.eqOn_exterior_germ E.potential_zero hw] with y h1 h2
    simp only [h1, SolenoidalDiagonal.cutStage, SmoothCutoffs.scaledCutoff, h2]
  -- The direct stages vanish at the origin.
  have hD : SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h) D (t, 0) = 0 := by
    have hz (j : ℕ) : D j (t, 0) = 0 := E.direct_zero j hw
    simp only [SolenoidalDiagonal.potentialSum, SolenoidalDiagonal.cutStage, hz, smul_zero,
      tsum_zero]
  -- The cutoff factor has zero spatial derivative at the origin.
  have hφ : HasFDerivAt (fun y : ℝ^3 ↦ SmoothCutoffs.cutoff
      ((a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, y))) (0 : ℝ^3 →L[ℝ] ℝ) 0 :=
    (((SmoothCutoffs.cutoff_contDiff.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt
      (0 : ℝ^3) ((hasFDerivAt_physicalQ_origin hh hh1 ht).const_mul (a 0 : ℝ))).congr_fderiv
      (by simp)
  -- The base potential is differentiable in `x` at the origin.
  have hpast : ((t, 0) : SpaceTime) ∈ BaseResidual.past := ⟨ht, Set.mem_univ _⟩
  have hAd : DifferentiableAt ℝ (fun y : ℝ^3 ↦ TailGaugePotential.entranceAlignedPotential
      SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B (t, y)) 0 :=
    (((TailGaugePotential.entranceAlignedPotential_smooth SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B).contDiffAt
      (BaseResidual.past_isOpen.mem_nhds hpast)).differentiableAt (by simp)).comp
      (0 : ℝ^3) ((differentiableAt_const t).prodMk differentiableAt_id)
  -- Product rule: the derivative of the product is the cutoff times that of the potential.
  have hprod : HasFDerivAt (fun y : ℝ^3 ↦ SmoothCutoffs.cutoff
      ((a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, y)) •
      TailGaugePotential.entranceAlignedPotential SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper B (t, y))
      (SmoothCutoffs.cutoff ((a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, 0)) •
        fderiv ℝ (fun y : ℝ^3 ↦ TailGaugePotential.entranceAlignedPotential
          SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B (t, y)) 0 +
        (0 : ℝ^3 →L[ℝ] ℝ).smulRight (TailGaugePotential.entranceAlignedPotential
          SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B (t, 0)))
      0 :=
    hφ.smul hAd.hasFDerivAt
  -- The curl of the base potential at the origin is the velocity of the base flow there.
  have hbase : Core.SpatialCurl.curlLinear (fderiv ℝ (fun y : ℝ^3 ↦
      TailGaugePotential.entranceAlignedPotential SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper B (t, y)) 0) =
      (SelectedPrimary.nominal.axis.j * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h))) •
        coordinateVector 2 := by
    have h1 := TailGaugePotential.entranceAlignedPotential_sameCurl SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B (w := (t, 0)) ht
    rw [AnnularSlowBase.origin _ _ _ _ ht, mul_comm] at h1
    exact h1
  -- After the time `3/4`, on the plateau, the compact velocity is the curl of the cut sum plus
  -- the direct sum.
  rw [localized_eq_raw ht34 SpatialLocalization.zero_mem_plateau]
  change SpatialCurl.spatialCurl (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h) A) (t, 0) +
    SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h) D (t, 0) = _
  rw [hD, add_zero, SpatialCurl.spatialCurl_eq_of_eventuallyEq hcut]
  change Core.SpatialCurl.curlLinear (fderiv ℝ (fun y : ℝ^3 ↦ SmoothCutoffs.cutoff
      ((a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, y)) •
      TailGaugePotential.entranceAlignedPotential SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper B (t, y)) 0) = _
  rw [hprod.fderiv, ContinuousLinearMap.zero_smulRight, add_zero, map_smul, hbase, hq, smul_smul]

/-- **The compact velocity at the origin where the first cutoff is one (family).** For stage
sequences with `ExteriorStages B Nr` and every strictly increasing schedule `a`, at every time `t`
with `3/4 ≤ t < 1`, `1 - t < Q_Nr` and `2 a₀ (1 - t) < 1`, the compact velocity built from the cut
sums is `j (1 - t)^(-(1/2 + h)) e_z` at the origin. Why it matters:
`CriticalNorms.exists_velocity_origin` gives the corresponding formula at every time after an
existential threshold below one; here the threshold is explicit. Proof idea: the case of
`origin_cut` in which the cutoff of stage zero is one (`SmoothCutoffs.cutoff_one_of_abs_le`). -/
theorem origin_of_scale (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hmono : StrictMono a) {t : ℝ} (ht34 : 3 / 4 ≤ t) (ht : t < 1)
    (hQ : 1 - t < ChartScales.Q Nr) (ha : 2 * (a 0 : ℝ) * (1 - t) < 1) :
    R3CompactCandidate.velocity
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, 0) =
      (SelectedPrimary.nominal.axis.j * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h))) •
        coordinateVector 2 := by
  have hx : |(a 0 : ℝ) * (1 - t)| ≤ 1 / 2 := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_pos.2 ht).le)]
    have he : (a 0 : ℝ) * (1 - t) = 2 * (a 0 : ℝ) * (1 - t) / 2 := by ring
    linarith
  rw [origin_cut E hmono ht34 ht hQ, SmoothCutoffs.cutoff_one_of_abs_le hx, one_mul]

end Stages

/-! ### The stages outside the active cone, below `q_big` -/

section Exterior

open NavierStokes.SelectedCandidateAssembly (initial_exterior positive_exterior potentialStages_zero
  pressureStages_zero)

open SelectedCandidateAssembly in
/-- **The stages outside the active cone, on the whole domain of the stages (construction).** For
every budget `B` and every threshold `N0` with `geometricThreshold ≤ N0`, the selected stages
satisfy the exterior identities throughout the preterminal region outside the active cone with
`q < q_big`: they have `ExteriorStages B n₁` for the first band `n₁ = firstBand B N0`, so there
stage zero is the base flow and the later stages vanish. Why it matters: every cutoff of a schedule
acts below `q_big`, so this covers the whole zone of the first cutoff and gives the exact start for
every schedule; `SelectedCandidateAssembly.exteriorStages` has the residual band `n₁ + 1`, that is
`q < q_big / 2`. Proof idea: the proof of that theorem, with its lemmas `initial_exterior` and
`positive_exterior`, which hold for `q < q_big`. -/
@[answers zoom : construction]
theorem exteriorStages_firstBand (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    SelectedExteriorPrefix.ExteriorStages B (SelectedCandidateConstruction.firstBand B N0)
      (potentialStages B N0 hN) (directStages B N0 hN) (pressureStages B N0 hN) := by
  have hsub {w : SpaceTime}
      (hw : w ∈ SelectedExteriorPrefix.exteriorDomain
        (SelectedCandidateConstruction.firstBand B N0)) :
      w ∈ SelectedCandidateConstruction.physicalDomain B N0 := hw.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- Stage zero of the potential is the base potential.
  · intro w hw
    rw [potentialStages_zero]
    change _ + initialPotential B N0 w = _
    rw [(initial_exterior B N0 (hsub hw).1 (hsub hw).2.le hw.1.2).1, add_zero]
  -- The later potential stages vanish.
  · intro j w hw
    exact (positive_exterior B N0 hN j (hsub hw) hw.1.2).1
  -- Every direct stage vanishes.
  · intro j w hw
    change LocalAngularDiagonal.rawSeries (SelectedCandidateConstruction.directData
      (meanCycleInput B N0 hN)) j w = 0
    rw [SelectedCandidateConstruction.directData_field]
    cases j with
    | zero =>
        rw [SelectedCandidateConstruction.angularMeanStages_zero]
        exact (SelectedMeanExterior.initialAngular_exterior B N0
          (SelectedCandidateConstruction.firstBand B N0) (hsub hw).1 (hsub hw).2.le hw.1.2).2
    | succ j =>
        rw [SelectedCandidateConstruction.angularMeanStages_succ (meanCycleInput B N0 hN)]
        exact (SelectedMeanExterior.cycleAngularIncrement_exterior (meanCycleInput B N0 hN) j
          (hsub hw).1 (hsub hw).2.le hw.1.2).2
  -- Stage zero of the pressure is the base pressure.
  · intro w hw
    rw [pressureStages_zero]
    change _ + initialPressure B N0 w = _
    rw [(initial_exterior B N0 (hsub hw).1 (hsub hw).2.le hw.1.2).2, add_zero]
  -- The later pressure stages vanish.
  · intro j w hw
    exact (positive_exterior B N0 hN j (hsub hw) hw.1.2).2

open SelectedCandidateAssembly SelectedCandidateConstruction in
/-- `SelectedCandidateAssembly.exteriorStages`, the statement for the residual band, is the
restriction of `exteriorStages_firstBand` to the smaller domain `q < Q_(n₁ + 1)`. -/
example (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    SelectedExteriorPrefix.ExteriorStages B (residualBand B N0)
      (potentialStages B N0 hN) (directStages B N0 hN) (pressureStages B N0 hN) := by
  have hsub : SelectedExteriorPrefix.exteriorDomain (residualBand B N0) ⊆
      SelectedExteriorPrefix.exteriorDomain (firstBand B N0) :=
    fun w hw ↦ ⟨hw.1, hw.2.1, hw.2.2.trans_le
      (SelectedPrimaryCovariance.Q_antitone (firstBand_le_residualBand B N0))⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := exteriorStages_firstBand B N0 hN
  exact ⟨h1.mono hsub, fun k ↦ (h2 k).mono hsub, fun k ↦ (h3 k).mono hsub, h4.mono hsub,
    fun k ↦ (h5 k).mono hsub⟩

end Exterior

/-! ### The start of the flow of a schedule -/

section Schedules

variable {B N0 : ℕ} (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {a : ℕ → ℕ}

/-- For a schedule, `1 / a₀` is below the scale `q_big = Q_n₁` of the first band and below
`1/4`, and `1 / (2 a₀) < 1 / a₀`. -/
private theorem scale_lt (S : Schedule B N0 a) :
    1 / (a 0 : ℝ) < ChartScales.Q (SelectedCandidateConstruction.firstBand B N0) ∧
      1 / (2 * (a 0 : ℝ)) < 1 / (a 0 : ℝ) ∧ 1 / (a 0 : ℝ) < 1 / 4 := by
  have he : 1 / (2 * (a 0 : ℝ)) = 1 / (a 0 : ℝ) / 2 := by ring
  have hpos : (0 : ℝ) < 1 / (a 0 : ℝ) := one_div_pos.2 (S.cast_pos 0)
  have h2 : (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) ≤ 1 / 4 :=
    calc (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 4 := by norm_num
  have hl := S.one_div_lt 0
  rw [he]
  exact ⟨S.small 0, by linarith, by linarith⟩

/-- **The velocity of a schedule at the origin (construction).** Assume `geometricThreshold ≤ N0`.
For every schedule `a` with `GappedFlow.Schedule B N0 a` and every time `t` with `1 - 1 / a₀ < t <
1`, the velocity `StageWindow.velocity B N0 hN a` at the origin is `χ(a₀ (1 - t)) j (1 - t)^(-(1/2 +
h)) e_z`, with `χ` the cutoff `SmoothCutoffs.cutoff`, `h` the exponent and `j > 0` the axis
amplitude of the selected profile. Why it matters: it is an exact value of the named velocity at
every time after the first cutoff switches on. Proof idea: `origin_cut` for the stages of the
construction (`exteriorStages_firstBand`); its premises follow from `1 / a₀ < q_big = Q_n₁` and `1 /
a₀ < 1/4`. -/
theorem origin_cut_schedule (S : Schedule B N0 a) {t : ℝ} (hlo : 1 - 1 / (a 0 : ℝ) < t)
    (ht : t < 1) :
    StageWindow.velocity B N0 hN a (t, 0) =
      (SmoothCutoffs.cutoff ((a 0 : ℝ) * (1 - t)) *
        (SelectedPrimary.nominal.axis.j * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h)))) •
        coordinateVector 2 := by
  obtain ⟨hQ, -, h4⟩ := scale_lt S
  exact origin_cut (exteriorStages_firstBand B N0 hN) S.mono (by linarith) ht (by linarith)

/-- **The velocity of a schedule at the origin, where the first cutoff is one (construction).**
Assume `geometricThreshold ≤ N0`. For every schedule `a` with `GappedFlow.Schedule B N0 a` and every
time `t` with `1 - 1 / (2 a₀) < t < 1`, the velocity `StageWindow.velocity B N0 hN a` at the origin
is `j (1 - t)^(-(1/2 + h)) e_z`. Why it matters: it is `GappedFlow.Flow.origin` with its time made
explicit, and it needs no force. Proof idea: `origin_of_scale` for the stages of the construction.
-/
@[answers zoom : construction]
theorem origin (S : Schedule B N0 a) {t : ℝ} (hlo : 1 - 1 / (2 * (a 0 : ℝ)) < t) (ht : t < 1) :
    StageWindow.velocity B N0 hN a (t, 0) =
      (SelectedPrimary.nominal.axis.j * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h))) •
        coordinateVector 2 := by
  obtain ⟨hQ, h1, h4⟩ := scale_lt S
  have ha : (0 : ℝ) < 2 * (a 0 : ℝ) := mul_pos two_pos (S.cast_pos 0)
  have hτ : 1 - t < 1 / (2 * (a 0 : ℝ)) := by linarith
  have hmul : 2 * (a 0 : ℝ) * (1 - t) < 1 := by
    have h := mul_lt_mul_of_pos_left hτ ha
    rwa [mul_one_div_cancel ha.ne'] at h
  exact origin_of_scale (exteriorStages_firstBand B N0 hN) S.mono (by linarith) ht (by linarith)
    hmul

/-- The conclusion of `GappedFlow.Flow.origin`, whose time is existential, follows from `origin`
with the witness `T = 1 - 1 / (2 a₀)`. -/
example {f : VelocityField} (F : GappedFlow.Flow B N0 hN a f) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → StageWindow.velocity B N0 hN a (t, 0) =
      (SelectedPrimary.nominal.axis.j * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h))) •
        coordinateVector 2 :=
  ⟨1 - 1 / (2 * (a 0 : ℝ)),
    sub_lt_self 1 (one_div_pos.2 (mul_pos two_pos (F.toSchedule.cast_pos 0))),
    fun _ hlo ht ↦ origin hN F.toSchedule hlo ht⟩

/-- **The velocity at the origin for `scaledVelocity ν` (construction).** Assume
`geometricThreshold ≤ N0`. For every schedule `a` with `GappedFlow.Schedule B N0 a`, every real `ν`
and every time `t` with `1 - 1 / (2 a₀) < t < 1`, the field `scaledVelocity ν` of the velocity of
the schedule is `√ν j (1 - t)^(-(1/2 + h)) e_z` at the origin. The algebraic identity holds for
every real `ν`; its reading as the rescaling (10.22)
to the viscosity `ν` requires `ν > 0`. `NavierStokesR3.scheduleVelocity ν a` is the case of the
selected budget and threshold. Why it matters: it gives the fields of
`NavierStokesR3.breakdown_quantitative` at the origin from an explicit time on. Proof idea: the
rescaling fixes the origin and multiplies the value by `√ν`; then `origin`. -/
theorem origin_scaled (S : Schedule B N0 a) (ν : ℝ) {t : ℝ}
    (hlo : 1 - 1 / (2 * (a 0 : ℝ)) < t) (ht : t < 1) :
    scaledVelocity ν (StageWindow.velocity B N0 hN a) (t, 0) =
      (Real.sqrt ν * SelectedPrimary.nominal.axis.j *
        (1 - t) ^ (-(1 / 2 + SelectedPrimary.h))) • coordinateVector 2 := by
  simp only [scaledVelocity, rescale, smul_zero, origin hN S hlo ht, smul_smul, mul_assoc]

/-- **The flow has started (construction).** Assume `geometricThreshold ≤ N0`. For every schedule
`a` with `GappedFlow.Schedule B N0 a` and every time `t` with `1 - 1 / a₀ < t < 1`, the velocity
`StageWindow.velocity B N0 hN a` is not zero at the origin. Why it matters: it is the upper side of
the start time. Proof idea: the value is `χ(a₀ (1 - t)) j (1 - t)^(-(1/2 + h)) e_z`
(`origin_cut_schedule`), `j > 0`, and the cutoff `χ` is not zero exactly on `(-1, 1)`
(`SmoothCutoffs.cutoff_support`) and nonnegative. -/
theorem origin_ne_zero (S : Schedule B N0 a) {t : ℝ} (hlo : 1 - 1 / (a 0 : ℝ) < t) (ht : t < 1) :
    StageWindow.velocity B N0 hN a (t, 0) ≠ 0 := by
  have ha : (0 : ℝ) < a 0 := S.cast_pos 0
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hlt : (a 0 : ℝ) * (1 - t) < 1 := by
    have h := (lt_div_iff₀ ha).1 (by linarith : 1 - t < 1 / (a 0 : ℝ))
    rwa [mul_comm] at h
  have hmem : (a 0 : ℝ) * (1 - t) ∈ Function.support SmoothCutoffs.cutoff := by
    rw [SmoothCutoffs.cutoff_support]
    exact ⟨by linarith [mul_pos ha hτ], hlt⟩
  have hcut : 0 < SmoothCutoffs.cutoff ((a 0 : ℝ) * (1 - t)) :=
    (SmoothCutoffs.cutoff_mem_Icc _).1.lt_of_ne' hmem
  rw [origin_cut_schedule hN S hlo ht]
  exact smul_ne_zero (mul_pos hcut (mul_pos SelectedPrimary.nominal.axis.small.j_pos
    (Real.rpow_pos_of_pos hτ _))).ne' (NavierStokesR3.coordinateVector_ne_zero 2)

/-- **The exact activity at the origin (construction).** Assume `geometricThreshold ≤ N0`. For every
schedule `a` with `GappedFlow.Schedule B N0 a` and every time `t < 1`: the velocity
`StageWindow.velocity B N0 hN a` is not zero at the origin exactly when `1 - 1 / a₀ < t`. Why it
matters: it records both sides of the start time in one statement about one point. Proof idea: later
times are `origin_ne_zero`; earlier times are at rest (`GappedFlow.Schedule.rest`); at the time `1 -
1 / a₀` itself the formula of `origin_cut` still holds and the cutoff vanishes at one. -/
@[answers zoom : construction]
theorem origin_ne_zero_iff (S : Schedule B N0 a) {t : ℝ} (ht : t < 1) :
    StageWindow.velocity B N0 hN a (t, 0) ≠ 0 ↔ 1 - 1 / (a 0 : ℝ) < t := by
  refine ⟨fun hne ↦ ?_, fun hlo ↦ origin_ne_zero hN S hlo ht⟩
  by_contra hcon
  obtain ⟨hQ, -, h4⟩ := scale_lt S
  rcases lt_or_eq_of_le (not_lt.1 hcon) with h | h
  · exact hne (S.rest _ _ (SelectedCandidateAssembly.pressureStages B N0 hN) h 0).1
  · have h1 : (a 0 : ℝ) * (1 - t) = 1 := by
      rw [h, sub_sub_cancel, mul_one_div_cancel (S.cast_pos 0).ne']
    have hv : StageWindow.velocity B N0 hN a (t, 0) = _ :=
      origin_cut (exteriorStages_firstBand B N0 hN) S.mono (by linarith) ht (by linarith)
    rw [hv, h1, SmoothCutoffs.cutoff_zero_of_one_le le_rfl, zero_mul, zero_smul] at hne
    exact hne rfl

/-- **Rest before `1 - 1 / a₀`, as `RestBefore` (construction).** Assume `geometricThreshold ≤ N0`.
For every schedule `a` with `GappedFlow.Schedule B N0 a`, the velocity and the pressure of the
schedule are at rest before `1 - 1 / a₀`. Why it matters: it is the lower half of `isStart`, and for
the pressure the only half that is known. Proof idea: `GappedFlow.Schedule.rest`, which holds for
any stage sequences. -/
theorem restBefore (S : Schedule B N0 a) :
    RestBefore (StageWindow.velocity B N0 hN a) (1 - 1 / (a 0 : ℝ)) ∧
      RestBefore (StageWindow.pressure B N0 hN a) (1 - 1 / (a 0 : ℝ)) :=
  ⟨fun _ ht x ↦ (S.rest _ _ 0 ht x).1, fun _ ht x ↦ (S.rest 0 0 _ ht x).2⟩

/-- **The velocity starts exactly `1 / a₀` before the singular time (construction).** Assume
`geometricThreshold ≤ N0`. For every schedule `a` with `GappedFlow.Schedule B N0 a`, the start time
of the velocity `StageWindow.velocity B N0 hN a` is `1 - 1 / a₀`. The schedule of every flow with
`GappedFlow.Flow` is one (`GappedFlow.Flow.toSchedule`). Why it matters: it answers when the flow of
this formalization starts, on both sides. Proof idea: the velocity vanishes identically at every
time `t < 1 - 1 / a₀` (`GappedFlow.Schedule.rest`), at every time `1 - 1 / a₀ < t < 1` it is not
zero at the origin (`origin_ne_zero`), and `isStart_of_ne` concludes. -/
@[answers zoom : construction]
theorem isStart (S : Schedule B N0 a) :
    IsStart (StageWindow.velocity B N0 hN a) (1 - 1 / (a 0 : ℝ)) :=
  isStart_of_ne (g := StageWindow.velocity B N0 hN a)
    (sub_lt_self 1 (one_div_pos.2 (S.cast_pos 0)))
    (fun _ ht x ↦ (S.rest _ _ (SelectedCandidateAssembly.pressureStages B N0 hN) ht x).1)
    fun _ hlo ht ↦ ⟨0, origin_ne_zero hN S hlo ht⟩

/-- **The start time at viscosity `ν` (construction).** Assume `geometricThreshold ≤ N0`. For every
schedule `a` with `GappedFlow.Schedule B N0 a` and every viscosity `ν > 0`, the start time of the
velocity of the schedule rescaled to the viscosity `ν` by (10.22) is `1 - 1 / a₀`.
`NavierStokesR3.scheduleVelocity ν a` is the case of the selected budget and threshold. Why it
matters: one schedule serves every viscosity, with the same start time. Proof idea: `isStart` and
`isStart_rescale`. -/
@[answers zoom : construction]
theorem isStart_scaled (S : Schedule B N0 a) {ν : ℝ} (hν : 0 < ν) :
    IsStart (scaledVelocity ν (StageWindow.velocity B N0 hN a)) (1 - 1 / (a 0 : ℝ)) :=
  (isStart_rescale (Real.sqrt_pos.2 hν).ne' (inv_ne_zero (Real.sqrt_pos.2 hν).ne') _ _).2
    (isStart hN S)

/-- **Every admissible force for the named velocity and pressure has the same start time
(construction).** Assume `geometricThreshold ≤ N0`. Let `a` be a schedule with `GappedFlow.Schedule
B N0 a` and `ν > 0`. EVERY force `f` that gives the velocity and the pressure of the schedule,
rescaled to the viscosity `ν` by (10.22), the properties of Theorem 1.1, with any compact set, has
the start time `1 - 1 / a₀`. This identifies the onset; it does not assert a nonzero force at every
later time. The statement does not say that the schedule has such a force: `breakdown_isStart`
gives schedules that have one, and for a schedule without one the statement is empty. Why it
matters: the force is switched on at the same time as the flow, whichever
admissible force is taken. Proof idea: before that time the force vanishes, because the velocity and
the pressure vanish on an open set of times
(`ProblemStatement.CandidateProperties.force_eq_zero_of_rest`); it does not vanish identically until
a later time, because a flow does not start before its force
(`Experiments.Shift.velocity_eq_zero_of_force`, which uses the uniqueness of the rest state, hence
`ν > 0`) and the velocity is not zero at the origin after `1 - 1 / a₀` (`origin_ne_zero`). -/
@[answers zoom : construction]
theorem isStart_force (S : Schedule B N0 a) {ν : ℝ} (hν : 0 < ν) {f : VelocityField}
    {K : Set ℝ^3}
    (hc : NavierStokesR3.ProblemStatement.CandidateProperties ν
      (scaledVelocity ν (StageWindow.velocity B N0 hN a))
      (scaledPressure ν (StageWindow.pressure B N0 hN a)) f K) :
    IsStart f (1 - 1 / (a 0 : ℝ)) := by
  have ha' : (0 : ℝ) < 1 / (a 0 : ℝ) := one_div_pos.2 (S.cast_pos 0)
  have h4 := (scale_lt S).2.2
  -- The rescaled velocity and pressure are at rest before `1 - 1 / a₀`.
  have hrest : ∀ t : ℝ, t < 1 - 1 / (a 0 : ℝ) → ∀ x : ℝ^3,
      scaledVelocity ν (StageWindow.velocity B N0 hN a) (t, x) = 0 ∧
        scaledPressure ν (StageWindow.pressure B N0 hN a) (t, x) = 0 := by
    intro t ht x
    have h := S.rest (SelectedCandidateAssembly.potentialStages B N0 hN)
      (SelectedCandidateAssembly.directStages B N0 hN)
      (SelectedCandidateAssembly.pressureStages B N0 hN) ht ((Real.sqrt ν)⁻¹ • x)
    simp only [scaledVelocity, scaledPressure, rescale, h.1, h.2, smul_zero, and_self]
  -- So the force is at rest before that time. Suppose it were at rest before a later time `s`.
  refine ⟨hc.force_eq_zero_of_rest (by linarith) hrest, fun s hs ↦ ?_⟩
  by_contra hcon
  obtain ⟨t, ht1, ht2⟩ := exists_between
    (lt_min (not_le.1 hcon) (by linarith : 1 - 1 / (a 0 : ℝ) < 1))
  have hts : t < s := ht2.trans_le (min_le_left _ _)
  have ht : t < 1 := ht2.trans_le (min_le_right _ _)
  -- Then the velocity would vanish at a time `t` of `(1 - 1 / a₀, 1)`, at the origin too.
  have hzero := Experiments.Shift.velocity_eq_zero_of_force (T₀ := s) hν
    (NavierStokesR3.blowupAt_one_iff.2 hc) (fun r hr x ↦ hs r hr.2 x) t
    ⟨by linarith, hts.le⟩ 0
  have hsmul : Real.sqrt ν • StageWindow.velocity B N0 hN a (t, 0) = 0 := by
    simpa only [scaledVelocity, rescale, smul_zero] using hzero
  exact origin_ne_zero hN S ht1 ht
    ((smul_eq_zero.1 hsmul).resolve_left (Real.sqrt_pos.2 hν).ne')

/-- **Sequences with gaps above the first band are schedules (construction).** A sequence `a` with
`2^n₁ < a₀`, `n₁ = firstBand B N0` the first band, and `3 a_j ≤ a_(j+1)` for every `j` is a
`GappedFlow.Schedule B N0 a`. Why it matters: the statement of
`NavierStokesR3.breakdown_quantitative` records the lower bound and the ratio of its schedule,
and this turns them into the premise of `isStart`. Proof idea: the sequence is positive and
strictly increasing by induction, and `1 / a_j < 2^(-n₁) = q_big`. -/
theorem schedule_of_gaps
    (h0 : 2 ^ SelectedCandidateConstruction.firstBand B N0 < a 0)
    (hgap : ∀ j, 3 * a j ≤ a (j + 1)) : Schedule B N0 a := by
  -- The scales are positive and strictly increasing.
  have hpos : ∀ j, 0 < a j := by
    intro j
    induction j with
    | zero => exact (Nat.zero_le _).trans_lt h0
    | succ j ih => have := hgap j; omega
  have hmono : StrictMono a := strictMono_nat_of_lt_succ fun j ↦ by
    have := hgap j
    have := hpos j
    omega
  refine ⟨hpos, hmono, fun j ↦ ?_⟩
  -- Every scale exceeds `2^n₁`, and `q_big = 2^(-n₁)`.
  have h1 : 2 ^ SelectedCandidateConstruction.firstBand B N0 < a j :=
    h0.trans_le (hmono.monotone (Nat.zero_le j))
  have h2 : (2 : ℝ) ^ SelectedCandidateConstruction.firstBand B N0 < (a j : ℝ) := by
    exact_mod_cast h1
  have hq : SelectedCandidateConstruction.qbig B N0 =
      1 / (2 : ℝ) ^ SelectedCandidateConstruction.firstBand B N0 := by
    rw [one_div, ← zpow_natCast, ← zpow_neg]
    exact FirstBand.Q_eq_zpow _
  rw [hq]
  exact one_div_lt_one_div_of_lt (by positivity) h2

end Schedules

open NavierStokesR3 SelectedCandidateConstruction in
/-- **Theorem 1.1 with its start time (construction).** There is `C ≥ 1` such that for every
`lower` and every gap function `G` there is a schedule `a` of cutoff scales with `lower ≤ a₀`,
`2^n₁ < a₀` for the first band `n₁` of the construction, `G j (a_j) ≤ a_(j+1)` and
`3 a_j ≤ a_(j+1)` such that for every viscosity `ν > 0`, with `u = scheduleVelocity ν a` and
`p = schedulePressure ν a`:

* the start time of the velocity `u` is `1 - 1 / a₀`;
* some force gives `(u, p)` the properties of Theorem 1.1;
* EVERY force `f` that gives `(u, p)` the properties of Theorem 1.1, with any compact set, has
  `QuantitativeProperties ν a₀ C u p f` and the start time `1 - 1 / a₀`.

Why it matters: it adds the start time to the properties of the fields of
`breakdown_quantitative`, for the velocity and for every admissible force. The scale `a₀` is
not evaluated.

Proof idea: the schedule is one of `breakdown_quantitative`, taken with the lower bound
`max lower (2^n₁ + 1)`, which makes it a `GappedFlow.Schedule` (`schedule_of_gaps`); the start
times come from `isStart_scaled` and `isStart_force`. -/
@[answers zoom : construction]
theorem breakdown_isStart :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (lower : ℕ) (G : ℕ → ℕ → ℕ), ∃ a : ℕ → ℕ,
      lower ≤ a 0 ∧ 2 ^ firstBand selectedBudget selectedThreshold < a 0 ∧
      (∀ j, G j (a j) ≤ a (j + 1)) ∧ (∀ j, 3 * a j ≤ a (j + 1)) ∧
      ∀ ν : ℝ, 0 < ν →
        IsStart (scheduleVelocity ν a) (1 - 1 / (a 0 : ℝ)) ∧
        (∃ (f : VelocityField) (K : Set ℝ^3),
          NavierStokesR3.ProblemStatement.CandidateProperties ν (scheduleVelocity ν a)
            (schedulePressure ν a) f K) ∧
        ∀ (f : VelocityField) (K : Set ℝ^3),
          NavierStokesR3.ProblemStatement.CandidateProperties ν (scheduleVelocity ν a)
            (schedulePressure ν a) f K →
          QuantitativeProperties ν (a 0) C (scheduleVelocity ν a) (schedulePressure ν a) f ∧
          IsStart f (1 - 1 / (a 0 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := breakdown_quantitative
  refine ⟨C, hC, fun lower G ↦ ?_⟩
  obtain ⟨a, hlower, hG, hgap, hall⟩ :=
    h (max lower (2 ^ firstBand selectedBudget selectedThreshold + 1)) G
  have h0 : 2 ^ firstBand selectedBudget selectedThreshold < a 0 :=
    Nat.lt_of_succ_le ((le_max_right _ _).trans hlower)
  -- The lower bound and the ratio three make the sequence a schedule.
  have S : Schedule selectedBudget selectedThreshold a := schedule_of_gaps h0 hgap
  refine ⟨a, (le_max_left _ _).trans hlower, h0, hG, hgap, fun ν hν ↦
    ⟨isStart_scaled selectedThreshold_geometry S hν, (hall ν hν).1, fun f K hc ↦
      ⟨((hall ν hν).2 f K hc).2, isStart_force selectedThreshold_geometry S hν hc⟩⟩⟩

/-! ### The first band as a function of the slot radius -/

/-- **The band as a power of the constant `M` (family).** For `M ≥ 1` and every band `n` with
`LargeBand h M u n`, for all real `h` and `u`: `2²⁰ M⁴¹ ≤ n⁴`, that is `n ≥ 32 M^(41/4)`. Why it
matters: it is a lower bound for the pulse bands as one explicit function of the constant `M`,
without a root; the known numbers are evaluations of it (`le_band`). It is a necessary lower bound
from one clause of `LargeBand` of this formalization, not an exact depth. Proof idea: the square
of `SlotScale.scale_ge` (`1024 √M M²⁰ ≤ n²`, which comes from the clause `small` of `LargeBand`
through `FirstBand.scale_lower`). -/
@[answers zoom : family]
theorem pow_le_band {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) (hM : 1 ≤ M) :
    2 ^ 20 * M ^ 41 ≤ (n : ℝ) ^ 4 := by
  have hM0 : (0 : ℝ) ≤ M := zero_le_one.trans hM
  have hS : 1024 * Real.sqrt M * M ^ 20 ≤ (n : ℝ) ^ 2 := SlotScale.scale_ge hn hM
  -- Squaring removes the root.
  calc 2 ^ 20 * M ^ 41 = (1024 * Real.sqrt M * M ^ 20) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hM0]
        ring
    _ ≤ ((n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hS 2
    _ = (n : ℝ) ^ 4 := by ring

/-- **The band from a lower bound of `M`, as a threshold (family).** If `1 ≤ M₀ ≤ M` and
`N⁴ ≤ 2²⁰ M₀⁴¹`, every band `n` with `LargeBand h M u n` has `N ≤ n`. Why it matters: a number for
the first band is one evaluation of this statement, as the two examples after it show. Proof idea:
`pow_le_band` and the monotonicity of `M ↦ M⁴¹`. -/
@[answers zoom : family]
theorem le_band {h M u : ℝ} {n N : ℕ} (hn : LargeBand h M u n) {M₀ : ℝ} (h1 : 1 ≤ M₀)
    (hM : M₀ ≤ M) (hN : (N : ℝ) ^ 4 ≤ 2 ^ 20 * M₀ ^ 41) : N ≤ n := by
  have h3 : (2 : ℝ) ^ 20 * M₀ ^ 41 ≤ 2 ^ 20 * M ^ 41 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h1) hM 41) (by positivity)
  have h4 : (N : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := hN.trans (h3.trans (pow_le_band hn (h1.trans hM)))
  exact_mod_cast (pow_le_pow_iff_left₀ (Nat.cast_nonneg N) (Nat.cast_nonneg n)
    (by norm_num)).1 h4

/-- One example: the number of `Experiments.Orders.band_ge` (slot radius below `1.0973 × 10⁻⁷`)
is an instance of `le_band`. -/
example {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) (hM : 4557000 ≤ M) :
    5708 * 10 ^ 66 ≤ n :=
  le_band hn (by norm_num) hM (by norm_num)

/-- One example: the number of `LeiRen.SlotDepth.band_lower` (slot radius
`1 / 1,633,522,391,424`) is an instance of `le_band`. -/
example {h M u : ℝ} {n : ℕ} (hn : LargeBand h M u n) (hM : 816761195712 ≤ M) :
    4 * 10 ^ 123 ≤ n :=
  le_band hn (by norm_num) hM (by norm_num)

section Prepared

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  {H : NominalConeAssembly.Certificate W} {ld : ModulatedProfileAssembly.LoopData W}
  {v : ModulatedProfileAssembly.Witness ld} {upper : ℝ} {B : ℕ} {r0 : ℝ} {N0 : ℕ}

/-- **The pulse bands as a function of the slot radius (family).** For every prepared primary
geometry with slot radius `r₀ > 0` and every band `n` from its threshold on: `2²⁰ ≤ (2 r₀)⁴¹ n⁴`,
that is `n ≥ 32 (2 r₀)^(-41/4)`. Why it matters: a smaller radius raises this necessary lower
bound; no monotonicity of the selected threshold is asserted. Proof idea: the radius enters through
the field `length_bound` (`1 / (2 r₀) ≤ M`); the proof also uses `a.one_le_M`, `a.large` and
`FirstBand.scale_lower`, through `pow_le_band`. -/
@[answers zoom : family]
theorem prepared_pow_le (a : PrimaryGeometryAssembly.Prepared H v upper B r0 N0) (hr : 0 < r0)
    {n : ℕ} (hn : a.N ≤ n) : (2 : ℝ) ^ 20 ≤ (2 * r0) ^ 41 * (n : ℝ) ^ 4 := by
  have h1 := pow_le_band (a.large n hn) a.one_le_M
  have h2 : 1 ≤ a.M * (2 * r0) := by
    have h := a.length_bound
    rwa [div_le_iff₀ (by positivity)] at h
  calc (2 : ℝ) ^ 20 ≤ 2 ^ 20 * (a.M * (2 * r0)) ^ 41 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ h2)
    _ = (2 * r0) ^ 41 * (2 ^ 20 * a.M ^ 41) := by ring
    _ ≤ (2 * r0) ^ 41 * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_left h1 (by positivity)

end Prepared

/-- **The first band of the construction as a function of its slot radius (construction).** For
every budget `B` and every requested threshold `N0`, the first band `n₁ = firstBand B N0` of the
selected construction has `2²⁰ ≤ (2 r₀)⁴¹ n₁⁴`, with `r₀` the radius of the slot system of the
construction. Why it matters: it bounds the first band from below by an explicit function of the
slot radius. Separately, `GappedFlow.Schedule.rest` and `GappedFlow.Schedule.small` imply that any
nonzero velocity value at a time `t < 1` satisfies `1 - t < 2^(-n₁)`. Proof idea: `prepared_pow_le`
for the prepared data of the selected choice, whose threshold is at most the first band. -/
@[answers zoom : construction]
theorem firstBand_pow_le (B N0 : ℕ) :
    (2 : ℝ) ^ 20 ≤ (2 * SelectedPrimary.slots.radius) ^ 41 *
      (SelectedCandidateConstruction.firstBand B N0 : ℝ) ^ 4 :=
  prepared_pow_le (SelectedPrimary.choice B N0).prepared SelectedPrimary.slots.radius_pos
    (show (SelectedPrimary.choice B N0).prepared.N ≤
      SelectedCandidateConstruction.firstBand B N0 from le_max_right _ _)

end NavierStokes.Precision.Depth

end
