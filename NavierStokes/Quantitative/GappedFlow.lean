/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.StageWindow
import NavierStokes.Robustness.Theorem
import NavierStokes.Quantitative.BandScales
import NavierStokes.Quantitative.CriticalNorms
import Questions.NavierStokes

/-!
# The flow of Theorem 1.1 for a schedule of cutoff scales with gaps

## Motivation

Question `force` (Hou's second question; thought experiment `no-force`): does the force of the
blowup still act at every small scale around the singular point? The proof of Theorem 1.1 sums
the stages of the correction iteration with cutoffs `χ(a_j q)` (the sum (9.21); the library cuts
every term, the base term included, where the paper leaves the base term uncut). The schedule
`a` of cutoff scales is chosen by the summation lemma, and
`NavierStokes.SelectedCandidateAssembly.gapped_witness` chooses it above any lower bound and
with any gap function `G`: `G j (a j) ≤ a (j + 1)`. This module studies the compact fields of
Proposition 10.1 built with a schedule `a`, for every schedule that the summation admits
(`NavierStokes.SelectedCandidateAssembly.WitnessAt`). For schedules with gaps it shows that the
force oscillates in the angle at one pair of points of every large band, so the force vanishes
in none of these bands.

The module serves two more questions. For question `analytic` (Hou's third question; thought
experiment `analytic-force`) it turns a lower bound in every large band into a growth rate for
the derivatives of a flat field. For question `zoom` (Hou's fifth question; thought experiment
`depth`) it records how late the fields start to move.

## The idea

Between two consecutive cutoffs the flow is one stage of the iteration, and the residual of
every stage is known to oscillate in the angle. So it is enough that every band has a point
between two cutoffs, and gaps in the schedule give such a point.

At a point with `a_J q < 1/2` and `1 < a_(J+1) q` the cutoffs of the stages up to `J` are one and
the later ones are zero, so the cut sums are the uncut stage-`J` sums near that point. If the
point also has `3/4 < t < 1` and lies on the plateau of the spatial cutoff, where the
localization of Proposition 10.1 does nothing, the force is the residual of the uncut stage-`J`
field there. A band is the strip `Q_n / 2 < q < 2 Q_n` of the similarity scale, of ratio `4`,
and the zone where one cutoff is strictly between zero and one is `1 / (2a) < q < 1 / a`, of
ratio `2`. The residual of every stage oscillates in the angle at a point of band `n` whose slow
time `(1 - t) / Q_n` is within `μ` of a prescribed `T₀ ∈ (1/2, 2)`, from a band on that depends
on the stage, on `T₀` and on `μ`
(`NavierStokes.StageOscillation.exists_physical_oscillation_near`). For a schedule with
`γ a_J ≤ a_(J+1)`, `γ > 2`, every band `n` with `3 a₀ < 2^(n+1)` has an interval of slow times
of ratio at least `min (γ/2) (4/3)` between two cutoffs, and a point of a fixed geometric grid
of slow times lies well inside it. So if each `a_J` is above the thresholds of stage `J` for the
points of the grid, the force oscillates in the angle in every such band.

The statement is for every force of the named fields, because the fields fix the force: a force
that gives them the properties of Theorem 1.1 is their residual at the times `0 < t < 1`, where
the points of the bands are.

For the derivatives, a field that is flat at the singular point is at most `B dᵐ / m!` at
distance `d` from it, when `B` bounds its derivative of order `m` on a ball (Taylor's inequality
with no polynomial part). The points of band `n` lie within a constant times `2^(-(1/2 - h) n)`
of the singular point. A lower bound `exp (-A n²)` at a point of every large band, read in the
band that is best for the order `m`, bounds `B` from below by `m!` times a geometric factor times
`exp (κ m²)`.

For the start of the motion, every cutoff of a schedule acts below the threshold `q_big` of the
stages, and the explicit choices of the library put `q_big` below `2^(-5 × 10⁶⁹)`. Before the
time `1 - 1 / a₀` every cutoff is zero, so the fields are at rest.

## Main results

The fields are `NavierStokes.StageWindow.velocity B N0 hN a` and
`NavierStokes.StageWindow.pressure B N0 hN a`: the compact fields of Proposition 10.1 built from
the cut sums of the stages with the schedule `a`, at viscosity one, for a budget `B` and a
threshold `N0` above the geometric threshold. `Q_n = 2^(-n)` is the scale of band `n`, and `h`
is the exponent of the selected profile.

* **definition** `NavierStokes.GappedFlow.Schedule`: `Schedule B N0 a` says that the schedule
  `a` is positive, strictly increasing and has `1 / a_j < q_big`.
* **definition** `NavierStokes.GappedFlow.Flow`: `Flow B N0 hN a f` says that `a` is a
  `Schedule`, the fields of the schedule `a` have the properties of Theorem 1.1 at viscosity one
  with the force `f`, and `f` is flat at the singular point.
* **definition** `NavierStokes.GappedFlow.Oscillates`: `Oscillates ν g C n` says that the field
  `g` oscillates in the angle in band `n`: at two points of the plane `z = 0` with the same time
  and radius, at the scale of band `n`, its radial components differ by at least
  `√ν exp (-C n²)` in the residual unit `Q_n^(-(3/2 + 2h))` of the band.
* **definition** `NavierStokes.GappedFlow.LowerAt`, `NavierStokes.GappedFlow.LowerOnBands`:
  `LowerAt c X C g n` says that band `n` has a point of the plane `z = 0` off the axis, at the
  scale of the band and inside the cone `r² / 2 ≤ X (1 - t)`, where `‖g‖ ≥ c exp (-C n²)`.
  `LowerOnBands c X C g` says that for every `L` there is a band `n ≥ L` with
  `LowerAt c X C g n`.
* **definition** `NavierStokes.GappedFlow.DerivativeGrowth`: `DerivativeGrowth g X A ρ` says
  that for every order `m` from some order on, every bound for the derivative of order `m` of
  `g` in `(t, x)` on the ball of radius `ρ` around `(1, 0)` is at least
  `m! C₀⁻ᵐ exp (κ m² - A / 4)`, with `C₀ = √(2 X + 1) 2^(1/2 - h)` and
  `κ = ((1/2 - h) log 2)² / (4 A)`; meant for `X ≥ 0`, `A > 0`, `ρ > 0`.
* **family** `NavierStokes.GappedFlow.exists_oscillation_of_gaps`: there is `C ≥ 1` such that
  for every ratio `γ > 2` there are thresholds `N J`, one for each stage, such that for every
  schedule `a` and every force `f` with `Flow B N0 hN a f`, `2^(N J) ≤ a_J` and
  `γ a_J ≤ a_(J+1)` the force oscillates in the angle (`Oscillates 1 f C n`) in every band `n`
  with `3 a₀ < 2^(n+1)`. The scope is every schedule with these gaps, at viscosity one.
* **construction** `NavierStokes.GappedFlow.exists_flow_of_gaps`: for every real `γ`, all
  thresholds `N`, every `lower` and every gap function `G` there is a schedule `a` with
  `lower ≤ a₀`, `G j (a_j) ≤ a_(j+1)`, `2^(N J) ≤ a_J` and `γ a_J ≤ a_(J+1)` whose fields have
  `Flow` with some force. So the premises of `exists_oscillation_of_gaps` hold for some
  schedule.
* **construction** `NavierStokes.GappedFlow.exists_flow`: there is `C ≥ 1` such that for every
  `lower` and every gap function `G` there is a schedule `a` with `lower ≤ a₀`,
  `G j (a_j) ≤ a_(j+1)` and `3 a_j ≤ a_(j+1)` whose fields have `Flow` with some force, and every
  force `f` with `Flow B N0 hN a f` oscillates in the angle in every band `n` with
  `3 a₀ < 2^(n+1)`. The schedule is an existential witness, not every schedule.
* **family** `NavierStokes.GappedFlow.exists_flow_of_witnessAt`,
  `NavierStokes.GappedFlow.Flow.of_candidate`: every schedule with `WitnessAt` has a force with
  `Flow`. If the fields of a schedule have `Flow` with some force, every force that gives them
  the properties of Theorem 1.1 at viscosity one has `Flow`: it is their residual for
  `0 < t < 1`.
* **family** `NavierStokes.GappedFlow.Flow.motion_scale`, with
  `NavierStokes.GappedFlow.Flow.rest`, `NavierStokes.GappedFlow.Schedule.one_div_lt`,
  `NavierStokes.GappedFlow.Schedule.two_zpow_lt` and `NavierStokes.GappedFlow.Schedule.lt_band`:
  for every schedule with `Flow`, at every time `t < 1` at which the velocity or the pressure is
  not zero somewhere, `10⁵⁵⁸ ≤ (1 - t)^(-h)`. The fields vanish at every time
  `t < 1 - 1 / a₀`. For every `Schedule`, `1 / a_j < 2^(-5 × 10⁶⁹)`, so `a_j > 2^(5 × 10⁶⁹)`, and
  every band `n` with `3 a₀ < 2^(n+1)` has `n > 5 × 10⁶⁹`.
* **family** `NavierStokes.GappedFlow.Flow.origin`,
  `NavierStokes.GappedFlow.Flow.speed_mul_sqrt`, `NavierStokes.GappedFlow.Flow.refined`: for
  every schedule with `Flow` and `t` close to `1` the velocity at the origin is
  `j (1 - t)^(-(1/2 + h)) e_z`, so `‖u (t, 0)‖ √(1 - t) = j (1 - t)^(-h)`, and the fields have
  `NavierStokesR3.RefinedProperties`.
* **family** `NavierStokes.GappedFlow.Flow.window`,
  `NavierStokes.GappedFlow.Flow.eq_residual_of_scale`: for every schedule with `Flow`, at a
  point with `3/4 < t < 1` on the plateau of the spatial cutoff, with `a_J q < 1/2` and
  `1 < a_(J+1) q`, the force is the residual of the uncut stage-`J` field. On the plane `z = 0`,
  where `q = 1 - t`, this holds at the points with `3/4 < t < 1`, `r² < 1/32`,
  `a_J (1 - t) < 1/2` and `1 < a_(J+1) (1 - t)`.
* **general lemma** `NavierStokes.GappedFlow.Oscillates.exists_norm_ge`,
  `NavierStokes.GappedFlow.lowerOnBands_of_oscillates`,
  `NavierStokes.GappedFlow.Oscillates.at_viscosity`: for `ν > 0` and `n ≥ 1`, a field that
  oscillates in the angle in band `n` has norm at least `√ν exp (-(C + 1) n²)` at a point of
  that band (`LowerAt (√ν) (ν X_b) (C + 1) f n`, with `X_b` the right end of the active
  annulus). So a field that oscillates in every large band has
  `LowerOnBands (√ν) (ν X_b) (C + 1)`. The oscillation passes to every viscosity `ν > 0` through
  the rescaling (10.22).
* **general lemma** `NavierStokes.GappedFlow.exists_le_iteratedFDeriv_bound`: the growth of the
  derivatives. Let `g` be flat at the singular point `(1, 0)` and smooth on the ball of radius
  `ρ > 0` around it, with `LowerAt c X C g n` in every band `n ≥ n₁`, `c > 0`, `X ≥ 0`. Then
  `DerivativeGrowth g X A ρ` holds for every `A > 0` with `C < A`. A bound `C Rᵐ (m!)ˢ` of a
  Gevrey class grows more slowly, for every `s`. The statement bounds from below every uniform
  bound for the derivative on the ball. It is not a lower bound for each value of the
  derivative.
* **one example** `NavierStokes.GappedFlow.exists_schedule`: above every lower bound an explicit
  arithmetic progression is a `Schedule`.

## Relations

* Used here: `NavierStokes.StageOscillation.exists_physical_oscillation_near` (the residual of
  every stage oscillates near a prescribed slow time),
  `NavierStokes.StageWindow.force_eq_residual` (between two cutoffs the force is the residual of
  one stage), `NavierStokes.StageWindow.flatAt_of_candidate` (the flatness of the force does not
  depend on the choice of the force), `NavierStokes.SelectedCandidateAssembly.gapped_witness`
  (schedules above any bound, with any gaps), `NavierStokes.FirstBand.qbig_le` and
  `NavierStokes.BandScales.selected_rpow_neg_ge` (the numbers `2^(-5 × 10⁶⁹)` and `10⁵⁵⁸`),
  `NavierStokes.AxisymmetricCore.exists_core` and
  `NavierStokes.CriticalNorms.exists_velocity_origin` (the core and the origin),
  `NavierStokes.FlatAt.le_iteratedFDeriv_bound` and
  `NavierStokes.ForceGevrey.norm_sub_singular_le_pow` (the growth of the derivatives).
* Inside the module: `exists_flow` is the corollary of `exists_oscillation_of_gaps` at the ratio
  `3`, for a schedule of `exists_flow_of_gaps`. `Schedule.lt_band` is a corollary of
  `Schedule.two_zpow_lt`, `Flow.speed_mul_sqrt` of `Flow.origin`, and
  `lowerOnBands_of_oscillates` of `Oscillates.exists_norm_ge`. `exists_le_iteratedFDeriv_bound`
  is `NavierStokes.FlatAt.le_iteratedFDeriv_bound` along one point of every band.
* Earlier result of the same kind: `NavierStokes.StageWindow.exists_schedule_force_lower` proves,
  for one schedule, a lower bound for every force of the named fields at one point of
  infinitely many bands. Here the oscillation holds in every band beyond the first cutoff, for
  every schedule with gaps. No theorem derives the earlier statement from this one.
  `Flow.refined` gives `NavierStokesR3.RefinedProperties`, the properties of
  `NavierStokesR3.breakdown_refined`, for every admitted schedule at viscosity one.
* With `NavierStokes.StageWindow.not_gevreyAt_of_point_lower`, a field that is flat at the
  singular point and has `LowerOnBands c X C` with `c > 0` and `X ≥ 0` is in no Gevrey class at
  the singular point and is not real-analytic there. `exists_le_iteratedFDeriv_bound` is the
  quantitative form, under the stronger premise of a lower bound in every large band.
* Used later: `NavierStokesR3.breakdown_quantitative` (through
  `NavierStokesR3.exists_quantitative_one` and `NavierStokesR3.QuantitativeProperties.of_flow`),
  `NavierStokesR3.QuantitativeProperties.force_derivative_ge`, the cut flow of
  `NavierStokes.TruncatedFlow` (its schedules are those of `Schedule`),
  `NavierStokes.ForceCurl.exists_curl_ge_of_gaps` and
  `NavierStokes.ForceCurl.CurlLowerAt.derivativeGrowth` (the curl of the force),
  `NavierStokes.AnalyticForce.exists_flow_not_analyticAt`,
  `NavierStokes.Experiments.Gaps.exists_quantitative_of_gaps` and
  `NavierStokes.Precision.Depth` (the start time).

## What stays open

The statements about the force are for the named fields, with the pressure of the construction.
As a bare existence statement ("there are a velocity, a pressure and a force with the properties
of Theorem 1.1 whose force oscillates") they would say nothing about the construction: a
change of the pressure changes the force by a gradient that can be made to oscillate, and the
statements on balls around the singular point (no Gevrey class, the growth of the derivatives)
could also be met by a change of the force after time one, which the equations do not prescribe
(there the properties of Theorem 1.1 ask only for smoothness and compact support). This module
proves nothing for the same velocity with another pressure, or about the curl of the force;
`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` treats the curl, for schedules with gaps above
its own stage thresholds and every admissible pressure and force. Gevrey classes and analyticity are
meant for the force as a function of `(t, x)` together, on balls around the singular point.

`exists_flow` is existential in the schedule, and `exists_oscillation_of_gaps` is for the
schedules with gaps only: `γ a_J ≤ a_(J+1)` for some `γ > 2` and each scale above a threshold of
its stage that depends on `γ`. No oscillation is proved for a schedule whose ratios `a_(J+1) / a_J`
are not bounded away from `2`, the schedule that the proof of Theorem 1.1 selects included: there
only `2 a_J ≤ a_(J+1)` is known, and with equality no scale lies between two cutoffs. Nothing
is proved about other constructions. The bound is for the radial component of the force, as a
difference between two angles at one time and one radius of each band, on the plane `z = 0`;
`exp (-C n²)` is smaller than every power of `Q_n`, and the factor `Q_n^(-(3/2 + 2h))` is the
residual unit of the band, not growth. The bands of the statement have `n > 5 × 10⁶⁹`
(`Schedule.lt_band`), so the lower bound that is proved is at most `exp (-(5 × 10⁶⁹)²)` in the
residual unit; this is no upper bound for the difference itself. The schedule, the constant `C`
and the thresholds come from existence statements and are not evaluated. The bands with
`2^(n+1) ≤ 3 a₀` are not covered; the fields are at rest for `t < 1 - 1 / a₀` (`Flow.rest`), so
on the plane `z = 0` the bands with `2^(n+1) ≤ a₀` lie in the region of rest, and at most two
bands that meet later times are not covered (this count is arithmetic, not a Lean statement).
The first order `m₀` of the growth of the derivatives is not evaluated. Nothing is said about
what a solution does when the force is perturbed and held fixed.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 5.4 and Proposition 9.9, Step 2: the sum (9.21) and its cutoff scales; the scales (6.1);
  Section 10.1: Proposition 10.1; Section 10.4: the rescaling (10.22).
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.GappedFlow

open ProblemStatement CorrectionInitialization
open DiagonalJetBounds (uncutPrefix)
open PhysicalOscillation (point radialComponent)
open PhysicalResidualJetBounds (residual residualDegree)
open StageWindow (velocity pressure)

/-! ## Schedules -/

/-- A schedule of cutoff scales: the scales are positive, strictly increasing, and every cutoff
acts below the threshold `q_big` of the stages. Every schedule that the summation admits is one
(`Flow.toSchedule`), and a finite stage sum needs no more (`NavierStokes.TruncatedFlow`). -/
structure Schedule (B N0 : ℕ) (a : ℕ → ℕ) : Prop where
  /-- The scales are positive. -/
  pos : ∀ j, 0 < a j
  /-- The scales increase strictly. -/
  mono : StrictMono a
  /-- Every cutoff acts below the threshold `q_big` of the stages. -/
  small : ∀ j, 1 / (a j : ℝ) < SelectedCandidateConstruction.qbig B N0

/-- The scales of a schedule are positive real numbers. -/
theorem Schedule.cast_pos {B N0 : ℕ} {a : ℕ → ℕ} (S : Schedule B N0 a) (j : ℕ) :
    (0 : ℝ) < ((a j : ℕ) : ℝ) :=
  Nat.cast_pos.2 (S.pos j)

/-- The scales of a schedule are monotone as real numbers. -/
theorem Schedule.cast_monotone {B N0 : ℕ} {a : ℕ → ℕ} (S : Schedule B N0 a) :
    Monotone fun j ↦ ((a j : ℕ) : ℝ) :=
  fun _ _ hij ↦ Nat.cast_le.2 (S.mono.monotone hij)

/-- Every cutoff of a schedule acts below `2^(-5 × 10⁶⁹)`: `1 / a_j < 2^(-5 × 10⁶⁹)`, because
`1 / a_j < q_big` and `q_big ≤ 2^(-5 × 10⁶⁹)` (`FirstBand.qbig_le`).

Why it matters: the fields of a schedule are at rest until `1 / a₀` before the singular time
(`Schedule.rest`), so they start to move later than `2^(-5 × 10⁶⁹)` before it. -/
theorem Schedule.one_div_lt {B N0 : ℕ} {a : ℕ → ℕ} (S : Schedule B N0 a) (j : ℕ) :
    1 / (a j : ℝ) < (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) :=
  (S.small j).trans_le (FirstBand.qbig_le _ _)

/-- A positive natural number `a₀` with `1 / a₀ < 2^(-M)` exceeds `2^M`. -/
theorem two_zpow_lt_of_one_div_lt {a₀ : ℕ} {M : ℤ} (ha₀ : 0 < a₀)
    (h : 1 / (a₀ : ℝ) < (2 : ℝ) ^ (-M)) : (2 : ℝ) ^ M < (a₀ : ℝ) := by
  rw [zpow_neg, ← one_div] at h
  exact (one_div_lt_one_div (Nat.cast_pos.2 ha₀) (zpow_pos (by norm_num) _)).1 h

/-- Every scale of a schedule exceeds `2^(5 × 10⁶⁹)`.

Why it matters: this is the size of the cutoff scales as a number; the bands beyond the first
cutoff inherit it (`Schedule.lt_band`).
Proof idea: `Schedule.one_div_lt`, inverted by `two_zpow_lt_of_one_div_lt`. -/
theorem Schedule.two_zpow_lt {B N0 : ℕ} {a : ℕ → ℕ} (S : Schedule B N0 a) (j : ℕ) :
    (2 : ℝ) ^ (5 * 10 ^ 69 : ℤ) < (a j : ℝ) :=
  two_zpow_lt_of_one_div_lt (S.pos j) (S.one_div_lt j)

/-- A band `n` with `3 a₀ < 2^(n+1)`, for natural numbers `a₀` and `M` with `2^M < a₀`, has
`n > M`. -/
theorem lt_band_of_zpow_lt {a₀ n M : ℕ} (h : (2 : ℝ) ^ (M : ℤ) < (a₀ : ℝ))
    (hn : 3 * a₀ < 2 ^ (n + 1)) : M < n := by
  rw [zpow_natCast] at h
  have h3 : (2 : ℝ) ^ ((M + 1 : ℕ) : ℤ) < (2 : ℝ) ^ ((n + 1 : ℕ) : ℤ) := by
    rw [zpow_natCast, zpow_natCast, pow_succ]
    have h' : ((3 * a₀ : ℕ) : ℝ) < ((2 ^ (n + 1) : ℕ) : ℝ) := Nat.cast_lt.2 hn
    push_cast at h'
    have hpos : (0 : ℝ) < 2 ^ M := by positivity
    linarith
  have h4 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
  exact Nat.succ_lt_succ_iff.1 (Int.ofNat_lt.1 h4)

/-- **The bands beyond the first cutoff are beyond `5 × 10⁶⁹`.** For a schedule `a`, a band `n`
with `3 a₀ < 2^(n+1)` has `n > 5 × 10⁶⁹`. For the flow of a schedule with gaps these are the
bands in which the oscillation of the force is proved (`exists_oscillation_of_gaps`); the lower
bound `exp (-C n²)`, `C ≥ 1`, that is proved there is at most `exp (-(5 × 10⁶⁹)²)`.

Why it matters: it says how deep the scales of the statement on the oscillation lie.
Proof idea: `2^(5 × 10⁶⁹) < a₀` (`Schedule.two_zpow_lt`) and `3 a₀ < 2^(n+1)` give
`2^(5 × 10⁶⁹ + 1) < 2^(n+1)` (`lt_band_of_zpow_lt`). -/
theorem Schedule.lt_band {B N0 : ℕ} {a : ℕ → ℕ} (S : Schedule B N0 a) {n : ℕ}
    (hn : 3 * a 0 < 2 ^ (n + 1)) : 5 * 10 ^ 69 < n :=
  lt_band_of_zpow_lt (by have h := S.two_zpow_lt 0; push_cast; exact h) hn

/-- **Schedules exist.** For every budget, threshold and lower bound there is a schedule with
`lower ≤ a₀`: the arithmetic progression `a_j = max lower (m + 1) + j` with `1 / (m + 1) < q_big`.

Why it matters: the definition `Schedule` has an instance above every lower bound, with no use
of the summation lemma; the cut flow of `NavierStokes.TruncatedFlow` is stated for such
schedules.
Proof idea: the progression is positive and strictly increasing, and every term is at least
`m + 1`, so `1 / a_j ≤ 1 / (m + 1) < q_big`. -/
theorem exists_schedule (B N0 lower : ℕ) : ∃ a : ℕ → ℕ, lower ≤ a 0 ∧ Schedule B N0 a := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (SelectedCandidateConstruction.qbig_pos B N0)
  refine ⟨fun j ↦ max lower (m + 1) + j, le_max_left _ _, fun j ↦ ?_, fun i j hij ↦ ?_,
    fun j ↦ ?_⟩
  · have h1 : m + 1 ≤ max lower (m + 1) := le_max_right _ _
    omega
  · exact Nat.add_lt_add_left hij _
  · have h1 : m + 1 ≤ max lower (m + 1) + j := (le_max_right _ _).trans (Nat.le_add_right _ _)
    have h2 : ((m : ℝ) + 1) ≤ ((max lower (m + 1) + j : ℕ) : ℝ) := by exact_mod_cast h1
    exact (one_div_le_one_div_of_le (by positivity) h2).trans_lt hm

/-- **Rest before the first cutoff, for any stage sequences.** For a schedule `a`, the compact
velocity and pressure built from the cut sums of any stage sequences `A`, `D`, `P` vanish at
every time `t < 1 - 1 / a₀`: there `a_j q ≥ a₀ (1 - t) > 1` for every `j`, so every cutoff is
zero.

Why it matters: this is the late start of every flow built from cut sums with a schedule, the
full sum (`Flow.rest`) and the sum cut after finitely many cycles
(`NavierStokes.TruncatedFlow.rest`). -/
theorem Schedule.rest {B N0 : ℕ} {a : ℕ → ℕ} (S : Schedule B N0 a) (A D : ℕ → VelocityField)
    (P : ℕ → PressureField) {t : ℝ} (ht : t < 1 - 1 / (a 0 : ℝ)) (x : ℝ^3) :
    R3CompactCandidate.velocity
        (SolenoidalDiagonal.potentialSum (fun j ↦ ((a j : ℕ) : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
        (SolenoidalDiagonal.potentialSum (fun j ↦ ((a j : ℕ) : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x) = 0 ∧
      R3CompactCandidate.pressure
        (SolenoidalDiagonal.potentialSum (fun j ↦ ((a j : ℕ) : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) P) (t, x) = 0 := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have hw : ((t, x) : SpaceTime).1 < 1 - 1 / (a 0 : ℝ) := ht
  exact ⟨LateRest.velocity_eq_zero
      (LateRest.potentialSum_eventually_zero hh hh1 S.pos S.mono.monotone A hw)
      (LateRest.potentialSum_early hh hh1 S.pos S.mono.monotone D hw),
    LateRest.pressure_eq_zero (LateRest.potentialSum_early hh hh1 S.pos S.mono.monotone P hw)⟩

/-! ## The fields of a schedule -/

section Fields

variable (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (a : ℕ → ℕ)

/-- The fields of the schedule `a` with the force `f`: `a` is a `Schedule` (positive, strictly
increasing, `1 / a_j < q_big`), the compact fields `StageWindow.velocity B N0 hN a`,
`StageWindow.pressure B N0 hN a` of the stages summed with `a` have the properties of
Theorem 1.1 at viscosity one with the force `f`, for some compact set, and `f` is flat at the
singular point `(1, 0)`. For a schedule that the summation admits, some force has `Flow`
(`exists_flow_of_witnessAt`), and then every force that gives the fields the properties of
Theorem 1.1 has it (`Flow.of_candidate`). -/
structure Flow (f : VelocityField) : Prop extends Schedule B N0 a where
  /-- The properties of Theorem 1.1 at viscosity one, for some compact set. -/
  candidate : ∃ K : Set ℝ^3, NavierStokesR3.ProblemStatement.CandidateProperties 1
    (velocity B N0 hN a) (pressure B N0 hN a) f K
  /-- All derivatives of the force vanish at the singular point. -/
  flat : FlatAt f ((1 : ℝ), (0 : ℝ^3))

end Fields

variable {B N0 : ℕ} {hN : SelectedCarrierGeometry.geometricThreshold ≤ N0} {a : ℕ → ℕ}

/-- Every schedule that the summation admits has a force with `Flow`: the compact force of
Lemma 10.3 for the fields of the schedule.

Why it matters: the premise `Flow` of the statements of this module holds for every schedule
that the summation lemma admits, the schedules with gaps of `exists_flow_of_gaps` among them.
Proof idea: the witness holds the localized fields and their force;
`NavierStokesR3.SelectedCandidate.of_localized_fields` gives the properties of Theorem 1.1 and
`NavierStokes.LateRest.flatAt_compactForce` the flatness of the force. -/
theorem exists_flow_of_witnessAt (w : SelectedCandidateAssembly.WitnessAt B N0 hN a) :
    ∃ f : VelocityField, Flow B N0 hN a f := by
  obtain ⟨hs, ea, eb, ep, forcing, hc, hf, -, -, hjets⟩ := w
  obtain ⟨-, hpos, -, hmono, -, hsmall, -, -⟩ := hs
  exact ⟨_, ⟨hpos, hmono, hsmall⟩, ⟨_, NavierStokesR3.SelectedCandidate.of_localized_fields hc hf⟩,
    LateRest.flatAt_compactForce hf fun n ↦ by rw [hjets n 0, LateRest.boundaryLimits_zero]⟩

/-- **The fields fix the force.** If the fields of the schedule `a` have `Flow` with some force,
then every force `f` that gives them the properties of Theorem 1.1 at viscosity one, with any
compact set, has `Flow`: it is the residual of the fields for `0 < t < 1`, and it is flat at the
singular point because both forces are smooth and agree at the points before time one, so that
their derivatives of every order agree at the singular point by continuity
(`StageWindow.flatAt_of_candidate`). The equations do not prescribe its values at times
`t > 1`; they are not used.

Why it matters: a statement for every force with `Flow` is a statement for every force that
gives the named fields the properties of Theorem 1.1, so it does not depend on a choice of the
force. -/
theorem Flow.of_candidate {f₀ f : VelocityField} (F : Flow B N0 hN a f₀) {K : Set ℝ^3}
    (hc : NavierStokesR3.ProblemStatement.CandidateProperties 1 (velocity B N0 hN a)
      (pressure B N0 hN a) f K) : Flow B N0 hN a f := by
  obtain ⟨K₀, hc₀⟩ := F.candidate
  exact ⟨F.toSchedule, ⟨K, hc⟩, StageWindow.flatAt_of_candidate hc hc₀ F.flat⟩

/-! ## Rest, the core and the origin -/

namespace Flow

variable {f : VelocityField}

/-- **Rest before the first cutoff.** The velocity and the pressure of the schedule `a` vanish
at every time `t < 1 - 1 / a₀`.

Why it matters: the flow starts as late as the first cutoff scale says, and `exists_flow` has
schedules with `a₀` above any bound.
Proof idea: `Schedule.rest` for the stages of the construction. -/
theorem rest (F : Flow B N0 hN a f) {t : ℝ} (ht : t < 1 - 1 / (a 0 : ℝ)) (x : ℝ^3) :
    velocity B N0 hN a (t, x) = 0 ∧ pressure B N0 hN a (t, x) = 0 :=
  F.toSchedule.rest _ _ _ ht x

/-- Where the velocity or the pressure of the schedule `a` is not zero, `1 - t < q_big`. -/
theorem sub_lt_qbig (F : Flow B N0 hN a f) {t : ℝ} {x : ℝ^3}
    (hne : velocity B N0 hN a (t, x) ≠ 0 ∨ pressure B N0 hN a (t, x) ≠ 0) :
    1 - t < SelectedCandidateConstruction.qbig B N0 := by
  by_contra hcon
  have ht : t < 1 - 1 / (a 0 : ℝ) := by linarith [F.small 0, not_lt.1 hcon]
  obtain ⟨hu, hp⟩ := F.rest ht x
  rcases hne with h | h
  · exact h hu
  · exact h hp

/-- **The scale of motion.** At every time `t < 1` at which the velocity or the pressure of the
schedule `a` is not zero at some point, `10⁵⁵⁸ ≤ (1 - t)^(-h)`, with `h` the exponent of the
construction. This holds for every schedule `a` and force `f` with `Flow B N0 hN a f`; the
first cutoff scale of such a schedule exceeds `2^(5 × 10⁶⁹)` (`Schedule.two_zpow_lt`).

Why it matters: up to the amplitude `j`, `(1 - t)^(-h)` is the factor by which the speed at the
origin exceeds the self-similar rate `(1 - t)^(-1/2)` (`Flow.speed_mul_sqrt`). The fluid moves
only at times at which this factor is at least `10⁵⁵⁸`, so a computation that zooms into the
blowup has to reach such times before it sees any motion.
Proof idea: where the fields are not zero, `1 - t < q_big` (`Flow.sub_lt_qbig`: earlier they are
at rest), and `τ^(-h) ≥ 10⁵⁵⁸` for `0 < τ ≤ q_big`
(`NavierStokes.BandScales.selected_rpow_neg_ge`). -/
@[answers zoom : family]
theorem motion_scale (F : Flow B N0 hN a f) {t : ℝ} (ht : t < 1) {x : ℝ^3}
    (hne : velocity B N0 hN a (t, x) ≠ 0 ∨ pressure B N0 hN a (t, x) ≠ 0) :
    (10 ^ 558 : ℝ) ≤ (1 - t) ^ (-SelectedPrimary.h) :=
  BandScales.selected_rpow_neg_ge B N0 (sub_pos.2 ht) (F.sub_lt_qbig hne).le

/-- **The core.** There are `c > 0` and `T < 1` such that for `T < t < 1` and `‖x‖ < c √(1 - t)`
the velocity of the schedule `a` is the base velocity at `(t, x)`. -/
theorem exists_core (F : Flow B N0 hN a f) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ x : ℝ^3,
      ‖x‖ < c * Real.sqrt (1 - t) →
      velocity B N0 hN a (t, x) =
        AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (t, x) :=
  AxisymmetricCore.exists_core (SelectedCandidateAssembly.exteriorStages B N0 hN) F.mono (F.pos 0)

/-- **The velocity at the origin.** There is `T < 1` such that for `T < t < 1` the velocity of
the schedule `a` at the origin is `j (1 - t)^(-(1/2 + h)) e_z`, with `h` the exponent and `j` the
axis amplitude of the construction.

Why it matters: the speed at the origin is known exactly at late times, for every admitted
schedule, and it is unbounded as `t ↑ 1`.
Proof idea: at late times the velocity is the base velocity on a ball around the origin
(`NavierStokes.CriticalNorms.exists_velocity_origin` for the stages of the construction). -/
theorem origin (F : Flow B N0 hN a f) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → velocity B N0 hN a (t, 0) =
      (SelectedPrimary.nominal.axis.j * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h))) •
        NavierStokes.ProblemStatement.coordinateVector 2 :=
  CriticalNorms.exists_velocity_origin (SelectedCandidateAssembly.exteriorStages B N0 hN) F.mono
    (F.pos 0)

/-- **The speed at the origin in units of the viscous length.** There is `T < 1` such that for
`T < t < 1`, `‖u (t, 0)‖ √(1 - t) = j (1 - t)^(-h)`, with `u` the velocity of the schedule `a`.

Why it matters: at viscosity one the left side is the Reynolds number at the axis
(`NavierStokesR3.axisReynolds`), and the right side grows without bound as `t ↑ 1`: the blowup
is faster than the self-similar rate by the factor `(1 - t)^(-h)`.
Proof idea: the norm of the value of `Flow.origin`, times `√(1 - t) = (1 - t)^(1/2)`. -/
theorem speed_mul_sqrt (F : Flow B N0 hN a f) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
      ‖velocity B N0 hN a (t, 0)‖ * Real.sqrt (1 - t) =
        SelectedPrimary.nominal.axis.j * (1 - t) ^ (-SelectedPrimary.h) := by
  obtain ⟨T, hT, ho⟩ := F.origin
  refine ⟨T, hT, fun t hTt ht ↦ ?_⟩
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hj := SelectedPrimary.nominal.axis.small.j_pos
  have hnorm : ‖NavierStokes.ProblemStatement.coordinateVector 2‖ = 1 := by
    simp [NavierStokes.ProblemStatement.coordinateVector]
  rw [ho t hTt ht, norm_smul, hnorm, mul_one, Real.norm_eq_abs,
    abs_of_pos (mul_pos hj (Real.rpow_pos_of_pos hτ _)), Real.sqrt_eq_rpow, mul_assoc,
    ← Real.rpow_add hτ]
  congr 2
  ring

/-- **The refined properties, for every schedule.** The fields of every schedule with `Flow`
have `NavierStokesR3.RefinedProperties`: rest until `2^(-5 × 10⁶⁹)` before the singular time, a
force that is flat at the singular point, the exactly axisymmetric core and the exact velocity
at the origin.

Why it matters: the properties of `NavierStokesR3.breakdown_refined` do not depend on the
choice of the schedule, so they hold together with the statements for schedules with gaps.
Proof idea: `Flow.rest` with `1 / a₀ < q_big ≤ 2^(-5 × 10⁶⁹)`, the flatness in `Flow`,
`Flow.exists_core` with the rotation invariance of the base velocity, and `Flow.origin`. -/
theorem refined (F : Flow B N0 hN a f) :
    NavierStokesR3.RefinedProperties (velocity B N0 hN a) (pressure B N0 hN a) f := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hq : SelectedCandidateConstruction.qbig B N0 ≤ (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) :=
    FirstBand.qbig_le _ _
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) := zpow_pos (by norm_num) _
  have hrest : ∀ t : ℝ, t ≤ 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) → ∀ x : ℝ^3,
      velocity B N0 hN a (t, x) = 0 ∧ pressure B N0 hN a (t, x) = 0 :=
    fun t ht x ↦ F.rest (by linarith [F.small 0]) x
  obtain ⟨c, hc0, T, hT, hcore⟩ := F.exists_core
  obtain ⟨T₀, hT₀, ho⟩ := F.origin
  refine ⟨hrest, ?_, F.flat, ⟨c, hc0, T, hT, fun t hTt ht x hx θ ↦ ?_⟩,
    SelectedPrimary.h, SelectedPrimary.nominal.axis.j, hh,
    SelectedPrimary.nominal.axis.small.h_le, SelectedPrimary.nominal.axis.small.j_pos, T₀, hT₀,
    ho⟩
  · obtain ⟨K, hK⟩ := F.candidate
    exact hK.force_eq_zero_of_rest (by linarith) fun t ht x ↦ hrest t ht.le x
  · rw [hcore t hTt ht x hx, hcore t hTt ht _ (by rwa [AxisymmetricCore.norm_frame])]
    exact AxisymmetricCore.annularVelocity_frame _ _ _ _ ht θ x

/-! ## The force between two cutoffs -/

/-- **The force in the window of a stage.** At a point `(t, x)` with `3/4 < t < 1`, `x` on the
plateau of the spatial cutoff, `a_J q < 1/2` and `1 < a_(J+1) q`, the force is the
Navier–Stokes residual of the uncut stage-`J` field.

Why it matters: between two cutoffs the force of the summed flow is the force of one stage, so
the lower bounds for the residuals of the stages apply to it.
Proof idea: near the point the cutoffs of the stages up to `J` are one and the later ones are
zero (`NavierStokes.StageWindow.potentialSum_eventuallyEq_uncutPrefix`), and the localization
of Proposition 10.1 does nothing there (`NavierStokes.StageWindow.force_eq_residual`). -/
theorem window (F : Flow B N0 hN a f) (J : ℕ) {t : ℝ} {x : ℝ^3} (ht : 3 / 4 < t) (ht1 : t < 1)
    (hx : x ∈ SpatialLocalization.plateau)
    (hlo : (a J : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < 1 / 2)
    (hhi : 1 < (a (J + 1) : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x)) :
    f (t, x) = navierStokesResidual (StageOscillation.velocity B N0 hN J)
      (StageOscillation.pressure B N0 hN J) t x := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have hw : ((t, x) : SpaceTime) ∈ PhysicalWaveSum.preterminal := ht1
  have hq := (PhysicalWaveSum.physicalQ_smoothAt hh hh1 hw).continuousAt
  have hqpos := PhysicalWaveSum.physicalQ_pos hh hh1 hw
  have hbpos : ∀ J, (0 : ℝ) < ((a J : ℕ) : ℝ) := fun J ↦ Nat.cast_pos.2 (F.pos J)
  have hbmono : Monotone fun J ↦ ((a J : ℕ) : ℝ) :=
    fun _ _ hij ↦ Nat.cast_le.2 (F.mono.monotone hij)
  exact StageWindow.force_eq_residual
    (A' := uncutPrefix (SelectedCandidateAssembly.potentialStages B N0 hN) (J + 1))
    (B' := uncutPrefix (SelectedCandidateAssembly.directStages B N0 hN) (J + 1))
    (P' := uncutPrefix (SelectedCandidateAssembly.pressureStages B N0 hN) (J + 1))
    F.candidate.choose_spec ht ht1 hx
    (StageWindow.potentialSum_eventuallyEq_uncutPrefix hbpos hbmono hq hqpos _ J hlo hhi)
    (StageWindow.potentialSum_eventuallyEq_uncutPrefix hbpos hbmono hq hqpos _ J hlo hhi)
    (StageWindow.potentialSum_eventuallyEq_uncutPrefix hbpos hbmono hq hqpos _ J hlo hhi)

/-- **The force between two cutoffs on the plane `z = 0`.** At a point of the plane `z = 0`
with `3/4 < t < 1`, `r² < 1/32`, `a_J (1 - t) < 1/2` and `1 < a_(J+1) (1 - t)` the force is the
residual of the uncut stage-`J` field: on that plane the similarity scale is `1 - t`.

Why it matters: the points of the oscillation of the stage residuals lie on this plane, and
there the condition on the cutoffs is a condition on the time alone.
Proof idea: `Flow.window`, with `q = 1 - t` on the plane
(`NavierStokes.StageWindow.physicalQ_point`) and the points with `r² < 1/32` on the plateau
(`NavierStokes.StageWindow.point_mem_plateau`). -/
theorem eq_residual_of_scale (F : Flow B N0 hN a f) (J : ℕ) {t r : ℝ}
    (ht34 : 3 / 4 < t) (ht : t < 1) (hr2 : r ^ 2 < 1 / 32)
    (hlo : (a J : ℝ) * (1 - t) < 1 / 2) (hhi : 1 < (a (J + 1) : ℝ) * (1 - t)) (φ : ℝ) :
    f (point t r φ 0) = residual (StageOscillation.velocity B N0 hN J)
      (StageOscillation.pressure B N0 hN J) (point t r φ 0) := by
  have hqφ := StageWindow.physicalQ_point ht r φ
  have h1 : (a J : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (point t r φ 0) < 1 / 2 := by
    rw [hqφ]
    exact hlo
  have h2 : 1 < (a (J + 1) : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (point t r φ 0) := by
    rw [hqφ]
    exact hhi
  exact F.window J (x := AxisymmetricResidual.pack (r * Real.cos φ) (r * Real.sin φ) 0) ht34 ht
    (StageWindow.point_mem_plateau t hr2 φ) h1 h2

end Flow

/-! ## Every band has a slow time between two cutoffs -/

/-- If `x u = T` with `u > 0`, `2 a T < u` and `u < a' T`, then `a x < 1/2` and `1 < a' x`. -/
private theorem window_of_slowTime {aJ aJ1 u x T : ℝ} (hu : 0 < u) (hx : x * u = T)
    (hlo : 2 * aJ * T < u) (hhi : u < aJ1 * T) : aJ * x < 1 / 2 ∧ 1 < aJ1 * x := by
  have hxe : x = T / u := by rw [← hx, mul_div_cancel_right₀ _ hu.ne']
  constructor
  · rw [hxe, ← mul_div_assoc, div_lt_iff₀ hu]
    linarith
  · rw [hxe, ← mul_div_assoc, lt_div_iff₀ hu]
    linarith

/-- The slow time of band `n` in terms of the power of two: `(1 - t) 2ⁿ = (1 - t) / Q_n`. -/
theorem sub_mul_two_pow (n : ℕ) (t : ℝ) : (1 - t) * 2 ^ n = (1 - t) / ChartScales.Q n := by
  rw [eq_div_iff (ChartScales.Q_pos n).ne', mul_assoc, mul_comm ((2 : ℝ) ^ n),
    StageWindow.Q_mul_pow, mul_one]

/-- For `γ > 2` there is a step `ε > 0` with `(1 + ε)³ ≤ γ / 2` and `(1 + ε)³ ≤ 4/3`: the number
`min ((γ - 2) / 8) (1 / 10)`. -/
theorem exists_grid_step {γ : ℝ} (hγ : 2 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 3 ≤ γ / 2 ∧ (1 + ε) ^ 3 ≤ 4 / 3 := by
  have h1 : min ((γ - 2) / 8) (1 / 10) ≤ (γ - 2) / 8 := min_le_left _ _
  have h2 : min ((γ - 2) / 8) (1 / 10) ≤ 1 / 10 := min_le_right _ _
  have h0 : 0 < min ((γ - 2) / 8) (1 / 10) := lt_min (by linarith) (by norm_num)
  refine ⟨min ((γ - 2) / 8) (1 / 10), h0, ?_, ?_⟩
  · nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0,
      mul_le_mul_of_nonneg_left h2 h0.le,
      mul_le_mul_of_nonneg_left h2 (mul_pos h0 h0).le]
  · nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0,
      mul_le_mul_of_nonneg_left h2 h0.le,
      mul_le_mul_of_nonneg_left h2 (mul_pos h0 h0).le]

/-- **A grid point inside an interval of slow times.** Let `ε > 0`, `1/2 ≤ lo`,
`(1 + ε)³ lo ≤ hi ≤ 2` and `4 ≤ (1 + ε)^m`. Then some point `T_i = (1 + ε)^i / 2` of the
geometric grid with `i ≤ m` has `lo < T_i - ε/4` and `T_i + ε/4 < hi`. -/
theorem exists_grid_point {ε lo hi : ℝ} (hε : 0 < ε) (hlo : 1 / 2 ≤ lo)
    (hratio : (1 + ε) ^ 3 * lo ≤ hi) (hhi : hi ≤ 2) {m : ℕ} (hm : 4 ≤ (1 + ε) ^ m) :
    ∃ i : ℕ, i ≤ m ∧ lo < 1 / 2 * (1 + ε) ^ i - ε / 4 ∧ 1 / 2 * (1 + ε) ^ i + ε / 4 < hi := by
  classical
  have h1 : (1 : ℝ) ≤ 1 + ε := by linarith
  have hloε : ε / 2 ≤ lo * ε := by nlinarith
  have hcube : (1 + ε) ^ 3 * lo = (1 + ε) ^ 2 * lo + (1 + ε) ^ 2 * (lo * ε) := by ring
  have hsq : (1 : ℝ) ≤ (1 + ε) ^ 2 := one_le_pow₀ h1
  have hsqlo : (1 + ε) * lo ≤ (1 + ε) ^ 2 * lo := by nlinarith
  have hstep : lo * ε ≤ (1 + ε) ^ 2 * (lo * ε) := by nlinarith
  -- the least grid point above `lo`
  have hex : ∃ i : ℕ, lo < 1 / 2 * (1 + ε) ^ i := ⟨m, by linarith⟩
  have hspec : lo < 1 / 2 * (1 + ε) ^ Nat.find hex := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, pow_zero] at hspec
      linarith
    · exact h
  have hprev : 1 / 2 * (1 + ε) ^ (Nat.find hex - 1) ≤ lo :=
    not_lt.1 (Nat.find_min hex (Nat.sub_lt hpos one_pos))
  have hsucc : (1 + ε) ^ Nat.find hex = (1 + ε) ^ (Nat.find hex - 1) * (1 + ε) := by
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  have hle : 1 / 2 * (1 + ε) ^ Nat.find hex ≤ (1 + ε) * lo := by
    rw [hsucc]
    nlinarith
  have hlt : lo * ε < 1 / 2 * (1 + ε) ^ Nat.find hex * ε := mul_lt_mul_of_pos_right hspec hε
  have hle' : 1 / 2 * (1 + ε) ^ Nat.find hex * (1 + ε) ≤ (1 + ε) ^ 2 * lo := by nlinarith
  -- the next grid point lies in the interval, with the margin `ε / 4` on both sides
  refine ⟨Nat.find hex + 1, ?_, ?_, ?_⟩
  · by_contra hcon
    have hmi : m ≤ Nat.find hex := by omega
    have hpow : (1 + ε) ^ m ≤ (1 + ε) ^ Nat.find hex := pow_le_pow_right₀ h1 hmi
    linarith
  · rw [pow_succ]
    linarith
  · rw [pow_succ]
    linarith

/-- **Every band has an interval of slow times between two cutoffs.** Let `γ > 2`, `ε > 0` with
`(1 + ε)³ ≤ γ / 2` and `(1 + ε)³ ≤ 4/3`, `a` a strictly increasing schedule with `a₀ > 0` and
`γ a_J ≤ a_(J+1)`, and `n` a band with `3 a₀ < 2^(n+1)`. Then there are a stage `J` with
`a_J < 2ⁿ` and `1/2 ≤ lo`, `(1 + ε)³ lo ≤ hi ≤ 2` such that every scale `x` with slow time
`lo < x 2ⁿ < hi` has `a_J x < 1/2` and `1 < a_(J+1) x`: the cutoffs of the stages up to `J` are
one there and the later ones are zero. -/
theorem exists_window_interval {γ ε : ℝ} (hε3 : (1 + ε) ^ 3 ≤ γ / 2)
    (hε4 : (1 + ε) ^ 3 ≤ 4 / 3) (hmono : StrictMono a) (hpos : 0 < a 0)
    (hgap : ∀ J, γ * (a J : ℝ) ≤ a (J + 1)) {n : ℕ} (h0 : 3 * a 0 < 2 ^ (n + 1)) :
    ∃ (J : ℕ) (lo hi : ℝ), a J < 2 ^ n ∧ 1 / 2 ≤ lo ∧ (1 + ε) ^ 3 * lo ≤ hi ∧ hi ≤ 2 ∧
      ∀ x : ℝ, lo < x * 2 ^ n → x * 2 ^ n < hi →
        (a J : ℝ) * x < 1 / 2 ∧ 1 < (a (J + 1) : ℝ) * x := by
  classical
  have hu : (0 : ℝ) < 2 ^ n := by positivity
  have hapos : ∀ J, (0 : ℝ) < a J := fun J ↦
    Nat.cast_pos.2 (lt_of_lt_of_le hpos (hmono.monotone (Nat.zero_le J)))
  have ha0 : a 0 < 2 ^ n := by
    have h := pow_succ 2 n
    omega
  -- the last stage `J₀` whose scale is below `2ⁿ`; the next scale is at least `2ⁿ`
  set J₀ := Nat.findGreatest (fun J ↦ a J < 2 ^ n) (2 ^ n) with hJ₀
  have hspec : a J₀ < 2 ^ n :=
    Nat.findGreatest_spec (P := fun J ↦ a J < 2 ^ n) (Nat.zero_le _) ha0
  have hnext : 2 ^ n ≤ a (J₀ + 1) := by
    by_contra hcon
    have hlt : a (J₀ + 1) < 2 ^ n := not_le.1 hcon
    have hb : J₀ + 1 ≤ 2 ^ n := by
      have h1 : J₀ + 1 ≤ a (J₀ + 1) := hmono.le_apply
      omega
    have h2 : J₀ + 1 ≤ J₀ := Nat.le_findGreatest (P := fun J ↦ a J < 2 ^ n) hb hlt
    omega
  have hspecR : (a J₀ : ℝ) < 2 ^ n := by exact_mod_cast hspec
  have hnextR : (2 : ℝ) ^ n ≤ a (J₀ + 1) := by exact_mod_cast hnext
  by_cases hA : 3 * a J₀ ≤ 2 ^ (n + 1)
  · -- the window of stage `J₀` reaches the slow time `3/4`
    have hAR : 3 * (a J₀ : ℝ) ≤ 2 * 2 ^ n := by
      have h : ((3 * a J₀ : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := Nat.cast_le.2 hA
      push_cast at h
      rw [pow_succ] at h
      linarith
    have hρ1 : (2 : ℝ) ^ n / a (J₀ + 1) ≤ 1 := (div_le_one (hapos _)).2 hnextR
    have hρσ : γ / 2 * (2 ^ n / (a (J₀ + 1) : ℝ)) ≤ 2 ^ n / (2 * (a J₀ : ℝ)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (hapos _) (mul_pos two_pos (hapos _))]
      nlinarith [mul_le_mul_of_nonneg_left (hgap J₀) hu.le]
    have hσ : (3 / 4 : ℝ) ≤ 2 ^ n / (2 * (a J₀ : ℝ)) := by
      rw [le_div_iff₀ (mul_pos two_pos (hapos _))]
      linarith
    have hρ0 : (0 : ℝ) ≤ 2 ^ n / a (J₀ + 1) := (div_pos hu (hapos _)).le
    refine ⟨J₀, max (1 / 2) (2 ^ n / (a (J₀ + 1) : ℝ)), min 2 (2 ^ n / (2 * (a J₀ : ℝ))), hspec,
      le_max_left _ _, ?_, min_le_left _ _, fun x hx1 hx2 ↦ window_of_slowTime hu rfl ?_ ?_⟩
    · rcases max_cases (1 / 2 : ℝ) (2 ^ n / (a (J₀ + 1) : ℝ)) with ⟨he, -⟩ | ⟨he, -⟩
      · rw [he]
        exact le_min (by linarith) (by linarith)
      · rw [he]
        refine le_min ?_ ?_
        · nlinarith
        · exact (mul_le_mul_of_nonneg_right hε3 hρ0).trans hρσ
    · have h := (lt_div_iff₀ (mul_pos two_pos (hapos J₀))).1
        (lt_of_lt_of_le hx2 (min_le_right _ _))
      linarith
    · have h := (div_lt_iff₀ (hapos (J₀ + 1))).1 (lt_of_le_of_lt (le_max_right _ _) hx1)
      linarith
  · -- otherwise the window of the stage before `J₀` starts below the slow time `3/2`
    have hBR : 2 * (2 : ℝ) ^ n < 3 * a J₀ := by
      have h : ((2 ^ (n + 1) : ℕ) : ℝ) < ((3 * a J₀ : ℕ) : ℝ) := Nat.cast_lt.2 (not_le.1 hA)
      push_cast at h
      rw [pow_succ] at h
      linarith
    obtain ⟨K, hK⟩ : ∃ K, J₀ = K + 1 := by
      rcases Nat.eq_zero_or_pos J₀ with h | h
      · rw [h] at hA
        exact absurd h0.le hA
      · exact ⟨J₀ - 1, by omega⟩
    rw [hK] at hspec hspecR hBR
    have hlo1 : (1 : ℝ) < 2 ^ n / a (K + 1) := (one_lt_div (hapos _)).2 hspecR
    have hlo2 : (2 : ℝ) ^ n / a (K + 1) < 3 / 2 := by
      rw [div_lt_iff₀ (hapos _)]
      linarith
    have hloσ : γ / 2 * (2 ^ n / (a (K + 1) : ℝ)) ≤ 2 ^ n / (2 * (a K : ℝ)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (hapos _) (mul_pos two_pos (hapos _))]
      nlinarith [mul_le_mul_of_nonneg_left (hgap K) hu.le]
    have hlo0 : (0 : ℝ) ≤ 2 ^ n / a (K + 1) := (div_pos hu (hapos _)).le
    refine ⟨K, 2 ^ n / (a (K + 1) : ℝ), min 2 (2 ^ n / (2 * (a K : ℝ))),
      (hmono (Nat.lt_succ_self K)).trans hspec, by linarith, le_min ?_ ?_, min_le_left _ _,
      fun x hx1 hx2 ↦ window_of_slowTime hu rfl ?_ ?_⟩
    · nlinarith
    · exact (mul_le_mul_of_nonneg_right hε3 hlo0).trans hloσ
    · have h := (lt_div_iff₀ (mul_pos two_pos (hapos K))).1
        (lt_of_lt_of_le hx2 (min_le_right _ _))
      linarith
    · have h := (div_lt_iff₀ (hapos (K + 1))).1 hx1
      linarith

/-! ## Oscillation in the angle -/

/-- The field `g` oscillates in the angle in band `n`, at viscosity `ν`: there are a time
`t < 1`, a radius `r > 0` and two different angles `θ`, `θ'` with
`√ν exp (-C n²) ≤ Q_n^(3/2 + 2h) (g(t, r, θ, 0) · e_r(θ) - g(t, r, θ', 0) · e_r(θ'))`, with the
exponent `h = SelectedPrimary.h` of the profile of the construction, at points
of the plane `z = 0` at the scale of band `n`: `(1 - t) / Q_n ∈ (1/2, 2)` and the profile radius
of `r / √ν` lies strictly between the two edge radii of the active annulus. At `ν = 1` this is
the statement of `StageOscillation.exists_physical_oscillation_ge` for one band. -/
def Oscillates (ν : ℝ) (g : SpaceTime → ℝ^3) (C : ℝ) (n : ℕ) : Prop :=
  ∃ t r θ θ' : ℝ, t < 1 ∧ 0 < r ∧ θ ≠ θ' ∧
    (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧
    ChartScales.Q n ^ (-(1 / 2 : ℝ)) * (r / Real.sqrt ν) /
        Real.sqrt ((1 - t) / ChartScales.Q n) ∈
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ∧
    Real.sqrt ν * Real.exp (-(C * (n : ℝ) ^ 2)) ≤
      ChartScales.Q n ^ residualDegree SelectedPrimary.h *
        (radialComponent θ (g (point t r θ 0)) - radialComponent θ' (g (point t r θ' 0)))

/-- The rescaling (10.22) to viscosity `ν > 0` keeps the oscillation in a band: if `g`
oscillates in the angle in band `n` at viscosity one with the constant `C`, the rescaled field
`(t, x) ↦ √ν g (t, x/√ν)` oscillates in band `n` at viscosity `ν` with the same `C`.

Why it matters: the oscillation of the force is proved at viscosity one and passes to every
positive viscosity with the same bands and the same constant.
Proof idea: the same time and angles, and the radius `√ν r`; the rescaling multiplies the radial
components by `√ν`. -/
theorem Oscillates.at_viscosity {g : VelocityField} {C : ℝ} {n : ℕ} (h : Oscillates 1 g C n)
    {ν : ℝ} (hν : 0 < ν) :
    Oscillates ν (NavierStokesR3.ViscosityScaling.scaledVelocity ν g) C n := by
  obtain ⟨t, r, θ, θ', ht, hr, hθ, hT, hρ, hb⟩ := h
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  rw [Real.sqrt_one, div_one] at hρ
  rw [Real.sqrt_one, one_mul] at hb
  refine ⟨t, Real.sqrt ν * r, θ, θ', ht, mul_pos hs hr, hθ, hT, ?_, ?_⟩
  · rw [mul_div_cancel_left₀ r hs.ne']
    exact hρ
  · rw [StageWindow.scaledVelocity_point hν g t r θ, StageWindow.scaledVelocity_point hν g t r θ',
      StageWindow.radialComponent_smul, StageWindow.radialComponent_smul]
    calc Real.sqrt ν * Real.exp (-(C * (n : ℝ) ^ 2))
        ≤ Real.sqrt ν * (ChartScales.Q n ^ residualDegree SelectedPrimary.h *
            (radialComponent θ (g (point t r θ 0)) - radialComponent θ' (g (point t r θ' 0)))) :=
          mul_le_mul_of_nonneg_left hb hs.le
      _ = _ := by ring

/-- **The oscillation in a band depends on the field before the singular time only.** If two
fields agree at the times `0 < t < 1` and one oscillates in the angle in a band `n ≥ 1`, so does
the other: the points of a band `n ≥ 1` have `0 < t < 1`.

Why it matters: two forces of the same fields agree before the singular time, so the oscillation
of one is the oscillation of the other
(`NavierStokesR3.QuantitativeProperties.of_candidate`). -/
theorem Oscillates.congr {g g' : SpaceTime → ℝ^3} {ν C : ℝ} {n : ℕ} (h : Oscillates ν g C n)
    (hn : 1 ≤ n) (heq : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ^3, g (t, x) = g' (t, x)) :
    Oscillates ν g' C n := by
  obtain ⟨t, r, θ, θ', ht, hr, hθ, hT, hρ, hb⟩ := h
  have ht0 := StageWindow.pos_of_mem_strip hn hT
  have h1 : g (point t r θ 0) = g' (point t r θ 0) := heq t ⟨ht0, ht⟩ _
  have h2 : g (point t r θ' 0) = g' (point t r θ' 0) := heq t ⟨ht0, ht⟩ _
  refine ⟨t, r, θ, θ', ht, hr, hθ, hT, hρ, ?_⟩
  rw [← h1, ← h2]
  exact hb

/-- Band `n` has a point of the plane `z = 0` off the axis (`r > 0`), at the scale of the band
(`(1 - t) / Q_n ∈ (1/2, 2)`) and inside the cone `r² / 2 ≤ X (1 - t)`, where
`c exp (-C n²) ≤ ‖g‖`. -/
def LowerAt (c X C : ℝ) (g : SpaceTime → ℝ^3) (n : ℕ) : Prop :=
  ∃ t r θ : ℝ, t < 1 ∧ 0 < r ∧ (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧
    r ^ 2 / 2 ≤ X * (1 - t) ∧ c * Real.exp (-(C * (n : ℝ) ^ 2)) ≤ ‖g (point t r θ 0)‖

/-- For every `L` there is a band `n ≥ L` with `LowerAt c X C g n`: a point of the plane `z = 0`
at the scale of band `n`, inside the cone `r² / 2 ≤ X (1 - t)`, where `c exp (-C n²) ≤ ‖g‖`.
This is the hypothesis of `StageWindow.not_gevreyAt_of_point_lower`. -/
def LowerOnBands (c X C : ℝ) (g : SpaceTime → ℝ^3) : Prop :=
  ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ LowerAt c X C g n

/-! ## Schedules with gaps -/

/-- **Every schedule with gaps gives a force that oscillates in the angle in every band `n` with
`3 a₀ < 2^(n+1)`.** Above the geometric threshold there is a constant `C ≥ 1` such that for
every ratio `γ > 2` there are thresholds `N J`, one for each stage, with the following property.
For every schedule `a` and every force `f` with `Flow B N0 hN a f`: if `2^(N J) ≤ a_J` and
`γ a_J ≤ a_(J+1)` for every stage `J`, then `f` oscillates in the angle in every band `n` with
`3 a₀ < 2^(n+1)`: there are a time, a radius and two angles on the plane `z = 0`, at the scale
of band `n`, at which the radial components of `f` differ by at least `exp (-C n²)` in the
residual unit `Q_n^(-(3/2 + 2h))` of the band (`Oscillates 1 f C n`). The constant depends only
on the budget `B` and the threshold `N0`, the thresholds also on `γ`; none is evaluated. For
`γ = 2` nothing is proved; every admitted schedule has ratios at least `2`. That schedules with
these premises exist, for every `γ` and all thresholds, is `exists_flow_of_gaps`. The bands of
the statement have `n > 5 × 10⁶⁹` (`Schedule.lt_band`). By `Flow.of_candidate` the forces with
`Flow` are all forces that give the fields of the schedule the properties of Theorem 1.1 at
viscosity one.

Why it matters: for these flows the force is not zero in any band beyond the first cutoff, at
every scale down to the singular point, and the lower bound is the same for every force of the
named fields. The exclusion of the Gevrey classes and the growth of the derivatives of the
force follow from it (`NavierStokesR3.QuantitativeProperties`).
Proof idea: a gap `γ > 2` leaves, in every such band, an interval of slow times between two
cutoffs (`exists_window_interval`) that contains a point of a fixed geometric grid with a margin
(`exists_grid_point`). There the force is the residual of one stage
(`Flow.eq_residual_of_scale`), which oscillates near every prescribed slow time from a band on
(`NavierStokes.StageOscillation.exists_physical_oscillation_near`); the thresholds `N J` put
the band beyond these bands for the finitely many grid points. -/
@[answers force analytic : family]
theorem exists_oscillation_of_gaps (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, 2 < γ → ∃ N : ℕ → ℕ, ∀ (a : ℕ → ℕ) (f : VelocityField),
      Flow B N0 hN a f → (∀ J, 2 ^ N J ≤ a J) → (∀ J, γ * (a J : ℝ) ≤ a (J + 1)) →
      ∀ n : ℕ, 3 * a 0 < 2 ^ (n + 1) → Oscillates 1 f C n := by
  classical
  obtain ⟨N₁, hN₁⟩ := StageWindow.exists_band_neighbourhood
  obtain ⟨C, hC, hall⟩ := StageOscillation.exists_physical_oscillation_near (B := B) hN
  refine ⟨C, hC, fun γ hγ ↦ ?_⟩
  -- a geometric grid of slow times, and the thresholds of its points
  obtain ⟨ε, hε, hε3, hε4⟩ := exists_grid_step hγ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 ≤ (1 + ε) ^ m :=
    (pow_unbounded_of_one_lt 4 (by linarith : (1 : ℝ) < 1 + ε)).imp fun _ h ↦ h.le
  have hμ : 0 < ε / 4 := by positivity
  let Nfun : ℕ → ℕ → ℕ := fun i J ↦
    if h : 1 / 2 * (1 + ε) ^ i ∈ Ioo (1 / 2 : ℝ) 2 then
      Classical.choose (hall _ h (ε / 4) hμ J) else 0
  refine ⟨fun J ↦ max ((Finset.range (m + 1)).sup fun i ↦ Nfun i J) N₁,
    fun a f F hbig hgap n h0 ↦ ?_⟩
  -- a stage `J` whose window between two cutoffs meets the band, and a grid point inside it
  obtain ⟨J, lo, hi, hJ, hlo, hratio, hhi, hwin⟩ :=
    exists_window_interval hε3 hε4 F.mono (F.pos 0) hgap h0
  obtain ⟨i, him, hi1, hi2⟩ := exists_grid_point hε hlo hratio hhi hm
  have hTi : 1 / 2 * (1 + ε) ^ i ∈ Ioo (1 / 2 : ℝ) 2 := ⟨by linarith, by linarith⟩
  -- the band lies beyond the thresholds of stage `J`
  have hthr : max ((Finset.range (m + 1)).sup fun i ↦ Nfun i J) N₁ ≤ n := by
    have h1 : 2 ^ max ((Finset.range (m + 1)).sup fun i ↦ Nfun i J) N₁ < 2 ^ (n + 1) := by
      have h2 : 2 ^ max ((Finset.range (m + 1)).sup fun i ↦ Nfun i J) N₁ ≤ a J := hbig J
      have h3 := pow_succ 2 n
      omega
    exact Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right one_lt_two).1 h1)
  have hni : Nfun i J ≤ n :=
    (Finset.le_sup (f := fun i ↦ Nfun i J) (Finset.mem_range.2 (Nat.lt_succ_of_le him))).trans
      ((le_max_left _ _).trans hthr)
  have hnN : N₁ ≤ n := (le_max_right _ _).trans hthr
  have hNi : Nfun i J = Classical.choose (hall _ hTi (ε / 4) hμ J) := by
    simp only [Nfun, hTi, ↓reduceDIte]
  rw [hNi] at hni
  -- the residual of stage `J` oscillates at a time whose slow time is near the grid point
  obtain ⟨t, r, θ, θ', ht, hr, hθ, hnear, hT, hρ, hb⟩ :=
    Classical.choose_spec (hall _ hTi (ε / 4) hμ J) n hni
  obtain ⟨ht34, hr2⟩ := hN₁ n hnN t r ht hr hT hρ.2
  obtain ⟨hnlo, hnhi⟩ := abs_le.1 hnear
  have hTe := sub_mul_two_pow n t
  -- that time lies between the cutoffs `J` and `J + 1`, where the force is this residual
  obtain ⟨hlo', hhi'⟩ := hwin (1 - t) (by rw [hTe]; linarith) (by rw [hTe]; linarith)
  refine ⟨t, r, θ, θ', ht, hr, hθ, hT, ?_, ?_⟩
  · rw [Real.sqrt_one, div_one]
    exact hρ
  · rw [Real.sqrt_one, one_mul, F.eq_residual_of_scale J ht34 ht hr2 hlo' hhi' θ,
      F.eq_residual_of_scale J ht34 ht hr2 hlo' hhi' θ']
    exact hb

/-- **Schedules with prescribed ratios and thresholds exist.** For every real `γ`, every sequence
of thresholds `N`, every `lower` and every gap function `G` there is a schedule `a` with
`lower ≤ a₀`, `G j (a_j) ≤ a_(j+1)`, `2^(N J) ≤ a_J` and `γ a_J ≤ a_(J+1)` for every stage, whose
fields `StageWindow.velocity B N0 hN a`, `StageWindow.pressure B N0 hN a` have `Flow` with some
force. So the premises of `exists_oscillation_of_gaps` hold for some schedule, for every ratio
and all thresholds. The schedule is one of `SelectedCandidateAssembly.gapped_witness`; it is not
evaluated.

Why it matters: without it `exists_oscillation_of_gaps` could be a statement about no schedule
at all.
Proof idea: `gapped_witness` with the lower bound `max lower (2^(N 0))` and the gap function
`max (G J x) (max (2^(N (J + 1))) (⌈γ⌉ x))`, then `exists_flow_of_witnessAt`. -/
theorem exists_flow_of_gaps (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (γ : ℝ) (N : ℕ → ℕ) (lower : ℕ) (G : ℕ → ℕ → ℕ) :
    ∃ a : ℕ → ℕ, lower ≤ a 0 ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧ (∀ J, 2 ^ N J ≤ a J) ∧
      (∀ J, γ * (a J : ℝ) ≤ a (J + 1)) ∧ ∃ f : VelocityField, Flow B N0 hN a f := by
  obtain ⟨a, hlower, hG, w⟩ := SelectedCandidateAssembly.gapped_witness B N0 hN
    (max lower (2 ^ N 0)) (fun J x ↦ max (G J x) (max (2 ^ N (J + 1)) (⌈γ⌉₊ * x)))
  refine ⟨a, (le_max_left _ _).trans hlower, fun j ↦ (le_max_left _ _).trans (hG j),
    fun J ↦ ?_, fun J ↦ ?_, exists_flow_of_witnessAt w⟩
  · cases J with
    | zero => exact (le_max_right _ _).trans hlower
    | succ J => exact (le_max_left _ _).trans ((le_max_right _ _).trans (hG J))
  · have h : ⌈γ⌉₊ * a J ≤ a (J + 1) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (hG J))
    calc γ * (a J : ℝ) ≤ (⌈γ⌉₊ : ℝ) * (a J : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil γ) (Nat.cast_nonneg _)
      _ ≤ a (J + 1) := by exact_mod_cast h

/-- **Flows of Theorem 1.1 whose force oscillates in the angle in every band `n` with
`3 a₀ < 2^(n+1)`, with the fields named.** Above the geometric threshold there is a constant
`C ≥ 1` such that for every `lower` and every gap function `G` there is a schedule `a` with
`lower ≤ a₀`, `G j (a_j) ≤ a_(j+1)` and `3 a_j ≤ a_(j+1)` such that the fields
`StageWindow.velocity B N0 hN a`, `StageWindow.pressure B N0 hN a` have `Flow` with some force,
and EVERY force `f` with `Flow B N0 hN a f` oscillates in the angle (`Oscillates 1 f C n`) in
every band `n` with `3 a₀ < 2^(n+1)`. By `Flow.of_candidate` these are all forces that give the
fields the properties of Theorem 1.1. The schedule is one of `exists_flow_of_gaps` for the
thresholds of `exists_oscillation_of_gaps` at the ratio `3`. A larger ratio is a choice of the
gap function. For another admitted schedule the oscillation is `exists_oscillation_of_gaps`,
not this theorem; it asks for one `γ > 2` with `γ a_J ≤ a_(J+1)` for every `J` (ratios above
`2` that approach `2` are not covered) and for the stage thresholds `2^(N J) ≤ a_J`, where `N`
depends on `γ`. The schedule and `C` are not evaluated; `C` does not depend on `lower` or
`G`.

Why it matters: this is the existence statement behind `NavierStokesR3.breakdown_quantitative`:
a flow of the construction, with the fields named, for which every admissible force is not zero
in any band beyond the first cutoff. The schedule is an existential witness, not every
schedule.
Proof idea: `exists_oscillation_of_gaps` at the ratio `3` gives thresholds, and
`exists_flow_of_gaps` gives a schedule above them with the ratio `3`, the lower bound and the
gaps. -/
@[answers force : construction]
theorem exists_flow (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (lower : ℕ) (G : ℕ → ℕ → ℕ), ∃ a : ℕ → ℕ,
      lower ≤ a 0 ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧ (∀ j, 3 * a j ≤ a (j + 1)) ∧
      (∃ f : VelocityField, Flow B N0 hN a f) ∧
      ∀ f : VelocityField, Flow B N0 hN a f →
        ∀ n : ℕ, 3 * a 0 < 2 ^ (n + 1) → Oscillates 1 f C n := by
  obtain ⟨C, hC, hall⟩ := exists_oscillation_of_gaps B N0 hN
  obtain ⟨N, hosc⟩ := hall 3 (by norm_num)
  refine ⟨C, hC, fun lower G ↦ ?_⟩
  obtain ⟨a, hlower, hG, hbig, hgap, hf⟩ := exists_flow_of_gaps B N0 hN 3 N lower G
  exact ⟨a, hlower, hG, fun j ↦ by exact_mod_cast hgap j, hf,
    fun f F ↦ hosc a f F hbig hgap⟩

/-! ## From the oscillation to a lower bound -/

/-- **From the oscillation in a band to a lower bound in that band.** For `ν > 0` and a band
`n ≥ 1`: if a field oscillates in the angle at viscosity `ν` in band `n` with the constant `C`,
there is a point of the plane `z = 0` at the scale of band `n`, in the cone
`r² / 2 ≤ ν X_b (1 - t)` with `X_b` the right end of the active annulus, where
`√ν exp (-(C + 1) n²) ≤ ‖f‖`: `LowerAt (√ν) (ν X_b) (C + 1) f n`.

Why it matters: a difference between two angles becomes a lower bound for the norm of the field
at one point, the form in which the criteria for Gevrey classes and for the growth of the
derivatives take it.
Proof idea: if the radial components at two points differ by `d`, one of the two values has
norm at least `d / 2`; the residual unit `Q_n^(-(3/2 + 2h))` is at least one, and
`exp (-C n²) / 2 ≥ exp (-(C + 1) n²)` for `n ≥ 1`
(`NavierStokes.StageWindow.exists_norm_ge_of_oscillation`). The radius of the point lies below
the right edge radius, which gives the cone. -/
theorem Oscillates.exists_norm_ge {f : VelocityField} {ν C : ℝ} {n : ℕ}
    (h : Oscillates ν f C n) (hν : 0 < ν) (hn : 1 ≤ n) :
    LowerAt (Real.sqrt ν) (ν * NominalConeAssembly.activeRight SelectedPrimary.nominal) (C + 1)
      f n := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hdeg : 0 ≤ residualDegree SelectedPrimary.h := by
    unfold PhysicalResidualJetBounds.residualDegree CoordinateAlgebra.A
    linarith
  obtain ⟨t, r, θ, θ', ht, hr, -, hT, hρ, hb⟩ := h
  have hQpos := ChartScales.Q_pos n
  have hT0 : 0 < (1 - t) / ChartScales.Q n := lt_trans (by norm_num) hT.1
  have hcone' := StageWindow.sq_div_two_le_of_profileRadius (div_pos hr hs) hT0 hρ.2
  have hcone : r ^ 2 / 2 ≤
      ν * NominalConeAssembly.activeRight SelectedPrimary.nominal * (1 - t) := by
    rw [div_pow, Real.sq_sqrt hν.le] at hcone'
    have h1 := mul_le_mul_of_nonneg_left hcone' hν.le
    have h2 : ν * (r ^ 2 / ν / 2) = r ^ 2 / 2 := by
      field_simp
    linarith
  have hb' : Real.exp (-(C * (n : ℝ) ^ 2)) ≤
      ChartScales.Q n ^ residualDegree SelectedPrimary.h *
        (radialComponent θ ((Real.sqrt ν)⁻¹ • f (point t r θ 0)) -
          radialComponent θ' ((Real.sqrt ν)⁻¹ • f (point t r θ' 0))) := by
    rw [StageWindow.radialComponent_smul, StageWindow.radialComponent_smul, ← mul_sub,
      mul_left_comm, le_inv_mul_iff₀ hs]
    exact hb
  have hexp : ∀ V : ℝ^3,
      Real.exp (-(C + 1) * (n : ℝ) ^ 2) ≤ ‖(Real.sqrt ν)⁻¹ • V‖ →
      Real.sqrt ν * Real.exp (-((C + 1) * (n : ℝ) ^ 2)) ≤ ‖V‖ := by
    intro V h
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), le_inv_mul_iff₀ hs, neg_mul] at h
    exact h
  rcases StageWindow.exists_norm_ge_of_oscillation hn hQpos
    (ChartScales.Q_le_one _) hdeg hb' with h | h
  · exact ⟨t, r, θ, ht, hr, hT, hcone, hexp _ h⟩
  · exact ⟨t, r, θ', ht, hr, hT, hcone, hexp _ h⟩

/-- **From the oscillation in every large band to a lower bound at a point of infinitely many
bands.** For `ν > 0`, if a field oscillates in the angle at viscosity `ν` in every band
`n ≥ n₁` with the constant `C`, then it has `LowerOnBands (√ν) (ν X_b) (C + 1)`: for every `L`
there is a band `n ≥ L` with a point of the plane `z = 0` at the scale of band `n`, in the cone
`r² / 2 ≤ ν X_b (1 - t)`, where `√ν exp (-(C + 1) n²) ≤ ‖f‖` (`Oscillates.exists_norm_ge` in the
band `max (max L n₁) 1`).

Why it matters: `LowerOnBands` is the hypothesis of
`NavierStokes.StageWindow.not_gevreyAt_of_point_lower`, so a flat field that oscillates in every
large band is in no Gevrey class at the singular point and is not real-analytic there. -/
theorem lowerOnBands_of_oscillates {f : VelocityField} {ν C : ℝ} (hν : 0 < ν) {n₁ : ℕ}
    (hosc : ∀ n : ℕ, n₁ ≤ n → Oscillates ν f C n) :
    LowerOnBands (Real.sqrt ν) (ν * NominalConeAssembly.activeRight SelectedPrimary.nominal)
      (C + 1) f := fun L ↦
  ⟨max (max L n₁) 1, (le_max_left _ _).trans (le_max_left _ _),
    (hosc _ ((le_max_right _ _).trans (le_max_left _ _))).exists_norm_ge hν (le_max_right _ _)⟩

/-! ## Growth of the derivatives -/

/-- **Growth of the derivatives on a ball around the singular point.**
`DerivativeGrowth g X A ρ`: there is an order `m₀` such that for every order `m ≥ m₀`, every
bound `B` for the derivative of order `m` of `g` in `(t, x)` on the ball of radius `ρ` around
the singular point `(1, 0)`, in the norm of `ℝ × ℝ³`, satisfies
`m! C₀⁻ᵐ exp (κ m² - A / 4) ≤ B`, with `C₀ = √(2 X + 1) 2^(1/2 - h)` and
`κ = ((1/2 - h) log 2)² / (4 A)`; `h` is the exponent of the selected profile. The definition
is meant for `X ≥ 0`, `A > 0` and `ρ > 0`, as in the theorems that prove it. Then, in words:
the supremum of the derivative of order `m` on the ball, in `[0, ∞]`, is at least that number,
and a bound `C Rᵐ (m!)ˢ` of a Gevrey class grows more slowly, for every `s`. Outside this range
the predicate says something else: for `X ≤ -1/2` and `ρ > 0` it holds for a trivial reason
(the constant `C₀` is zero, and a division by zero is zero), and for `ρ ≤ 0` it is false (every
real number bounds the derivative on the empty ball). The order `m₀` is not evaluated. -/
def DerivativeGrowth (g : VelocityField) (X A ρ : ℝ) : Prop :=
  ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ B : ℝ,
    (∀ y ∈ Metric.ball ((1 : ℝ), (0 : ℝ^3)) ρ, ‖iteratedFDeriv ℝ m g y‖ ≤ B) →
    (m.factorial : ℝ) / (Real.sqrt (2 * X + 1) * (2 : ℝ) ^ (1 / 2 - SelectedPrimary.h)) ^ m *
      Real.exp (((1 / 2 - SelectedPrimary.h) * Real.log 2) ^ 2 * (m : ℝ) ^ 2 / (4 * A) -
        A / 4) ≤ B

/-- **Growth of the derivatives of a flat field with a lower bound in every large band.** Let `g`
be a field on space-time that is flat at the singular point `(1, 0)` and smooth on the ball of
radius `ρ > 0` around it, in the norm of `ℝ × ℝ³`. Suppose that for some `X ≥ 0`, `c > 0` and
`C`, **every** band `n ≥ n₁` has a point of the plane `z = 0` at the scale of the band, in the
cone `r² / 2 ≤ X (1 - t)`, where `c exp (-C n²) ≤ ‖g‖` (`LowerAt c X C g n`). Then for every
`A > 0` with `C < A` the derivatives of `g` grow on the ball as in `DerivativeGrowth g X A ρ`:
for every order `m` from some order on, every bound `B` for `‖Dᵐ g‖` on the ball satisfies
`m! C₀⁻ᵐ exp (κ m² - A / 4) ≤ B`, with `C₀ = √(2 X + 1) 2^(1/2 - h)` and
`κ = ((1/2 - h) log 2)² / (4 A)`. The first order depends on `ρ`, `c`, `n₁` and the other
constants and is not evaluated. The proof is `FlatAt.le_iteratedFDeriv_bound` along the points
of the bands; a lower bound in infinitely many bands only (`LowerOnBands`) does not give it.
The conclusion bounds from below every uniform bound for the derivative of order `m` on the
ball; it is not a lower bound for each value of the derivative.

Why it matters: this is the quantitative form of "in no Gevrey class": a bound `C Rᵐ (m!)ˢ` of a
Gevrey class grows more slowly than `m! C₀⁻ᵐ exp (κ m²)`, for every `s`. It is applied to every
admissible force of the named fields
(`NavierStokesR3.QuantitativeProperties.force_derivative_ge_of_candidate`) and to the curl of
the force (`NavierStokes.ForceCurl.CurlLowerAt.derivativeGrowth`).
Proof idea: the point of band `l` lies within `C₀ (2^(-(1/2 - h)))ˡ` of the singular point
(`NavierStokes.ForceGevrey.norm_sub_singular_le_pow`), inside the ball for large `l`, and there
`exp (-A l²) ≤ c exp (-C l²) ≤ ‖g‖` for large `l`, because `C < A`. These points are the
hypotheses of Taylor's inequality at the flat point in the form
`NavierStokes.FlatAt.le_iteratedFDeriv_bound`. -/
@[answers analytic : lemma]
theorem exists_le_iteratedFDeriv_bound {g : VelocityField}
    (hflat : FlatAt g ((1 : ℝ), (0 : ℝ^3))) {c X C A : ℝ} (hX : 0 ≤ X) (hc : 0 < c)
    (hA : 0 < A) (hCA : C < A) {n₁ : ℕ} (hlow : ∀ n : ℕ, n₁ ≤ n → LowerAt c X C g n)
    {ρ : ℝ} (hρ : 0 < ρ) (hg : ContDiffOn ℝ ∞ g (Metric.ball ((1 : ℝ), (0 : ℝ^3)) ρ)) :
    DerivativeGrowth g X A ρ := by
  unfold DerivativeGrowth
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  set a : ℝ := 1 / 2 - SelectedPrimary.h with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ (-a) := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : (2 : ℝ) ^ (-a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hC₀ : 0 < Real.sqrt (2 * X + 1) * (2 : ℝ) ^ a :=
    mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.rpow_pos_of_pos (by norm_num) _)
  -- the bands whose points lie in the ball
  have htend : Tendsto (fun l : ℕ ↦ Real.sqrt (2 * X + 1) * (2 : ℝ) ^ a *
      ((2 : ℝ) ^ (-a)) ^ l) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul
      (Real.sqrt (2 * X + 1) * (2 : ℝ) ^ a)
    rwa [mul_zero] at h0
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds hρ))
  -- the bands in which `exp (-A n²) ≤ c exp (-C n²)`
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, ∀ n : ℕ, n₂ ≤ n →
      Real.exp (-A * (n : ℝ) ^ 2) ≤ c * Real.exp (-(C * (n : ℝ) ^ 2)) := by
    have hδ : 0 < A - C := sub_pos.2 hCA
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge (max 1 (-Real.log c / (A - C)))
    refine ⟨n₂, fun n hn ↦ ?_⟩
    have hn' : max 1 (-Real.log c / (A - C)) ≤ (n : ℝ) := hn₂.trans (by exact_mod_cast hn)
    have h1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hn'
    have h2 : -Real.log c ≤ (n : ℝ) * (A - C) :=
      (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hn')
    have h3 : -Real.log c ≤ (A - C) * (n : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hδ.le (sub_nonneg.2 h1), mul_nonneg (mul_nonneg hδ.le
        (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ n)]
    calc Real.exp (-A * (n : ℝ) ^ 2)
        = Real.exp (-((A - C) * (n : ℝ) ^ 2)) * Real.exp (-(C * (n : ℝ) ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (Real.log c) * Real.exp (-(C * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      _ = c * Real.exp (-(C * (n : ℝ) ^ 2)) := by rw [Real.exp_log hc]
  -- one point for each band from `l₁` on
  have hpts : ∀ l : ℕ, ∃ w : SpaceTime, max (max n₁ n₂) (max n₃ 1) ≤ l →
      w ∈ Metric.ball ((1 : ℝ), (0 : ℝ^3)) ρ ∧
      ‖w - ((1 : ℝ), (0 : ℝ^3))‖ ≤
        Real.sqrt (2 * X + 1) * (2 : ℝ) ^ a * ((2 : ℝ) ^ (-a)) ^ l ∧
      Real.exp (-A * (l : ℝ) ^ 2) ≤ ‖g w‖ := by
    intro l
    by_cases hl : max (max n₁ n₂) (max n₃ 1) ≤ l
    · have hl1 : n₁ ≤ l := ((le_max_left _ _).trans (le_max_left _ _)).trans hl
      have hl2 : n₂ ≤ l := ((le_max_right _ _).trans (le_max_left _ _)).trans hl
      have hl3 : n₃ ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
      have hl4 : 1 ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
      obtain ⟨t, r, θ, ht, hr, hT, hcone, hbound⟩ := hlow l hl1
      have hq2 : 1 - t ≤ 2 * ChartScales.Q l := by
        have h1 := (div_lt_iff₀ (ChartScales.Q_pos l)).1 hT.2
        linarith
      have hdist : ‖point t r θ 0 - ((1 : ℝ), (0 : ℝ^3))‖ ≤
          Real.sqrt (2 * X + 1) * (2 : ℝ) ^ a * ((2 : ℝ) ^ (-a)) ^ l :=
        ForceGevrey.norm_sub_singular_le_pow hh hh1 ht hX hl4
          (by rw [StageWindow.physicalQ_point ht]; exact hq2)
          (by rw [StageWindow.physicalQ_point ht, StageWindow.radialEnergy_point]; exact hcone)
      refine ⟨point t r θ 0, fun _ ↦ ⟨?_, hdist, (hn₂ l hl2).trans hbound⟩⟩
      rw [Metric.mem_ball, dist_eq_norm]
      exact hdist.trans_lt (hn₃ l hl3)
    · exact ⟨((1 : ℝ), (0 : ℝ^3)), fun h ↦ absurd h hl⟩
  choose x hx using hpts
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (1 / (2 : ℝ) ^ (-a)) = a * Real.log 2 := by
    rw [one_div, Real.log_inv, Real.log_rpow (by norm_num)]
    ring
  -- the orders `m` for which the best band lies beyond the first band with a point
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge
    (((max (max n₁ n₂) (max n₃ 1) : ℕ) + 1 / 2 : ℝ) * (2 * A) / (a * Real.log 2))
  refine ⟨m₀, fun m hm B hB ↦ ?_⟩
  have hm' : ((max (max n₁ n₂) (max n₃ 1) : ℕ) : ℝ) + 1 / 2 ≤
      m * Real.log (1 / (2 : ℝ) ^ (-a)) / (2 * A) := by
    rw [hlog, le_div_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (mul_pos ha0 hlog2)).1
      (hm₀.trans (by exact_mod_cast hm : (m₀ : ℝ) ≤ m))
    linarith
  -- Taylor's inequality at the flat point, along the points of the bands
  have h := hflat.le_iteratedFDeriv_bound Metric.isOpen_ball
    ((convex_ball _ ρ).starConvex (Metric.mem_ball_self hρ)) hg hC₀ hr0 hA
    (fun l hl ↦ hx l hl) hm' hB
  have hsq : Real.log ((2 : ℝ) ^ (-a)) ^ 2 = (a * Real.log 2) ^ 2 := by
    rw [Real.log_rpow (by norm_num)]
    ring
  rwa [hsq] at h

end NavierStokes.GappedFlow
