/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Quantitative.GappedFlow
import NavierStokes.Quantitative.CriticalNorms
import NavierStokes.Quantitative.AnalyticCore
import NavierStokes.Quantitative.Family
import Questions.NavierStokes

/-!
# Theorem 1.1 with quantitative properties

## Motivation

Theorem 1.1 of the paper is an existence statement: for every viscosity `ν > 0` there are a
velocity, a pressure and a smooth force of compact support whose flow from rest blows up at time
one. The questions `force` (Hou's second question; thought experiment `no-force`), `analytic`
(Hou's third question; thought experiment `analytic-force`) and `zoom` (Hou's fifth question;
thought experiments `zoom` and `depth`) ask about the force of such a flow and about its scales.
Which answers hold together, for one named flow, at every viscosity and for every admissible
force? `NavierStokesR3.breakdown_quantitative` names the fields (the compact fields of the
stages of the proof, summed with a schedule of cutoff scales that has gaps, rescaled to the
viscosity) and states, for every force that gives them the properties of Theorem 1.1, a list of
further properties that hold together: the properties of `NavierStokesR3.RefinedProperties`, a
start as late as one likes, the Reynolds number at the axis, lower bounds for the Lebesgue
norms of the velocity, a force that oscillates in the angle in every band `n` with
`3 a₀ < 2^(n+1)`, where `a₀` is the first cutoff scale, hence a force in no Gevrey class, with a
lower bound for the growth of its derivatives, and a velocity that at late times is not
analytic on any ball around the origin whose radius exceeds a fixed multiple of the parabolic
length `√(ν (1 - t))`.

## The idea

The properties are collected at viscosity one, for the fields of one schedule with gaps, and
then carried to every viscosity by the rescaling of the equations. Only the oscillation of the
force uses the gaps; the other properties hold for every schedule that the summation admits.
With the fields fixed, a force with the properties of Theorem 1.1 is their residual at the times
before the singular time, where all lower bounds are. So the list holds for every such force,
not only for the force that the construction produces.

The flow is the compact flow of Proposition 10.1 for the stages of the proof of Theorem 1.1,
summed with a schedule of cutoff scales that has gaps
(`NavierStokes.GappedFlow.exists_flow`, from
`NavierStokes.SelectedCandidateAssembly.gapped_witness`), rescaled to viscosity `ν` by (10.22).
The library cuts every term of the sum (9.21) with `χ(a_j q)`, the base term included, where
the paper leaves the base term uncut; the vanishing of the fields for `t < 1 - 1 / a₀` comes
from that cut.

## Main results

* **definition** `NavierStokesR3.axisReynolds`:
  `axisReynolds ν u t = ‖u (t, 0)‖ √(ν (1 - t)) / ν`, the speed at the origin times the viscous
  length of the time left, over the viscosity. It is invariant under the rescaling (10.22)
  (`NavierStokesR3.axisReynolds_scaled`). For the flow of the theorem it is `j (1 - t)^(-h)` for
  `t` close to `1`. It is not the angular Reynolds number `Re_θ` of the paper (Section 2.1),
  which is formed with the azimuthal speed, zero on the axis; the paper states that `Re_θ` is
  of the order `τ^(-h)`.
* **definition** `NavierStokesR3.QuantitativeProperties`: `QuantitativeProperties ν a₀ C u p f`
  is the list of properties, with the first cutoff scale `a₀` and the constant `C` of the
  oscillation of the force.
* **definition** `NavierStokesR3.scheduleVelocity`, `NavierStokesR3.schedulePressure`:
  `scheduleVelocity ν a`, `schedulePressure ν a` are the compact fields of the stages of the
  proof of Theorem 1.1, summed with the schedule `a` and rescaled to the viscosity `ν`.
* **construction** `NavierStokesR3.breakdown_quantitative`: there is a constant `C ≥ 1` such
  that for every `lower` and every gap function `G` there is a schedule `a` with `lower ≤ a₀`,
  `G j (a_j) ≤ a_(j+1)` and `3 a_j ≤ a_(j+1)` such that, for every `ν > 0`, the fields
  `scheduleVelocity ν a`, `schedulePressure ν a` have the properties of Theorem 1.1 with some
  force, and every force that gives them these properties has no global smooth solution of
  bounded energy from rest and has `QuantitativeProperties ν a₀ C`, with `a₀` the first scale of
  the schedule. The schedule is an existential witness: the statement is about the flows that
  this proof builds, not about every flow of Theorem 1.1.
* **construction** `NavierStokesR3.breakdown_quantitative_exists`,
  `NavierStokesR3.exists_quantitative_one`: the weaker form without the names of the fields,
  and the statement at viscosity one.
* **family** `NavierStokesR3.QuantitativeProperties.of_flow`: at viscosity one, for the fields
  of every schedule with `GappedFlow.Flow`, the oscillation of the force in the bands `n` with
  `3 a₀ < 2^(n+1)` is the only hypothesis for `QuantitativeProperties 1 a₀ C`; the other
  properties need no gaps.

The remaining statements are for every flow with `QuantitativeProperties ν a₀ C`, a family that
contains the flows of `breakdown_quantitative`.

* **family** `NavierStokesR3.QuantitativeProperties.of_candidate`,
  `NavierStokesR3.QuantitativeProperties.at_viscosity`: with the fields fixed, the properties
  do not depend on the choice of the force. The rescaling (10.22) carries the properties from
  viscosity one to viscosity `ν > 0`, for a smooth force, with the same `a₀` and `C`.
* **family** `NavierStokesR3.QuantitativeProperties.late`,
  `NavierStokesR3.QuantitativeProperties.force_oscillation`,
  `NavierStokesR3.QuantitativeProperties.lt_band`: the velocity and the pressure vanish for
  `t < 1 - 1 / m` when `0 < m ≤ a₀`, the force oscillates in the angle in every band from some
  band on, and the bands of the property `oscillation` have `n > 5 × 10⁶⁹`.
* **family** `NavierStokesR3.QuantitativeProperties.force_norm_ge`,
  `NavierStokesR3.QuantitativeProperties.force_lowerOnBands`,
  `NavierStokesR3.QuantitativeProperties.force_not_gevrey`,
  `NavierStokesR3.QuantitativeProperties.force_not_analytic`: the force has norm at least
  `√ν exp (-(C + 1) n²)` at a point of every band from some band on, is of Gevrey class `s` near
  the singular point for no real `s`, and is not real-analytic there.
* **family** `NavierStokesR3.QuantitativeProperties.force_derivative_ge`,
  `NavierStokesR3.QuantitativeProperties.force_derivative_ge_of_candidate`: the growth of the
  derivatives of the force. On every ball around the singular point on which the force is
  smooth, for every `A > C + 1` and every order `m` from some order on, every bound for the
  derivative of order `m` of the force in `(t, x)` is at least `m! C₀⁻ᵐ exp (κ m² - A / 4)`,
  with `C₀ = √(2 ν X_b + 1) 2^(1/2 - h)` and `κ = ((1/2 - h) log 2)² / (4 A)`. This holds on
  every ball for a force with the properties of Theorem 1.1, which is smooth.
* **family** `NavierStokesR3.QuantitativeProperties.axisReynolds_ge`: for `t < 1` close to `1`
  the Reynolds number at the axis is `j (1 - t)^(-h)` and at least `10⁵⁵⁸ j`. No number is known
  for `j`.
* **family** `NavierStokesR3.QuantitativeProperties.tendsto_eLpNorm_three`,
  `NavierStokesR3.QuantitativeProperties.lintegral_eq_top`: the `L³` norm of the velocity tends
  to infinity as `t ↑ 1`, and for `0 < a < ∞`, `0 < b ≤ ∞` with `2/a + 3/b ≤ 1` and every
  `T₀ < 1` the integral over `(T₀, 1)` of `‖u(t)‖_{L^b}^a` is infinite.
* **family** `NavierStokesR3.QuantitativeProperties.velocity_not_analytic_ball`: for every
  `R > 0` the velocity is not analytic on the ball of radius `R` around the origin for `t < 1`
  close to `1`, how close depending on `R`.

## Relations

* `breakdown_quantitative` is a corollary of `exists_quantitative_one`, with
  `QuantitativeProperties.at_viscosity`, `QuantitativeProperties.of_candidate` and
  `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`.
  `exists_quantitative_one` is a corollary of `NavierStokes.GappedFlow.exists_flow` and
  `QuantitativeProperties.of_flow`. `breakdown_quantitative_exists` is a corollary of
  `breakdown_quantitative`.
* `QuantitativeProperties.of_flow` collects `NavierStokes.GappedFlow.Flow.refined`,
  `NavierStokes.GappedFlow.Flow.rest`, `NavierStokes.GappedFlow.Schedule.one_div_lt`,
  `NavierStokes.GappedFlow.Flow.speed_mul_sqrt`, `NavierStokes.GappedFlow.Flow.motion_scale`,
  `NavierStokes.CriticalNorms.exists_concentrates` and
  `NavierStokes.AnalyticCore.not_analyticOnNhd_ball_of_scale`.
* The statements on the force are corollaries of the property `oscillation`: `force_norm_ge` by
  `NavierStokes.GappedFlow.Oscillates.exists_norm_ge`, `force_not_gevrey` and
  `force_not_analytic` by `NavierStokes.StageWindow.not_gevreyAt_of_point_lower`, and
  `force_derivative_ge` by `NavierStokes.GappedFlow.exists_le_iteratedFDeriv_bound`.
  `axisReynolds_ge` is a corollary of the properties `reynolds` and `motion`.
* Earlier results of the same kind: `NavierStokesR3.breakdown_refined` has
  `RefinedProperties`, without the names of the fields, and
  `NavierStokesR3.exists_gapped_flow_force_not_gevrey` has, for named fields and every force, a
  lower bound in infinitely many bands. Here the oscillation holds in every band beyond the
  first cutoff, one schedule serves every viscosity, and the properties hold together. No
  theorem derives the earlier statements from this one.
* A later general form: `NavierStokes.Experiments.Gaps.exists_quantitative_of_gaps` has the
  conclusion of `breakdown_quantitative` for every admitted schedule with gaps, and
  `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` treats the curl of the force for every
  admissible pressure, for the admitted schedules with gaps above its own stage thresholds.
* Used later: `NavierStokes.SelfSimilar.breakdown_not_selfSimilar`,
  `NavierStokes.Precision.Depth.breakdown_isStart`,
  `NavierStokes.LeiRen.HeatExterior.breakdown_quantitative_exterior`,
  `NavierStokes.AnalyticForce.breakdown_quantitative_curl_of_analyticAt`,
  `NavierStokes.Experiments.FlatCut.exists_schedule_cutForce` and
  `NavierStokes.Experiments.FlatAverage.exists_schedule_angularAverage` use
  `breakdown_quantitative` and state further properties of its schedules.
  `NavierStokes.ForceCurl.selected_exists_flow_curl` and
  `NavierStokes.Experiments.Gaps.exists_quantitative_of_gaps` use
  `QuantitativeProperties.of_flow`.

## What stays open

The statement is about flows that this proof builds, for schedules of cutoff scales with gaps,
not about every force that has a blowup, and not about every schedule. The clauses about the
force are for the named fields, with the pressure of the construction: this module proves
nothing for the same velocity with another pressure, or about the curl of the force. As a bare
existence statement the clause on the oscillation of the force, and what follows from it, would
say nothing about the construction: a change of the pressure changes the force by a gradient
that can be made to oscillate before time one, and the statements on balls around the singular
point (no Gevrey class, the growth of the derivatives) could also be met by a change of the
force after time one, which the equations do not prescribe (there the properties of Theorem 1.1
ask only for smoothness and compact support). Gevrey class and analyticity of the force are
meant for the force as a function of `(t, x)` together, on balls around the singular point, and
so is the growth of its derivatives; the order from which that growth holds is not evaluated.
The bands of the oscillation have `n > 5 × 10⁶⁹` (`QuantitativeProperties.lt_band`), so the
lower bound that is proved is at most `√ν exp (-(5 × 10⁶⁹)²)` in the residual unit; this is no
upper bound for the difference itself.
The fields vanish until `1 / a₀` before the singular time, which is later than
in `RefinedProperties` because `a₀ > 2^(5 × 10⁶⁹)`; a lower bound `lower` for `a₀` says more than
`RefinedProperties` only when `lower > 2^(5 × 10⁶⁹)`. The lower bound for the force is for its
radial component, as a difference between two angles at one time and one radius of each large
band, on the plane `z = 0`; it is smaller than every power of the band scale. For the norms of
the velocity only lower bounds are proved here; the one upper bound is the energy bound of
Theorem 1.1. Nothing here is a stability statement: nothing is said about the solution when the
force is perturbed and held fixed. For the analyticity of the velocity only the balls around the
origin of radius greater than `√(2 K) √(ν (1 - t))` are covered: nothing is proved for smaller
balls, among them the balls inside the axisymmetric core if its radius is smaller, or for
analyticity at the origin. The constants (`C`, `c`, `V`, `a₀`, the times) come from existence
statements, and `h`, `j` and `K` are the exponent, the axis amplitude and the swirl threshold
(`AnalyticCore.swirlThreshold`) of the profile that the library selects; none of them is
evaluated. The number `10⁵⁵⁸` is a lower bound for `(1 - t)^(-h)` that the explicit choices of
this library force (`NavierStokes.BandScales`), in the normalization of the theorem: the singular
time is one and the force acts in positive times. It is not a bound for the Reynolds number
`j (1 - t)^(-h)`, because no explicit positive lower bound is known for `j`
(`QuantitativeProperties.axisReynolds_ge`).

## Implementation notes

The field `QuantitativeProperties.large` is the conjunction of `0 < a₀` and
`1 / a₀ < 2^(-5 × 10⁶⁹)`. The equivalent inequality `2^(5 × 10⁶⁹) < a₀` is the derived lemma
`QuantitativeProperties.two_zpow_lt`; it is not used as the type of a field of the structure.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Section 2.1: the Reynolds numbers; Proposition 9.9, Step 2: the sum (9.21);
  Section 10.4: the rescaling (10.22).
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace NavierStokesR3

open ProblemStatement ViscosityScaling
open NavierStokes NavierStokes.CorrectionInitialization
open NavierStokes.GappedFlow (Oscillates LowerAt LowerOnBands)
open NavierStokes.CriticalNorms (Concentrates)

/-- The Reynolds number at the axis: the speed at the origin times the viscous length
`√(ν (1 - t))` of the time left before the singular time, over the viscosity. The speed is the
one at the origin, where the velocity of the flows of this folder is axial; the angular Reynolds
number of the paper is formed with the azimuthal speed, which vanishes on the axis. -/
def axisReynolds (ν : ℝ) (u : VelocityField) (t : ℝ) : ℝ :=
  ‖u (t, 0)‖ * Real.sqrt (ν * (1 - t)) / ν

/-- The Reynolds number at the axis is invariant under the rescaling (10.22): the velocity
rescaled to viscosity `ν > 0` has at viscosity `ν` the Reynolds number of the original velocity
at viscosity one. This holds for every velocity field.

Why it matters: a statement about the Reynolds number at the axis at viscosity one holds at
every positive viscosity for the rescaled flow.
Proof idea: the rescaling multiplies the speed at the origin by `√ν`, the viscous length
`√(ν (1 - t))` has another factor `√ν`, and the division by `ν` cancels both. -/
theorem axisReynolds_scaled {ν : ℝ} (hν : 0 < ν) (u : VelocityField) (t : ℝ) :
    axisReynolds ν (scaledVelocity ν u) t = axisReynolds 1 u t := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  have h0 : scaledVelocity ν u (t, 0) = Real.sqrt ν • u (t, 0) := by
    simp only [scaledVelocity, ViscosityScaling.rescale, smul_zero]
  unfold axisReynolds
  rw [h0, norm_smul, Real.norm_of_nonneg hs.le, Real.sqrt_mul hν.le, one_mul, div_one,
    div_eq_iff hν.ne']
  calc Real.sqrt ν * ‖u (t, 0)‖ * (Real.sqrt ν * Real.sqrt (1 - t))
      = Real.sqrt ν * Real.sqrt ν * (‖u (t, 0)‖ * Real.sqrt (1 - t)) := by ring
    _ = ‖u (t, 0)‖ * Real.sqrt (1 - t) * ν := by rw [Real.mul_self_sqrt hν.le]; ring

/-- Properties of a velocity `u`, a pressure `p` and a force `f` at viscosity `ν`, beyond those
of Theorem 1.1, with a natural number `a₀` (the first cutoff scale: the flow is at rest until
`1 / a₀` before the singular time, and the oscillation of the force is stated for the bands `n`
with `3 a₀ < 2^(n+1)`) and a constant `C` (of the oscillation of the force).
`NavierStokesR3.breakdown_quantitative` gives fields that have them, with one `C` for every
viscosity and every schedule that it produces. In the fields, `h = SelectedPrimary.h` is the
exponent and `j = SelectedPrimary.nominal.axis.j` the axis amplitude of the profile of the
construction: `0 < h ≤ 1/1000` and `j > 0` (`SelectedPrimary.outgoing.data.h_pos`,
`SelectedPrimary.nominal.axis.small.h_le`, `SelectedPrimary.nominal.axis.small.j_pos`); and
`K = AnalyticCore.swirlThreshold > 0` is the larger of the right end of its active cone and its
exterior radius, in the similarity variable `r² / (2 q)` (`AnalyticCore.swirlThreshold_pos`). -/
structure QuantitativeProperties (ν : ℝ) (a₀ : ℕ) (C : ℝ) (u : VelocityField)
    (p : PressureField) (f : VelocityField) : Prop where
  /-- Late vanishing of the flow and of the force, a force that is flat at the singular point,
  the exactly axisymmetric core and the exact velocity at the origin. -/
  refined : RefinedProperties u p f
  /-- `a₀ > 0` and `1 / a₀ < 2^(-5 × 10⁶⁹)`: the number `a₀` exceeds `2^(5 × 10⁶⁹)`
  (`QuantitativeProperties.two_zpow_lt`). -/
  large : 0 < a₀ ∧ 1 / (a₀ : ℝ) < (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ))
  /-- The velocity and the pressure vanish at every time `t < 1 - 1 / a₀`. -/
  rest : ∀ t : ℝ, t < 1 - 1 / (a₀ : ℝ) → ∀ x : ℝ^3, u (t, x) = 0 ∧ p (t, x) = 0
  /-- The force oscillates in the angle in every band `n` with `3 a₀ < 2^(n+1)`: at two points
  of the plane `z = 0` with the same time and radius, at the scale of band `n`, its radial
  components differ by at least `√ν exp (-C n²)` in the residual unit `Q_n^(-(3/2 + 2h))` of the
  band. These bands have `n > 5 × 10⁶⁹` (`QuantitativeProperties.lt_band`). (Arithmetic, not
  part of the field: on the plane `z = 0` the bands with `2^(n+1) ≤ a₀` lie in the region where
  the fields vanish, so at most two bands that meet later times are not covered.) -/
  oscillation : ∀ n : ℕ, 3 * a₀ < 2 ^ (n + 1) → Oscillates ν f C n
  /-- The Reynolds number at the axis is `j (1 - t)^(-h)` for `t < 1` close to `1`. -/
  reynolds : ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
    axisReynolds ν u t = SelectedPrimary.nominal.axis.j * (1 - t) ^ (-SelectedPrimary.h)
  /-- `10⁵⁵⁸ ≤ (1 - t)^(-h)` at every time `t < 1` at which the velocity is not zero somewhere. -/
  motion : ∀ t : ℝ, t < 1 → ∀ x : ℝ^3, u (t, x) ≠ 0 →
    (10 ^ 558 : ℝ) ≤ (1 - t) ^ (-SelectedPrimary.h)
  /-- For `t < 1` close to `1` the velocity has norm at least `c (1 - t)^(-(1/2 + h))` on a set
  of volume at least `V (1 - t)^(3/2 - h)`, for some `c > 0` and `V > 0`. -/
  concentrates : ∃ c V T : ℝ,
    Concentrates u volume (1 / 2 + SelectedPrimary.h) (3 / 2 - SelectedPrimary.h) c V T
  /-- There is `T < 1` such that for `T < t < 1` the velocity `u (t, ·)` is not analytic on any
  open ball around the origin of radius greater than `√(2 K) √(ν (1 - t))`. The constant `K`
  does not depend on `ν`, `a₀` or the flow. -/
  velocity_not_analytic : ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ R : ℝ,
    Real.sqrt (2 * AnalyticCore.swirlThreshold) * Real.sqrt (ν * (1 - t)) < R →
    ¬ AnalyticOnNhd ℝ (fun x : ℝ^3 ↦ u (t, x)) (Metric.ball (0 : ℝ^3) R)

namespace QuantitativeProperties

variable {ν C : ℝ} {a₀ : ℕ} {u f : VelocityField} {p : PressureField}

/-- The number `a₀` of `QuantitativeProperties` exceeds `2^(5 × 10⁶⁹)`. -/
theorem two_zpow_lt (q : QuantitativeProperties ν a₀ C u p f) :
    (2 : ℝ) ^ (5 * 10 ^ 69 : ℤ) < (a₀ : ℝ) :=
  GappedFlow.two_zpow_lt_of_one_div_lt q.large.1 q.large.2

/-- **A late start.** For every natural number `m` with `0 < m ≤ a₀`, the velocity and the
pressure of a flow with `QuantitativeProperties ν a₀ C` vanish at every time `t < 1 - 1 / m`.
This says more than `RefinedProperties` (which has it until `2^(-5 × 10⁶⁹)` before the singular
time) only when `m > 2^(5 × 10⁶⁹)`; the property `rest`, the case `m = a₀`, always does.

Why it matters: in `NavierStokesR3.breakdown_quantitative` the first scale `a₀` lies above
any prescribed lower bound, so the motion starts as late as one likes.
Proof idea: the property `rest`, with `1 / a₀ ≤ 1 / m`. -/
theorem late (q : QuantitativeProperties ν a₀ C u p f) {m : ℕ} (hm : 0 < m) (hle : m ≤ a₀)
    {t : ℝ} (ht : t < 1 - 1 / (m : ℝ)) (x : ℝ^3) : u (t, x) = 0 ∧ p (t, x) = 0 := by
  refine q.rest t ?_ x
  have h1 : (m : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hle
  have h2 : 1 / (a₀ : ℝ) ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hm) h1
  linarith

/-- **The force oscillates in the angle in every band from some band on**, with the constant
`C`.

Why it matters: "in every band from some band on" is the premise of the lower bound in every
large band (`force_norm_ge`) and of the growth of the derivatives (`force_derivative_ge`).
Proof idea: the property `oscillation`; every band `n ≥ 3 a₀` has `3 a₀ < 2^(n+1)`. -/
theorem force_oscillation (q : QuantitativeProperties ν a₀ C u p f) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → Oscillates ν f C n :=
  ⟨3 * a₀, fun n hn ↦ q.oscillation n (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right two_pos (hn.trans (Nat.le_succ n))))⟩

/-- **The bands of the oscillation are beyond `5 × 10⁶⁹`.** For fields with
`QuantitativeProperties ν a₀ C`, every band `n` with `3 a₀ < 2^(n+1)` has `n > 5 × 10⁶⁹`. These
are the bands of the property `oscillation`. So the lower bound `√ν exp (-C n²)` that is proved
for the difference, in the residual unit of the band, is at most `√ν exp (-(5 × 10⁶⁹)²)` when
`C ≥ 1`: the statement is about extremely small scales. This is no upper bound for the
difference itself.

Proof idea: `2^(5 × 10⁶⁹) < a₀` (`two_zpow_lt`) and `3 a₀ < 2^(n+1)`, by
`NavierStokes.GappedFlow.lt_band_of_zpow_lt`. -/
theorem lt_band (q : QuantitativeProperties ν a₀ C u p f) {n : ℕ}
    (hn : 3 * a₀ < 2 ^ (n + 1)) : 5 * 10 ^ 69 < n :=
  GappedFlow.lt_band_of_zpow_lt (by have h := q.two_zpow_lt; push_cast; exact h) hn

/-- The viscosity of fields with `QuantitativeProperties` is positive: the Reynolds number at
the axis is positive at some time `t < 1`, and at such a time it is zero for `ν ≤ 0`. -/
theorem viscosity_pos (q : QuantitativeProperties ν a₀ C u p f) : 0 < ν := by
  obtain ⟨T, hT, hre⟩ := q.reynolds
  by_contra hν
  have hTt : T < (T + 1) / 2 := by linarith
  have ht : (T + 1) / 2 < 1 := by linarith
  have hpos : 0 < SelectedPrimary.nominal.axis.j * (1 - (T + 1) / 2) ^ (-SelectedPrimary.h) :=
    mul_pos SelectedPrimary.nominal.axis.small.j_pos (Real.rpow_pos_of_pos (by linarith) _)
  have hle : ν * (1 - (T + 1) / 2) ≤ 0 := by nlinarith [not_lt.1 hν]
  have hzero : axisReynolds ν u ((T + 1) / 2) = 0 := by
    unfold axisReynolds
    rw [Real.sqrt_eq_zero_of_nonpos hle, mul_zero, zero_div]
  have h := hre _ hTt ht
  linarith

/-- **The force is bounded from below at a point of every band from some band on.** A force
with `QuantitativeProperties` has norm at least `√ν exp (-(C + 1) n²)` at a point of the plane
`z = 0` at the scale of band `n`, in the cone `r² / 2 ≤ ν X_b (1 - t)`, for every band `n` from
some band on (`GappedFlow.LowerAt`).

Why it matters: the force is not zero at a point of every large band, with an explicit rate in
the band; this is the premise of the growth of the derivatives.
Proof idea: `force_oscillation` and `NavierStokes.GappedFlow.Oscillates.exists_norm_ge` in
every band `n ≥ 1`; the viscosity is positive (`viscosity_pos`). -/
theorem force_norm_ge (q : QuantitativeProperties ν a₀ C u p f) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n →
      LowerAt (Real.sqrt ν) (ν * NominalConeAssembly.activeRight SelectedPrimary.nominal) (C + 1)
        f n := by
  obtain ⟨n₁, hosc⟩ := q.force_oscillation
  exact ⟨max n₁ 1, fun n hn ↦ (hosc n ((le_max_left _ _).trans hn)).exists_norm_ge
    q.viscosity_pos ((le_max_right _ _).trans hn)⟩

/-- A force with `QuantitativeProperties` has `LowerOnBands (√ν) (ν X_b) (C + 1)`: the lower
bound of `force_norm_ge` at a point of infinitely many bands, in the form that
`StageWindow.not_gevreyAt_of_point_lower` uses.

Proof idea: `force_oscillation` and `NavierStokes.GappedFlow.lowerOnBands_of_oscillates`. -/
theorem force_lowerOnBands (q : QuantitativeProperties ν a₀ C u p f) :
    LowerOnBands (Real.sqrt ν) (ν * NominalConeAssembly.activeRight SelectedPrimary.nominal)
      (C + 1) f := by
  obtain ⟨n₁, hosc⟩ := q.force_oscillation
  exact GappedFlow.lowerOnBands_of_oscillates q.viscosity_pos hosc

/-- **The force is in no Gevrey class and is not analytic.** A force with
`QuantitativeProperties` is of Gevrey class `s` near the singular point `(1, 0)` for no real
`s`, and it is not real-analytic at that point. Both are meant for the force as a function of
`(t, x)` together, on balls of space-time around `(1, 0)`; nothing is said about the force as a
function of `x` at a fixed time.

Why it matters: for the named fields of `NavierStokesR3.breakdown_quantitative` every
admissible force has these properties, so none is real-analytic, or of any Gevrey class, at the
singular point. This answers the question `analytic` for these flows, with the pressure of the
construction.
Proof idea: the force is flat at `(1, 0)` (`RefinedProperties`) and has `force_lowerOnBands`;
these are the hypotheses of `NavierStokes.StageWindow.not_gevreyAt_of_point_lower`. -/
theorem force_not_gevrey_and_not_analytic (q : QuantitativeProperties ν a₀ C u p f) :
    (∀ s : ℝ, ¬ GevreyAt s f ((1 : ℝ), (0 : ℝ^3))) ∧ ¬ AnalyticAt ℝ f ((1 : ℝ), (0 : ℝ^3)) :=
  StageWindow.not_gevreyAt_of_point_lower q.refined.force_flat (mul_nonneg q.viscosity_pos.le
    (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le)
    (Real.sqrt_pos.2 q.viscosity_pos) q.force_lowerOnBands

/-- **Growth of the derivatives of the force.** Let `f` be a force with `QuantitativeProperties`
that is smooth on the ball of radius `ρ > 0` around the singular point `(1, 0)`, in the norm of
`ℝ × ℝ³` (a force with the properties of Theorem 1.1 is smooth everywhere). For every `A > 0`
with `C + 1 < A` its derivatives grow on that ball as in
`GappedFlow.DerivativeGrowth f (ν X_b) A ρ`: there is `m₀` such that for every order `m ≥ m₀`,
every bound `B` for the derivative of order `m` of `f` in `(t, x)` on the ball satisfies
`m! C₀⁻ᵐ exp (κ m² - A / 4) ≤ B`, with `C₀ = √(2 ν X_b + 1) 2^(1/2 - h)` and
`κ = ((1/2 - h) log 2)² / (4 A)`; `X_b` is the right end of the active annulus and `h` the
exponent of the profile of the construction. This is the quantitative form of
`force_not_gevrey`: a bound `C Rᵐ (m!)ˢ` of a Gevrey class grows more slowly, for every `s`.
The order `m₀` depends on `ρ`, on `A` and on the flow, and is not evaluated; the lower bound
uses the oscillation in **every** large band.

Proof idea: `force_norm_ge` gives a point with a lower bound in every large band, and the force
is flat at the singular point; these are the hypotheses of
`NavierStokes.GappedFlow.exists_le_iteratedFDeriv_bound`. -/
theorem force_derivative_ge (q : QuantitativeProperties ν a₀ C u p f) {A : ℝ} (hA : 0 < A)
    (hCA : C + 1 < A) {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Metric.ball ((1 : ℝ), (0 : ℝ^3)) ρ)) :
    GappedFlow.DerivativeGrowth f
      (ν * NominalConeAssembly.activeRight SelectedPrimary.nominal) A ρ := by
  obtain ⟨n₁, hlow⟩ := q.force_norm_ge
  exact GappedFlow.exists_le_iteratedFDeriv_bound q.refined.force_flat
    (mul_nonneg q.viscosity_pos.le
      (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le)
    (Real.sqrt_pos.2 q.viscosity_pos) hA hCA hlow hρ hf

/-- **Growth of the derivatives, for a force with the properties of Theorem 1.1.** If the fields
have the properties of Theorem 1.1 with the force `f` and `QuantitativeProperties`, the
conclusion of `force_derivative_ge` holds on every ball around the singular point: such a force
is smooth. These are the forces of `NavierStokesR3.breakdown_quantitative`. -/
theorem force_derivative_ge_of_candidate (q : QuantitativeProperties ν a₀ C u p f)
    {K : Set ℝ^3} (hc : CandidateProperties ν u p f K) {A : ℝ} (hA : 0 < A) (hCA : C + 1 < A)
    {ρ : ℝ} (hρ : 0 < ρ) :
    GappedFlow.DerivativeGrowth f
      (ν * NominalConeAssembly.activeRight SelectedPrimary.nominal) A ρ :=
  q.force_derivative_ge hA hCA hρ hc.force_smooth.contDiffOn

/-- **The force is in no Gevrey class.** A force with `QuantitativeProperties` is of Gevrey class
`s` near the singular point `(1, 0)` for no real `s`.

Why it matters: the force is flat at the singular point, and still no bound `C Rᵐ (m!)ˢ` holds
for its derivatives on any ball around it.
Proof idea: the first half of `force_not_gevrey_and_not_analytic`. -/
theorem force_not_gevrey (q : QuantitativeProperties ν a₀ C u p f) (s : ℝ) :
    ¬ GevreyAt s f ((1 : ℝ), (0 : ℝ^3)) :=
  q.force_not_gevrey_and_not_analytic.1 s

/-- **The force is not analytic.** A force with `QuantitativeProperties` is not real-analytic at
the singular point `(1, 0)`.

Why it matters: this is the form in which the question `analytic` is asked: the force of these
flows is not real-analytic at the singular point, jointly in `(t, x)`.
Proof idea: the second half of `force_not_gevrey_and_not_analytic`. -/
theorem force_not_analytic (q : QuantitativeProperties ν a₀ C u p f) :
    ¬ AnalyticAt ℝ f ((1 : ℝ), (0 : ℝ^3)) :=
  q.force_not_gevrey_and_not_analytic.2

/-- **The Reynolds number at the axis: the law and a lower bound.** For a flow with
`QuantitativeProperties` there is `T < 1` such that for `T < t < 1` the Reynolds number at the
axis is `j (1 - t)^(-h)` and is at least `10⁵⁵⁸ j`. Here `j > 0` is the axis amplitude of the
profile of the construction; no explicit positive lower bound for `j` is known, so this gives
no number for the Reynolds number. The statement is for every flow with
`QuantitativeProperties`, a family that contains the flows of
`NavierStokesR3.breakdown_quantitative`.

Why it matters: a simulation that follows the blowup meets a Reynolds number at the axis that
grows like `(1 - t)^(-h)` and is at least `10⁵⁵⁸ j` at the late times of the statement.
Proof idea: the property `reynolds` gives the law. At such a time the velocity at the origin is
not zero, so the property `motion` gives `(1 - t)^(-h) ≥ 10⁵⁵⁸`. -/
@[answers zoom : family]
theorem axisReynolds_ge (q : QuantitativeProperties ν a₀ C u p f) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
      axisReynolds ν u t = SelectedPrimary.nominal.axis.j * (1 - t) ^ (-SelectedPrimary.h) ∧
      10 ^ 558 * SelectedPrimary.nominal.axis.j ≤ axisReynolds ν u t := by
  obtain ⟨T, hT, hre⟩ := q.reynolds
  have hj := SelectedPrimary.nominal.axis.small.j_pos
  refine ⟨T, hT, fun t hTt ht ↦ ⟨hre t hTt ht, ?_⟩⟩
  have hpos : 0 < axisReynolds ν u t := by
    rw [hre t hTt ht]
    exact mul_pos hj (Real.rpow_pos_of_pos (by linarith) _)
  have hu : u (t, 0) ≠ 0 := by
    intro h0
    rw [axisReynolds, h0, norm_zero, zero_mul, zero_div] at hpos
    exact lt_irrefl _ hpos
  rw [hre t hTt ht, mul_comm]
  exact mul_le_mul_of_nonneg_left (q.motion t ht 0 hu) hj.le

/-- **The `L³` norm blows up.** For a velocity with `QuantitativeProperties` the `L³(ℝ³)` norm of
`u (t, ·)` tends to infinity as `t ↑ 1`. The norm is `eLpNorm`, which is `∞` by convention for a
slice that is not almost everywhere strongly measurable; the slices of a velocity with the
properties of Theorem 1.1 are continuous for `0 ≤ t < 1`.

Why it matters: `L³` is the Lebesgue norm that the scaling of the equations leaves invariant,
so the blowup is seen in a critical norm.
Proof idea: the property `concentrates` and
`NavierStokes.CriticalNorms.Concentrates.tendsto_eLpNorm_three`. -/
theorem tendsto_eLpNorm_three (q : QuantitativeProperties ν a₀ C u p f) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x : ℝ^3 ↦ u (t, x)) 3 volume) (𝓝[<] 1) (𝓝 ∞) := by
  obtain ⟨c, V, T, hC⟩ := q.concentrates
  exact hC.tendsto_eLpNorm_three SelectedPrimary.outgoing.data.h_pos

/-- **The scale-invariant mixed norms are infinite.** For a velocity with
`QuantitativeProperties`, all `0 < a < ∞` and `0 < b ≤ ∞` with `2/a + 3/b ≤ 1` and every
`T₀ < 1`, the lower integral over `(T₀, 1)` of the `a`-th power of the `L^b(ℝ³)` norm of
`u (t, ·)` is infinite. The norm is `eLpNorm` (a quasinorm for `b < 1`), with the convention of
`tendsto_eLpNorm_three`.

Why it matters: the pairs with `2/a + 3/b = 1` are the mixed norms of the velocity that the
scaling of the equations leaves invariant; these norms and the stronger ones are infinite on
every interval that ends at the singular time.
Proof idea: the property `concentrates` and
`NavierStokes.CriticalNorms.Concentrates.lintegral_time_eq_top_of_critical`. -/
theorem lintegral_eq_top (q : QuantitativeProperties ν a₀ C u p f) {a b : ℝ≥0∞} (ha0 : a ≠ 0)
    (ha : a ≠ ∞) (hb0 : b ≠ 0) (hle : 2 / a.toReal + 3 / b.toReal ≤ 1) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, eLpNorm (fun x : ℝ^3 ↦ u (t, x)) b volume ^ a.toReal = ∞ := by
  obtain ⟨c, V, T, hC⟩ := q.concentrates
  exact hC.lintegral_time_eq_top_of_critical SelectedPrimary.outgoing.data.h_pos.le ha0 ha hb0
    hle hT₀

/-- **Late, the velocity is not analytic on a ball of fixed radius.** For a velocity with
`QuantitativeProperties` and every `R > 0` there is `T < 1`, depending on `R`, such that for
`T < t < 1` the velocity `u (t, ·)` is not analytic on the open ball of radius `R` around the
origin: the parabolic scale of the field `velocity_not_analytic` falls below `R` as `t ↑ 1`.

Why it matters: no ball of fixed radius around the origin is a domain of analyticity of the
velocity up to the singular time. -/
theorem velocity_not_analytic_ball (q : QuantitativeProperties ν a₀ C u p f) {R : ℝ}
    (hR : 0 < R) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
      ¬ AnalyticOnNhd ℝ (fun x : ℝ^3 ↦ u (t, x)) (Metric.ball (0 : ℝ^3) R) := by
  obtain ⟨T, hT, h⟩ := q.velocity_not_analytic
  refine AnalyticCore.exists_time_of_sqrt_lt
    (c := Real.sqrt (2 * AnalyticCore.swirlThreshold) * Real.sqrt ν) hT
    (fun t hTt ht r hr ↦ h t hTt ht r ?_) hR
  rw [Real.sqrt_mul q.viscosity_pos.le, ← mul_assoc]
  exact hr

/-- The spatial rescaling (10.22) carries `QuantitativeProperties` from viscosity one to every
viscosity `ν > 0`, for a smooth force, with the same `a₀` and `C`.

Why it matters: the properties are proved once, at viscosity one, and one schedule serves every
viscosity.
Proof idea: each field of the structure is carried by its own rescaling lemma:
`NavierStokesR3.RefinedProperties.at_viscosity`,
`NavierStokes.GappedFlow.Oscillates.at_viscosity`, `axisReynolds_scaled`,
`NavierStokes.CriticalNorms.Concentrates.rescale` and
`NavierStokesR3.not_analyticOnNhd_ball_scaled`. Rest and the scale of motion are statements
about times, which the rescaling of space does not change. -/
theorem at_viscosity (q : QuantitativeProperties 1 a₀ C u p f)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) {ν : ℝ} (hν : 0 < ν) :
    QuantitativeProperties ν a₀ C (scaledVelocity ν u) (scaledPressure ν p)
      (scaledVelocity ν f) := by
  have hrest := q.rest
  obtain ⟨T, hT, hre⟩ := q.reynolds
  obtain ⟨c, V, T', hC⟩ := q.concentrates
  obtain ⟨Tₐ, hTₐ, hna⟩ := q.velocity_not_analytic
  refine ⟨q.refined.at_viscosity hf hν, q.large, fun t ht x ↦ ?_,
    fun n hn ↦ (q.oscillation n hn).at_viscosity hν,
    ⟨T, hT, fun t hTt ht ↦ ?_⟩, fun t ht x hx ↦ ?_,
    ⟨_, _, T', hC.rescale (Real.sqrt_pos.2 hν).ne' (inv_ne_zero (Real.sqrt_pos.2 hν).ne')⟩,
    ⟨Tₐ, hTₐ, fun t hTt ht R hR ↦ not_analyticOnNhd_ball_scaled hν
      (fun s hs hs1 r hr ↦ hna s hs hs1 r (by rwa [one_mul])) hTt ht hR⟩⟩
  · simp only [scaledVelocity, scaledPressure, ViscosityScaling.rescale, (hrest t ht _).1,
      (hrest t ht _).2, smul_zero, and_self]
  · rw [axisReynolds_scaled hν]
    exact hre t hTt ht
  · refine q.motion t ht ((Real.sqrt ν)⁻¹ • x) fun h0 ↦ hx ?_
    simp only [scaledVelocity, ViscosityScaling.rescale, h0, smul_zero]

/-- **The quantitative properties do not depend on the choice of the force.** If a velocity and
a pressure have the properties of Theorem 1.1 at viscosity `ν` with a force `f₀` and
`QuantitativeProperties ν a₀ C u p f₀`, then `QuantitativeProperties ν a₀ C u p f` holds for every
force `f` that gives `(u, p)` the properties of Theorem 1.1, with any compact set: `f` is the
residual of `(u, p)` at the times `0 < t < 1`, where the lower bounds are; it is flat at the
singular point because `f` and `f₀` are smooth and agree at the points before time one, so
their derivatives of every order agree at the singular point by continuity; and no values of
the force at times `t > 1` are used.

Why it matters: with the velocity and the pressure fixed, the list does not depend on the
force. So `NavierStokesR3.breakdown_quantitative` can state it for every admissible force,
and its clauses on the force say something about the construction. -/
theorem of_candidate {f₀ : VelocityField} {K₀ K : Set ℝ^3}
    (q : QuantitativeProperties ν a₀ C u p f₀) (hc₀ : CandidateProperties ν u p f₀ K₀)
    (hc : CandidateProperties ν u p f K) : QuantitativeProperties ν a₀ C u p f := by
  have ha₀ := q.large.1
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) := zpow_pos (by norm_num) _
  refine ⟨⟨q.refined.rest,
      hc.force_eq_zero_of_rest (by linarith) fun t ht x ↦ q.refined.rest t ht.le x,
      StageWindow.flatAt_of_candidate hc hc₀ q.refined.force_flat, q.refined.core,
      q.refined.origin⟩,
    q.large, q.rest, fun n hn ↦ (q.oscillation n hn).congr ?_
      fun t ht x ↦ StageWindow.force_eq_of_candidate hc₀ hc ht x,
    q.reynolds, q.motion, q.concentrates, q.velocity_not_analytic⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    norm_num at hn
    omega
  · exact h0

end QuantitativeProperties

open SelectedCandidateConstruction in
/-- The velocity of the stages of the proof of Theorem 1.1, summed with the schedule `a` of
cutoff scales (`NavierStokes.StageWindow.velocity` at the budget and the threshold of the
construction) and rescaled to the viscosity `ν` by (10.22). -/
abbrev scheduleVelocity (ν : ℝ) (a : ℕ → ℕ) : VelocityField :=
  scaledVelocity ν (StageWindow.velocity selectedBudget selectedThreshold
    selectedThreshold_geometry a)

open SelectedCandidateConstruction in
/-- The pressure of the stages of the proof of Theorem 1.1, summed with the schedule `a` of
cutoff scales (`NavierStokes.StageWindow.pressure`) and rescaled to the viscosity `ν` by
(10.22). -/
abbrev schedulePressure (ν : ℝ) (a : ℕ → ℕ) : PressureField :=
  scaledPressure ν (StageWindow.pressure selectedBudget selectedThreshold
    selectedThreshold_geometry a)

open SelectedCandidateConstruction in
/-- **For an admitted schedule the oscillation is the only premise.** Let the fields of a
schedule `a`, at the budget and the threshold of the construction and at viscosity one, have
`GappedFlow.Flow` with the force `f`; every schedule that the summation admits has such a force
(`GappedFlow.exists_flow_of_witnessAt`). If `f` oscillates in the angle in every band `n` with
`3 a₀ < 2^(n+1)`, with the constant `C`, then `QuantitativeProperties 1 a₀ C` holds, with `a₀`
the first scale of the schedule. No gap of the schedule is assumed: the other fields come from
`Flow.refined`, `Flow.rest`, `Schedule.one_div_lt`, `Flow.speed_mul_sqrt`, `Flow.motion_scale`,
`CriticalNorms.exists_concentrates` and `AnalyticCore.not_analyticOnNhd_ball_of_scale`. The
statement says nothing about a force that does not oscillate.

Why it matters: it separates what needs gaps in the schedule from what does not. The other
properties hold for every admitted schedule; only the oscillation of the force, and what
follows from it, needs the gaps. -/
theorem QuantitativeProperties.of_flow {a : ℕ → ℕ} {f : VelocityField} {C : ℝ}
    (F : GappedFlow.Flow selectedBudget selectedThreshold selectedThreshold_geometry a f)
    (hosc : ∀ n : ℕ, 3 * a 0 < 2 ^ (n + 1) → Oscillates 1 f C n) :
    QuantitativeProperties 1 (a 0) C
      (StageWindow.velocity selectedBudget selectedThreshold selectedThreshold_geometry a)
      (StageWindow.pressure selectedBudget selectedThreshold selectedThreshold_geometry a)
      f := by
  obtain ⟨T, hT, hspeed⟩ := F.speed_mul_sqrt
  obtain ⟨V, T', hconc⟩ := CriticalNorms.exists_concentrates
    (SelectedCandidateAssembly.exteriorStages selectedBudget selectedThreshold
      selectedThreshold_geometry) F.mono (F.pos 0)
  obtain ⟨Tₐ, hTₐ, hna⟩ := AnalyticCore.not_analyticOnNhd_ball_of_scale
    (SelectedCandidateAssembly.exteriorStages selectedBudget selectedThreshold
      selectedThreshold_geometry) F.mono (F.pos 0)
  refine ⟨F.refined, ⟨F.pos 0, F.one_div_lt 0⟩, fun t ht x ↦ F.rest ht x, hosc,
    ⟨T, hT, fun t hTt ht ↦ ?_⟩, fun t ht x hx ↦ F.motion_scale ht (Or.inl hx),
    ⟨_, V, T', hconc⟩,
    ⟨Tₐ, hTₐ, fun t hTt ht R hR ↦ hna t hTt ht R (by rwa [one_mul] at hR)⟩⟩
  unfold axisReynolds
  rw [one_mul, div_one]
  exact hspeed t hTt ht

open SelectedCandidateConstruction in
/-- **Viscosity one.** There is `C ≥ 1` such that for every `lower` and every gap function `G`
there is a schedule `a` of cutoff scales with `lower ≤ a₀`, `G j (a_j) ≤ a_(j+1)` and
`3 a_j ≤ a_(j+1)` such that the fields of the selected stages summed with `a` have the
properties of Theorem 1.1 at viscosity one with some force, and every force that gives them
these properties has `QuantitativeProperties 1 a₀ C`, with `a₀` the first scale of the schedule.
The schedule is one of `NavierStokes.GappedFlow.exists_flow`. Only the oscillation of the force
uses the gaps (`QuantitativeProperties.of_flow`).

Why it matters: this is `NavierStokesR3.breakdown_quantitative` before the rescaling to a
viscosity, where the fields are the fields of the construction themselves.
Proof idea: `NavierStokes.GappedFlow.exists_flow` gives the schedule and the oscillation for
every force with `Flow`; by `NavierStokes.GappedFlow.Flow.of_candidate` these are all forces
with the properties of Theorem 1.1, and `QuantitativeProperties.of_flow` gives the list. -/
theorem exists_quantitative_one :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (lower : ℕ) (G : ℕ → ℕ → ℕ), ∃ a : ℕ → ℕ,
      lower ≤ a 0 ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧ (∀ j, 3 * a j ≤ a (j + 1)) ∧
      (∃ (f : VelocityField) (K : Set ℝ^3),
        CandidateProperties 1 (StageWindow.velocity selectedBudget selectedThreshold
            selectedThreshold_geometry a)
          (StageWindow.pressure selectedBudget selectedThreshold selectedThreshold_geometry a)
          f K) ∧
      ∀ (f : VelocityField) (K : Set ℝ^3),
        CandidateProperties 1 (StageWindow.velocity selectedBudget selectedThreshold
            selectedThreshold_geometry a)
          (StageWindow.pressure selectedBudget selectedThreshold selectedThreshold_geometry a)
          f K →
        QuantitativeProperties 1 (a 0) C
          (StageWindow.velocity selectedBudget selectedThreshold selectedThreshold_geometry a)
          (StageWindow.pressure selectedBudget selectedThreshold selectedThreshold_geometry a)
          f := by
  obtain ⟨C, hC, hflow⟩ :=
    GappedFlow.exists_flow selectedBudget selectedThreshold selectedThreshold_geometry
  refine ⟨C, hC, fun lower G ↦ ?_⟩
  obtain ⟨a, hlower, hG, hgap, ⟨f₀, F₀⟩, hosc⟩ := hflow lower G
  obtain ⟨K₀, hc₀⟩ := F₀.candidate
  exact ⟨a, hlower, hG, hgap, ⟨f₀, K₀, hc₀⟩, fun f K hc ↦
    QuantitativeProperties.of_flow (F₀.of_candidate hc) (hosc f (F₀.of_candidate hc))⟩

/-- **Theorem 1.1 with quantitative properties, with the fields named.** There is a constant
`C ≥ 1` such that for every natural number `lower` and every gap function `G` there is a
schedule `a` of cutoff scales with `lower ≤ a₀`, `G j (a_j) ≤ a_(j+1)` and `3 a_j ≤ a_(j+1)` for
every `j`, such that the following holds for every viscosity `ν > 0`. Let
`u = scheduleVelocity ν a` and `p = schedulePressure ν a` be the compact fields of the stages of
the proof of Theorem 1.1, summed with `a` and rescaled to the viscosity `ν`.

* Some force gives `(u, p)` the properties of Theorem 1.1 at viscosity `ν`.
* EVERY force `f` that gives `(u, p)` the properties of Theorem 1.1 at viscosity `ν`, with any
  compact set, has no global smooth solution of bounded energy from rest, and
  `QuantitativeProperties ν a₀ C u p f` holds, with `a₀` the first scale of the schedule:

  * the properties of `RefinedProperties` (the fields vanish until `2^(-5 × 10⁶⁹)` before the
    singular time, the force is flat at the singular point, the exactly axisymmetric core, the
    exact velocity at the origin);
  * `1 / a₀ < 2^(-5 × 10⁶⁹)`, and `u` and `p` vanish for `t < 1 - 1 / a₀`, hence for
    `t < 1 - 1 / lower` when `lower > 0`;
  * in **every** band `n` with `3 a₀ < 2^(n+1)` the force oscillates in the angle: at two
    points of the plane `z = 0` with the same time and radius, at the scale of band `n`, its
    radial components differ by at least `√ν exp (-C n²)` in the residual unit
    `Q_n^(-(3/2 + 2h))` of the band; these bands have `n > 5 × 10⁶⁹`;
  * hence the force is in no Gevrey class at the singular point and is not analytic there
    (`QuantitativeProperties.force_not_gevrey`, `QuantitativeProperties.force_not_analytic`),
    and on every ball around the singular point, for every `A > C + 1` and every order `m` from
    some order on, every bound for its derivatives of order `m` is at least
    `m! C₀⁻ᵐ exp (κ m² - A / 4)`, with `C₀ = √(2 ν X_b + 1) 2^(1/2 - h)` and
    `κ = ((1/2 - h) log 2)² / (4 A)`
    (`QuantitativeProperties.force_derivative_ge_of_candidate`);
  * with the exponent `h` and the axis amplitude `j` of the profile of the construction
    (`0 < h ≤ 1/1000`, `j > 0`): the Reynolds number at the axis is `j (1 - t)^(-h)` for `t < 1`
    close to `1`, and `(1 - t)^(-h) ≥ 10⁵⁵⁸` at every time `t < 1` at which the velocity is not
    zero somewhere;
  * for `t < 1` close to `1`, `‖u (t, ·)‖ ≥ c (1 - t)^(-(1/2 + h))` on a set of volume at least
    `V (1 - t)^(3/2 - h)`, for some `c, V > 0`, so for `0 < r ≤ ∞` the `L^r` norm of the
    velocity (a quasinorm for `r < 1`) is at least
    `c V^(1/r) (1 - t)^((3/2 - h)/r - (1/2 + h))`;
  * there is `T < 1` such that for `T < t < 1` the velocity `u (t, ·)` is not analytic on any
    ball around the origin of radius greater than `√(2 K) √(ν (1 - t))`, with a constant
    `K > 0` of the profile of the construction (`AnalyticCore.swirlThreshold`); in particular,
    for every `R > 0`, it is not analytic on the ball of radius `R` for `t < 1` close to `1`,
    how close depending on `R` (`QuantitativeProperties.velocity_not_analytic_ball`).

Why every force: with the fields fixed, a force with the properties of Theorem 1.1 is their
residual at the times `0 < t < 1`, where the lower bounds are; its later values are not used.

What it does not say. The pressure is that of the construction: nothing is said here for the same
velocity with another pressure (the force then changes by a gradient), or about the curl of the
force. Gevrey class, analyticity and the derivatives of the force are meant for `f` as a
function of `(t, x)` together, on balls around `(1, 0)`. The statement records the lower bound,
the gaps and the ratio `3` of the schedule; a larger ratio is a choice of `G`. The schedule that
this proof takes also lies above thresholds of its stages
(`NavierStokes.GappedFlow.exists_oscillation_of_gaps`), which are not recorded. Only the
oscillation of the force, and what follows from it, uses the gaps: at viscosity one, for the
fields of every admitted schedule, the oscillation is the only premise of
`QuantitativeProperties` (`QuantitativeProperties.of_flow`). For the schedule of the library's
proof of `NavierStokesR3.breakdown`, for which only the ratio `2` is known, no oscillation
of the force and so no exclusion of a Gevrey class is proved. One schedule serves
every viscosity; the constants `C` and `K` do not depend on `ν`, `lower` or `G`. No upper bound
for a norm of the velocity is proved beyond the energy bound of Theorem 1.1, and nothing about
nearby forces.

Why it matters: the answers to the questions `force`, `analytic` and `zoom` that this folder
has for the pressure of the construction hold together, for one named flow at every viscosity,
and for every admissible force. The scope is the construction: the schedule is an existential
witness, and nothing is claimed for every flow of Theorem 1.1.
Proof idea: `exists_quantitative_one` gives the schedule and the properties at viscosity one.
The rescaling (10.22) carries the properties of Theorem 1.1
(`NavierStokesR3.ViscosityScaling.candidate_at_viscosity`) and the list
(`QuantitativeProperties.at_viscosity`) to the viscosity `ν`,
`QuantitativeProperties.of_candidate` passes the list to every admissible force, and
`NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution` excludes a global
solution. -/
@[answers force analytic zoom : construction]
theorem breakdown_quantitative :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (lower : ℕ) (G : ℕ → ℕ → ℕ), ∃ a : ℕ → ℕ,
      lower ≤ a 0 ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧ (∀ j, 3 * a j ≤ a (j + 1)) ∧
      ∀ ν : ℝ, 0 < ν →
        (∃ (f : VelocityField) (K : Set ℝ^3),
          CandidateProperties ν (scheduleVelocity ν a) (schedulePressure ν a) f K) ∧
        ∀ (f : VelocityField) (K : Set ℝ^3),
          CandidateProperties ν (scheduleVelocity ν a) (schedulePressure ν a) f K →
          ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
          QuantitativeProperties ν (a 0) C (scheduleVelocity ν a) (schedulePressure ν a) f := by
  obtain ⟨C, hC, hone⟩ := exists_quantitative_one
  refine ⟨C, hC, fun lower G ↦ ?_⟩
  obtain ⟨a, hlower, hG, hgap, ⟨f₀, K₀, hc₀⟩, hall⟩ := hone lower G
  refine ⟨a, hlower, hG, hgap, fun ν hν ↦ ?_⟩
  have hc₀ν := candidate_at_viscosity hc₀ hν
  have hq₀ν := (hall f₀ K₀ hc₀).at_viscosity hc₀.force_smooth hν
  exact ⟨⟨_, _, hc₀ν⟩,
    fun f K hc ↦ ⟨hc.no_global_solution hν, hq₀ν.of_candidate hc₀ν hc⟩⟩

/-- **The existential form.** There is a constant `C ≥ 1` such that for every viscosity `ν > 0`
and every natural number `lower` there are a velocity, a pressure, a force, a compact set and a
natural number `a₀ ≥ lower` with the properties of Theorem 1.1, without a global smooth solution
of bounded energy for the force from rest, and with `QuantitativeProperties ν a₀ C`. This is
`breakdown_quantitative` without the names of the fields; it also forgets that one schedule
serves every viscosity, the gaps of the schedule, and the clause for every force. In this form
the clause on the oscillation of the force, and what follows from it (the lower bound in the
bands, no Gevrey class, the growth of the derivatives), carries no information on the
construction: for a flow that has the other properties it can be met by a change of the
pressure, and the statements on balls around the singular point also by a change of the force
after time one, which the equations do not prescribe. The clauses about the velocity do not
have this defect. Use `breakdown_quantitative` for statements about the force.

Why it matters: it has the shape of Theorem 1.1, an existence statement at every viscosity, and
shows by contrast what the names of the fields add.
Proof idea: `breakdown_quantitative` with the gap function zero, for the force that it
provides. -/
theorem breakdown_quantitative_exists :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ν : ℝ, 0 < ν → ∀ lower : ℕ, ∃ u : VelocityField, ∃ p : PressureField,
      ∃ f : VelocityField, ∃ K : Set ℝ^3, ∃ a₀ : ℕ, lower ≤ a₀ ∧
        CandidateProperties ν u p f K ∧
        ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
        QuantitativeProperties ν a₀ C u p f := by
  obtain ⟨C, hC, h⟩ := breakdown_quantitative
  refine ⟨C, hC, fun ν hν lower ↦ ?_⟩
  obtain ⟨a, hlower, -, -, hall⟩ := h lower fun _ _ ↦ 0
  obtain ⟨⟨f, K, hc⟩, hforce⟩ := hall ν hν
  exact ⟨_, _, f, K, a 0, hlower, hc, (hforce f K hc).1, (hforce f K hc).2⟩

end NavierStokesR3
