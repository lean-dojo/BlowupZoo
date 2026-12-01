/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveStageConstruction.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.LaterPhysicalAmplification
public import Euler.Torus.Amplification.LocalizedAmplitudeComparison
public import Euler.Torus.Amplification.LocalizedSeed
public import Euler.Torus.Hierarchy.ChildFlow
public import Euler.Torus.Hierarchy.ChildFlowDeformation
public import Euler.Torus.Induction.CumulativeCouplings
public import Euler.Torus.Launch.BaseParentData
public import Euler.Torus.Limit.InductiveStages

/-!
# Stages, waves and the induction over finite sequences of steps (Theorem 7.1)

We define the objects of the induction: a stage (velocity, pressure and flow on a time slab, with
its bounds), a wave between two stages, and a prefix, a finite sequence of steps.
`TorusEuler.InductiveEulerPrefix.next_coupling_bounds`: if `λ_0 ≥ e⁴`, a growing wave that starts
from the couplings at the tip of a prefix has its first coupling between `π` and `4π` at its
scheduled crossing. `Euler.Torus.Induction.LaterWaveSelection` uses
`TorusEuler.exists_inductiveEulerTip_laterWave_threshold`, which gives a later wave over every tip
when `λ_0` is large, and `Euler.Torus.Induction.ScheduledConstruction` builds a
`TorusEuler.InductiveEulerConstruction` from the estimates of one step.

## Motivation

Theorem 7.1 of the paper (Section 7) constructs one sequence of approximate solutions
`U₀, U₁, U₂, …` of the Euler equations on the torus with the properties (T1) to (T4), the values
(7.3) at the crossings and the increments (7.4). The solution of Theorem 1.1 is the limit of this
sequence. The proof of Theorem 7.1 is an induction in which the step `j` uses the two stages
before it and, for one bound, all earlier crossings. How can this induction be stated so that a
step may use everything that was constructed before it, and so that nothing constructed earlier
can change? This module defines the objects of the induction and proves the parts of the step
that do not need the expansion of Section 5: the stage `U₀`, the bound for the first coupling at
a new crossing, and the choice of the next wave over the last two stages.

## The idea

A stage is a velocity on the torus, a pressure and a flow on a closed time slab `[0, S_n]`, with
the regularity (T1), the sizes (T2) and the upper bound (T3) for the Hessian of the pressure. A
wave joins a stage to the next one. It holds the oscillation that the step adds, the wave vector
and the amplitude at the origin, the switch and the error at the origin, with the splitting (T4)
of the gradient, the values (7.3) at the crossing and the bounds (7.4), and with the two
conditions (5.5) on the seed at the origin. A tip is two consecutive stages with the wave between
them and the next activation time. A step over a tip is the amplification data of Section 2 on
the new interval, a growing wave with its first crossing, the new stage and the new wave, with
equations which say that these are about the fields of the tip. A prefix is a finite sequence of
steps from a base. Its type is indexed by its tip, so appending a step cannot replace an earlier
stage or wave. A construction is a base and a rule that gives a step over the tip of every prefix.
The stages, the activation times and the waves are then defined by recursion.

The rule may depend on the whole prefix, and it must. At a new crossing the first coupling `ν`
changes by `|log (ν_new / ν_old)| ≤ 2 ε_old`. The bound `π ≤ ν ≤ 4π` of (7.3) follows by summing
these changes over all crossings of the prefix, from the value `2π` of the shear, because the
ratios `ε` decrease by at least the factor `32` at each step. This is proved for the crossing of
a wave that is not yet in the prefix, so it can be used while the new stage is built.

The next wave is chosen from a tip alone. After the next activation time the switch of the last
wave equals one, so the gradient of the last stage at the origin has the form (6.5): the older
gradient, plus the rank-one gradient of the last wave, plus a small error. The older stage has
frequencies at most `2 λ⁵`, which bounds its gradient at the origin and the time derivative of
that gradient as in (7.6). These are the hypotheses of the comparison of Section 6.2, on the
schedule of (1.14), for a large first frequency.

An index `n` is the index of the field `U_n`. The wave from `U_n` to `U_{n+1}` is the wave
`n + 1` of the paper, `P.frequency n` is `λ_n`, `P.order n` is `q_n`, and the half length
`TorusEuler.inductionHalfLength` at the index `n` is `τ_{n+1}`.

## Main results

* **definition** `TorusEuler.InductiveEulerParameters`: a schedule in the sense of (1.14), that
  is, an exponent parameter `b ≥ 1`, a threshold function with the lower bound (1.13), orders and
  frequencies with `q₁ = 1`, `λ_{i+1} = λ_i^(K(q_{i+1}))` and the maximum that defines `q_{i+2}`,
  together with the strength constant `C ≥ 2` of (7.3) and the comparison constant `C₀ ≥ 240` of
  the smallness condition (2.5).
* **definition** `TorusEuler.InductiveEulerStage`: a field `U_n` on `[0, S_n]` with (T1), (T2) and
  (T3): smooth, odd, divergence free, frequencies at most `2 λ_n⁵`; `|U_n| ≤ λ_n`, both Jacobians
  of the flow at most `λ_n`, residual at most `λ_{n+1}⁻³`; `D²π_n ≤ (∑_{i<n} λ_i⁻¹) Id`. The
  pressure is smooth, periodic, of mean zero, and solves `Δπ_n = -tr((∇U_n)²)`, and the residual
  is the Leray projection of `∂ₜU_n + (U_n·∇)U_n`.
* **definition** `TorusEuler.InductiveEulerWave`: the wave from `U_n` to `U_{n+1}` with the next
  activation time: the splitting (T4) with `|E_c| ≤ λ_{n+1}^(-1/4)`, a delay between `0` and
  `τ_{n+1}` to the next activation, the switch equal to one after it, the values (7.3) there, and
  the bounds (7.4) with the support of the oscillation within `λ_n⁻¹` of the lattice.
* **definition** `TorusEuler.InductiveEulerStep` and `TorusEuler.InductiveEulerPrefix`: a step
  over a tip, and the finite sequences of steps from a base, indexed by their tip.
* **family** `TorusEuler.InductiveEulerPrefix.next_coupling_bounds`: let `λ₀ ≥ e⁴`. For every
  prefix and every growing wave with a crossing at the scheduled ratio, over amplification data
  whose first coupling and ratio are those of the tip, the first coupling at the crossing lies
  between `π` and `4π`.
* **definition** `TorusEuler.InductiveEulerConstruction`, with
  `TorusEuler.InductiveEulerConstruction.stages` and
  `TorusEuler.InductiveEulerConstruction.centralWaves`: a base and a step over every prefix, and
  the family of stages and of waves at the origin that it defines, in the form that the limit
  theorem takes.
* **one example** `TorusEuler.stationaryInductiveEulerStage`: the stationary shear with the tilt
  `ε₁ = (4 log λ₃)⁻²` is a stage of index `0` on `[0, 1]`, with pressure zero and residual zero,
  when `|ε₁| ≤ 1` and `1 + 4π ≤ λ₀`.
* **family** `TorusEuler.exists_inductiveEulerTip_laterWave_threshold`: for every `C ≥ 2` there
  are `C₀ ≥ 240` and `N > 1` such that on every schedule with `λ₀ ≥ N`, with the lifetime bounds
  and with the constants `C` and `C₀`, every tip has the amplification data of its next interval
  and a later wave over them: the growing wave with its first crossing in the first half of the
  interval, the two smallness conditions, and the two conditions (5.5) with `D = λ_{n+1}⁹`.
* **family** `TorusEuler.InductiveEulerParameters.exists_lifetime_threshold`: there is `N` such
  that every schedule with `λ₀ ≥ N` has `τ₁ ≤ 1/4` and the two inequalities (7.7).

## Relations

The schedule is that of the folder `Schedule/`: `TorusEuler.frequencyExponent`
(`Euler.Torus.Schedule.FrequencySchedule`), `TorusEuler.couplingRatioOfGain`
(`Euler.Torus.Schedule.InductionScales`), and `TorusEuler.inductionHalfLength` and
`TorusEuler.frequencySchedule_halfLength_bounds` (`Euler.Torus.Schedule.InductionBudget`). The
amplification data and the growing wave are `TorusEuler.MovingWaveVector.PhysicalAmplification`
(`Euler.Torus.Amplification.PhysicalAmplification`) and
`TorusEuler.MovingWaveVector.PhysicalAmplification.GrowingCrossing`
(`Euler.Torus.Amplification.PhysicalAmplificationCrossing`). The later wave is given by
`TorusEuler.MovingWaveVector.LaterPhysicalWindow` and
`TorusEuler.MovingWaveVector.LaterWaveSelection`
(`Euler.Torus.Amplification.LaterPhysicalAmplification`), with the existence theorems
`TorusEuler.MovingWaveVector.exists_laterPhysicalWindow_of_stage` and
`TorusEuler.MovingWaveVector.exists_frequencySchedule_selectLaterWave` of the same module. The
two conditions at the origin are `TorusEuler.LocalizedAmplitude.CenterWaveOn`
(`Euler.Torus.Amplification.LocalizedSeed`), and the bound for the flow is
`TorusEuler.ChildFlow.DeformationOn` (`Euler.Torus.Hierarchy.ChildFlow`). The coupling bound is
`TorusEuler.frequencySchedule_physical_coupling_prefix_bounds`
(`Euler.Torus.Induction.CumulativeCouplings`), and the properties of the shear come from
`Euler.Torus.Launch.BaseParentData`.

The records `TorusEuler.InductiveEulerStages` and `TorusEuler.InductiveEulerCentralWaves` of
`Euler.Torus.Limit.InductiveStages` are the hypotheses of the limit theorem; `stages`
and `centralWaves` produce them. `Euler.Torus.Induction.PhysicalWaveStageClosure` constructs
stages, waves, the base and steps from a truncated expansion.
`Euler.Torus.Induction.FirstWaveSelection` uses the stage of the shear, and
`Euler.Torus.Induction.LaterWaveSelection` uses `exists_inductiveEulerTip_laterWave_threshold`.
`Euler.Torus.Induction.ScheduledConstruction` builds a construction for every large first
frequency, and `TorusEuler.paperTheorem71` (`Euler.Torus.Paper.SequenceStatements`) states
Theorem 7.1 for it.

## What stays open

This module does not construct a step. The new stage and the new wave of a step, with (T1) to
(T4) and (7.4), come from the expansion of Section 5 and its frequency cutoff; they are built in
`Euler.Torus.Induction.PhysicalWaveStageClosure` and assembled in
`Euler.Torus.Induction.ScheduledConstruction`. The thresholds for the first frequency are not
computed. The convergence of the activation times and the limit of the stages are in
`Euler.Torus.Limit.InductiveStages`.
-/

@[expose] public section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)

open MovingWaveVector (PhysicalAmplification LaterPhysicalWindow LaterWaveSelection frame entry)
open ChildFlow (DeformationOn)
open LocalizedAmplitude (CenterWaveOn)

/-- The prescribed spatial schedule and constants stay fixed along every prefix.

The record holds the schedule (1.14) of the paper and two constants. The schedule is an exponent
parameter `b ≥ 1` (`exponentParameter`), a threshold function, the orders and the frequencies,
with `order 1 = 1`, `threshold 1 ≤ frequency 0`, the recurrence
`frequency (i + 1) = frequency i ^ K`, where `K = 320 b (order (i + 1) + 1)` is
`TorusEuler.frequencyExponent`, and the rule that `order (i + 2)` is the greatest `s` with
`1 ≤ s ≤ order (i + 1) + 1` and `threshold s ≤ frequency i`. The threshold function is positive
and has the lower bound (1.13). The constants are `strengthConstant ≥ 2`, the constant `C` of
(7.3), and `comparisonConstant ≥ 240`, the constant `C₀` of the smallness condition (2.5).

All stages, waves and steps of this folder are indexed by such a record. It does not say that the
first frequency is large: the theorems that need this ask for it as a hypothesis on
`frequency 0`. -/
structure InductiveEulerParameters where
  exponentParameter : ℕ
  threshold : ℕ → ℝ
  order : ℕ → ℕ
  frequency : ℕ → ℝ
  exponentParameter_ge : 1 ≤ exponentParameter
  initial_order : order 1 = 1
  initial_threshold : threshold 1 ≤ frequency 0
  frequency_step : ∀ i, frequency (i + 1) = frequency i ^ frequencyExponent exponentParameter (order (i + 1))
  order_maximum : ∀ i, IsGreatest {s | 1 ≤ s ∧ s ≤ order (i + 1) + 1 ∧ threshold s ≤ frequency i}
    (order (i + 2))
  threshold_pos : ∀ s, 1 ≤ s → 0 < threshold s
  threshold_floor : ∀ s, 1 ≤ s →
    4 * (frequencyExponent exponentParameter (s + 1) : ℝ) ^ 3 ≤ Real.log (threshold s)
  strengthConstant : ℝ
  strengthConstant_ge : 2 ≤ strengthConstant
  comparisonConstant : ℕ
  comparisonConstant_ge : 240 ≤ comparisonConstant

namespace InductiveEulerParameters

/-- The endpoint time of stage `n` is fixed once its activation time is known. -/
def slab (P : InductiveEulerParameters) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, t => t + 2 * inductionHalfLength P.frequency n

/-- The time slab of the stage `0` ends at the time `1`, whatever the activation time. -/
@[simp] theorem slab_zero (P : InductiveEulerParameters) (t : ℝ) : P.slab 0 t = 1 := rfl

/-- The time slab of the stage `n + 1` with activation time `t` ends at `t + 2 τ`, where `τ` is the
half length at the index `n`. In the notation of the paper this is `S_j = t_j + 2 τ_j`. -/
@[simp] theorem slab_succ (P : InductiveEulerParameters) (n : ℕ) (t : ℝ) :
    P.slab (n + 1) t = t + 2 * inductionHalfLength P.frequency n := rfl

/-- The arithmetic estimates on the half lengths in (7.7). -/
structure LifetimeBounds (P : InductiveEulerParameters) : Prop where
  first : inductionHalfLength P.frequency 0 ≤ 1 / 4
  step : ∀ j, 0 < inductionHalfLength P.frequency j ∧
    inductionHalfLength P.frequency j ≤ P.frequency j ^ (-1 / 16 : ℝ) ∧
    4 * inductionHalfLength P.frequency (j + 1) ≤ inductionHalfLength P.frequency j

/-- A sufficiently large initial frequency ensures the required endpoint nesting: there is a
number `N` such that every schedule with `frequency 0 ≥ N` has the lifetime bounds. These say that
`τ₁ ≤ 1/4` and that, for every `j ≥ 1`, the half length `τ_j` is positive, at most
`λ_{j-1}^(-1/16)` and at least `4 τ_{j+1}`, which are the inequalities (7.7) of the paper. They
make each time slab lie inside the one before it and the activation times converge. The proof
takes the larger of the threshold of `TorusEuler.frequencySchedule_halfLength_bounds` and `4¹⁶`;
the second gives `τ₁ ≤ 1/4`. -/
theorem exists_lifetime_threshold : ∃ N : ℝ, ∀ P : InductiveEulerParameters,
    N ≤ P.frequency 0 → P.LifetimeBounds := by
  obtain ⟨N, hN⟩ := frequencySchedule_halfLength_bounds
  refine ⟨max N ((4 : ℝ) ^ (16 : ℕ)), fun P hP => ?_⟩
  have h := hN P.exponentParameter P.order P.threshold P.frequency P.exponentParameter_ge P.initial_order
    P.initial_threshold ((le_max_left _ _).trans hP) P.frequency_step P.order_maximum
    P.threshold_pos P.threshold_floor
  exact ⟨inductionHalfLength_zero_le_quarter ((le_max_right _ _).trans hP) (h 0).2.1, h⟩

end InductiveEulerParameters

open InductiveEulerParameters

/-- The physical velocity, normalized pressure, and actual two-time flow of one stage.
The residual is the physical momentum residual for that pressure.

For a schedule `P`, an index `n` and an activation time, the record is the field `U_n` of
Theorem 7.1 on the closed slab `[0, S]`, `S = P.slab n activation`, with the properties (T1),
(T2) and (T3). The velocity is a continuous function on the torus at each time (`torusVelocity`);
its lift to `ℝ³` is `TorusEuler.InductiveEulerStage.velocity`. The fields say:
(T1) the lift is smooth on `[0, S] × ℝ³`, it is odd and divergence free at each time, and its
Fourier coefficients vanish above `2 λ_n⁵` (`velocity_band`);
(T2) the supremum of `|U_n|` is at most `λ_n` (`velocity_bound`), the flow and its inverse have
Jacobians of norm at most `λ_n` (`deformation`), and the residual is at most `λ_{n+1}⁻³` at every
point (`residual_bound`);
(T3) `v·D²π(t, x)v ≤ (∑_{i<n} λ_i⁻¹) |v|²` for all vectors `v` (`pressure_hessian`).
The other fields state what the paper has by definition: the pressure is smooth on the slab,
periodic and of mean zero; it solves `Δπ = -tr((∇U_n)²)` (`poisson`); and the residual
`∂ₜU_n + (U_n·∇)U_n + ∇π` is the Leray projection of `∂ₜU_n + (U_n·∇)U_n` (`projected_eq`).
No Euler equation is assumed. A stage is the parent of the next step, and the limit theorem
takes the stages of a construction as its input. -/
structure InductiveEulerStage (P : InductiveEulerParameters) (n : ℕ) (activation : ℝ) where
  torusVelocity : ℝ → C(Labels, Vec3)
  pressure : Pressure
  flow : ℝ → Velocity
  smooth_velocity : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => torusVelocity z.1 (toUnitTorus z.2))
    (Icc 0 (P.slab n activation) ×ˢ (univ : Set Vec3))
  odd_velocity : ∀ t ∈ Icc 0 (P.slab n activation), Function.Odd (fun x => torusVelocity t (toUnitTorus x))
  divergence_free : ∀ t ∈ Icc 0 (P.slab n activation), ∀ x,
    divergence (fun y => torusVelocity t (toUnitTorus y)) x = 0
  velocity_band : ∀ t ∈ Icc 0 (P.slab n activation), RealTorusFourierBand (2 * P.frequency n ^ 5) (torusVelocity t)
  velocity_bound : ∀ t ∈ Icc 0 (P.slab n activation), ‖torusVelocity t‖ ≤ P.frequency n
  smooth_pressure : ContDiffOn ℝ ∞ (Function.uncurry pressure) (Icc 0 (P.slab n activation) ×ˢ (univ : Set Vec3))
  periodic_pressure : ∀ t ∈ Icc 0 (P.slab n activation), SpatiallyPeriodic (pressure t)
  mean_zero_pressure : ∀ t ∈ Icc 0 (P.slab n activation), (∫ x in centeredCell, pressure t x) = 0
  poisson : ∀ t ∈ Icc 0 (P.slab n activation), ∀ x, divergence (gradient (pressure t)) x =
    -LinearMap.trace ℝ Vec3 ((fderiv ℝ (fun y => torusVelocity t (toUnitTorus y)) x).comp
      (fderiv ℝ (fun y => torusVelocity t (toUnitTorus y)) x)).toLinearMap
  projected_eq : ∀ t ∈ Icc 0 (P.slab n activation),
    momentumResidual (Icc 0 (P.slab n activation)) (fun r x => torusVelocity r (toUnitTorus x)) pressure t =
      closedSlabLerayMomentum 0 (P.slab n activation) (fun r x => torusVelocity r (toUnitTorus x)) t
  residual_bound : ∀ t ∈ Icc 0 (P.slab n activation), ∀ x,
    ‖momentumResidual (Icc 0 (P.slab n activation)) (fun r y => torusVelocity r (toUnitTorus y)) pressure t x‖ ≤
      ((P.frequency (n + 1))⁻¹)^3
  deformation : DeformationOn (fun t x => torusVelocity t (toUnitTorus x)) flow (P.slab n activation) (P.frequency n)
  pressure_hessian : ∀ t ∈ Icc 0 (P.slab n activation), ∀ x v : Vec3,
    ⟪v, fderiv ℝ (gradient (pressure t)) x v⟫_ℝ ≤ (∑ i ∈ Finset.range n, (P.frequency i)⁻¹) * ‖v‖ ^ 2

namespace InductiveEulerStage

variable {P : InductiveEulerParameters} {n : ℕ} {activation : ℝ}

/-- The velocity on the Euclidean lift of the torus. -/
def velocity (s : InductiveEulerStage P n activation) : Velocity :=
  fun t x => s.torusVelocity t (toUnitTorus x)

/-- The residual of the physical momentum equation. -/
def residual (s : InductiveEulerStage P n activation) : Velocity :=
  momentumResidual (Icc 0 (P.slab n activation)) s.velocity s.pressure

/-- The lift to `ℝ³` of the velocity of a stage is periodic at every time, because it is a function
on the torus composed with the projection. -/
theorem periodic_velocity (s : InductiveEulerStage P n activation) (t : ℝ) :
    SpatiallyPeriodic (s.velocity t) := by
  intro k x
  exact congrArg (s.torusVelocity t) ((toUnitTorus_eq_iff _ _).mpr ⟨k, rfl⟩)

end InductiveEulerStage

/-- The certified increment from one physical stage to its child, with the
child wave's exit data evaluated at the activation it selects.

Let `parent` be a stage of index `n`, `child` a stage of index `n + 1` with activation time `t`
and slab `[0, S]`, and `next` the activation time after `t`. The record is the wave `n + 1` of
Theorem 7.1, with the property (T4), the values (7.3) and the increments (7.4). Its data are the
oscillation `O`, the wave vector `κ` and the amplitude `a` at the origin, the switch (`cutoff`)
and the error at the origin. The fields say:
`center`: on `[t, S]` the pair `(κ, a)` solves the two wave equations over `∇U_n(·, 0)`, it is
nonzero and perpendicular, and it satisfies the two conditions (5.5) with `D = λ_n⁹`;
`activation_step`: `0 ≤ next - t ≤ τ_{n+1}`;
`oscillation_bound` and `correction_bound`: the bounds (7.4), that is, `|O| ≤ λ_{n+1}⁻¹` on
`[0, S]`, and `U_{n+1} - U_n - O` has norm at most `λ_{n+1}⁻¹` in `C^{m,1/2}` for `m ≤ q_{n+1}`;
`oscillation_vanishes` and `oscillation_support`: for `n ≥ 1` the oscillation vanishes on
`[0, t]`, and every point where it does not vanish is within `λ_n⁻¹` of a point of the lattice;
`gradient_split` and `error_bound`: for `r` in `[t, S]`,
`∇U_{n+1}(r, 0) = ∇U_n(r, 0) + cutoff(r) a(r) ⊗ κ(r) + error(r)` and `|error(r)| ≤ λ_{n+1}^(-1/4)`;
`cutoff_complete`: the switch equals one on `[next, S]`;
`strength_at_crossing`, `coupling_at_crossing` and `ratio_at_crossing`: at the time `next`, with
`L = 4 log λ_{n+3}`, the strength `|κ| |a|` lies between `C⁻¹ λ_{n+1}^(1/4)` and
`C λ_{n+1}^(1/4) L²`, the first coupling `ν` of `∇U_n(next, 0)` in the frame of the pair lies
between `π` and `4π`, and the ratio `η/ν` of its two couplings is `L⁻²`.

The next step and the limit theorem use nothing else about a wave. -/
structure InductiveEulerWave (P : InductiveEulerParameters) (n : ℕ)
    {tOld t : ℝ} (parent : InductiveEulerStage P n tOld)
    (child : InductiveEulerStage P (n + 1) t) (next : ℝ) where
  oscillation : Velocity
  waveVector : ℝ → Vec3
  amplitude : ℝ → Vec3
  cutoff : ℝ → ℝ
  error : ℝ → Vec3 →L[ℝ] Vec3
  center : CenterWaveOn (fun r => fderiv ℝ (parent.velocity r) 0) waveVector amplitude t
    (P.slab (n + 1) t) (P.frequency n ^ 9)
  activation_step : 0 ≤ next - t ∧ next - t ≤ inductionHalfLength P.frequency n
  oscillation_bound : ∀ r ∈ Icc 0 (P.slab (n + 1) t), ∀ x, ‖oscillation r x‖ ≤ (P.frequency (n + 1))⁻¹
  correction_bound : ∀ m ≤ P.order (n + 1), ∀ r ∈ Icc 0 (P.slab (n + 1) t),
    let v := child.velocity r - parent.velocity r - oscillation r
    SpatialHolderHalf m v ∧ spatialHolderHalfNorm m v ≤ (P.frequency (n + 1))⁻¹
  oscillation_vanishes : 2 ≤ n + 1 → ∀ r ∈ Icc 0 t, oscillation r = 0
  oscillation_support : ∀ r ∈ Icc 0 (P.slab (n + 1) t), ∀ x, oscillation r x ≠ 0 →
    ∃ z : Fin 3 → ℤ, dist (latticeVector z) x ≤ (P.frequency n)⁻¹
  gradient_split : ∀ r ∈ Icc t (P.slab (n + 1) t),
    fderiv ℝ (child.velocity r) 0 = fderiv ℝ (parent.velocity r) 0 +
      cutoff r • (innerSL ℝ (waveVector r)).smulRight (amplitude r) + error r
  error_bound : ∀ r ∈ Icc t (P.slab (n + 1) t), ‖error r‖ ≤ P.frequency (n + 1) ^ (-1 / 4 : ℝ)
  cutoff_complete : ∀ r ∈ Icc next (P.slab (n + 1) t), cutoff r = 1
  strength_at_crossing :
    P.strengthConstant⁻¹ * P.frequency (n + 1) ^ (1 / 4 : ℝ) ≤ ‖waveVector next‖ * ‖amplitude next‖ ∧
    ‖waveVector next‖ * ‖amplitude next‖ ≤
      P.strengthConstant * P.frequency (n + 1) ^ (1 / 4 : ℝ) * (4 * Real.log (P.frequency (n + 3))) ^ 2
  coupling_at_crossing :
    let ν := entry (frame waveVector amplitude next) (fderiv ℝ (parent.velocity next) 0) 0 1
    Real.pi ≤ ν ∧ ν ≤ 4 * Real.pi
  ratio_at_crossing :
    let B := fderiv ℝ (parent.velocity next) 0
    let E := frame waveVector amplitude next
    entry E B 2 1 / entry E B 0 1 = couplingRatioOfGain (4 * Real.log (P.frequency (n + 3)))

/-- The two available physical stages at a prefix tip, together with
the latest completed wave and the next activation it selected. -/
structure InductiveEulerTip (P : InductiveEulerParameters) (n : ℕ) where
  olderActivation : ℝ
  activation : ℝ
  nextActivation : ℝ
  older : InductiveEulerStage P n olderActivation
  parent : InductiveEulerStage P (n + 1) activation
  wave : InductiveEulerWave P n older parent nextActivation
  activation_nonnegative : 0 ≤ activation
  slab_le_parent : P.slab (n + 1) activation ≤ P.slab n olderActivation

namespace InductiveEulerTip

variable {P : InductiveEulerParameters} {n : ℕ}

/-- The next endpoint fits inside the latest stage's closed time slab. -/
theorem next_slab_lt (p : InductiveEulerTip P n) (h : P.LifetimeBounds) :
    P.slab (n + 2) p.nextActivation < P.slab (n + 1) p.activation := by
  change p.nextActivation + 2 * inductionHalfLength P.frequency (n + 1) <
    p.activation + 2 * inductionHalfLength P.frequency n
  linarith only [p.wave.activation_step.2, (h.step n).1, (h.step n).2.2]

/-- The exact current comparison domain lies inside the interval on which
the preceding pair solves the wave equations. -/
theorem next_activeSlab_subset (p : InductiveEulerTip P n) (h : P.LifetimeBounds) :
    Icc p.nextActivation (P.slab (n + 2) p.nextActivation) ⊆
      Icc p.activation (P.slab (n + 1) p.activation) :=
  Icc_subset_Icc (sub_nonneg.mp p.wave.activation_step.1) (p.next_slab_lt h).le

/-- The next activation time of a tip is not negative: it is not before the activation time of
the last stage, which is not negative. -/
theorem next_activation_nonnegative (p : InductiveEulerTip P n) : 0 ≤ p.nextActivation :=
  p.activation_nonnegative.trans (sub_nonneg.mp p.wave.activation_step.1)

/-- Under the lifetime bounds the time slab of the stage after a tip has a positive end: the next
activation time is not negative and the half length is positive. -/
theorem next_slab_pos (p : InductiveEulerTip P n) (h : P.LifetimeBounds) :
    0 < P.slab (n + 2) p.nextActivation := by
  change 0 < p.nextActivation + 2 * inductionHalfLength P.frequency (n + 1)
  exact add_pos_of_nonneg_of_pos p.next_activation_nonnegative (mul_pos (by norm_num) (h.step (n + 1)).1)

end InductiveEulerTip

/-- The two initial velocities and the first wave. The initial endpoint
times are zero and the same first wave activates the second stage at zero.
In the notation of the paper: the stages `U₀` and `U₁`, the first wave, the activation times
`t₁ = t₂ = 0`, and the value `2π` of the first coupling of the first wave over `U₀` at time
zero, as in (6.4). -/
structure InductiveEulerBase (P : InductiveEulerParameters) where
  stationary : InductiveEulerStage P 0 0
  first : InductiveEulerStage P 1 0
  wave : InductiveEulerWave P 0 stationary first 0
  initial_coupling :
    entry (frame wave.waveVector wave.amplitude 0) (fderiv ℝ (stationary.velocity 0) 0) 0 1 = 2 * Real.pi

namespace InductiveEulerBase

/-- The tip of a base: the stage `0`, the stage `1`, the first wave, and the three activation
times, which are all zero. The lifetime bounds give `S₁ = 2 τ₁ ≤ 1 = S₀`. -/
def tip {P : InductiveEulerParameters} (b : InductiveEulerBase P) (h : P.LifetimeBounds) :
    InductiveEulerTip P 0 :=
  ⟨0, 0, 0, b.stationary, b.first, b.wave, le_rfl, by
    change 0 + 2 * inductionHalfLength P.frequency 0 ≤ 1
    linarith only [h.first]⟩

end InductiveEulerBase

/-- A stage step extends the actual tip. It uses one physical comparison on
the next active slab, and binds its selected pair to the new stage and wave.

Let `p` be a tip with stages `U_n` and `U_{n+1}`, and let `[t, S]` be the interval from its next
activation time `t` to the end `S` of the next slab. A step over `p` holds:
`physical`, the amplification data on `[t, S]`: an older gradient `B`, the preceding wave and an
error `E`, as in (6.5);
`window` and `crossing`, a scaled length at least `2` and a growing wave over these data with wave
vector of length `λ_{n+2}` at the time `t`, with the largest amplitude `λ_{n+2}^(-3/4)` and with a
first crossing at which the ratio of its couplings is `(4 log λ_{n+4})⁻²`;
`child` and `wave`, the stage `U_{n+2}` with activation time `t` and the wave from `U_{n+1}` to it,
whose next activation time is that crossing.
The equations say that the scaled length corresponds to `S`; that `B` is `∇U_n(·, 0)`, the
preceding wave and the error are those of the wave of the tip, and the wave vector and the
amplitude of `wave` are those of the growing wave; and that the ratio of the couplings of the
data is `(4 log λ_{n+3})⁻²`. The last two fields are the smallness conditions (2.5) of the
comparison, with the comparison constant of the schedule.

A prefix is a sequence of such steps, and the limit theorem reads the amplification data and the
crossings from them. Nothing here says how a step is found. -/
structure InductiveEulerStep {P : InductiveEulerParameters} {n : ℕ}
    (p : InductiveEulerTip P n) where
  physical : PhysicalAmplification (Icc p.nextActivation (P.slab (n + 2) p.nextActivation)) p.nextActivation
  window : ℝ
  crossing : physical.GrowingCrossing window (P.frequency (n + 2)) (P.frequency (n + 2) ^ (-3 / 4 : ℝ))
    (couplingRatioOfGain (4 * Real.log (P.frequency (n + 4))))
  child : InductiveEulerStage P (n + 2) p.nextActivation
  wave : InductiveEulerWave P (n + 1) p.parent child crossing.crossing
  physical_window : physical.clock window = P.slab (n + 2) p.nextActivation
  window_ge : 2 ≤ window
  preceding_vector : physical.kp = p.wave.waveVector
  preceding_amplitude : physical.ap = p.wave.amplitude
  older_gradient : ∀ t ∈ Icc p.nextActivation (P.slab (n + 2) p.nextActivation), physical.B t = fderiv ℝ (p.older.velocity t) 0
  preceding_error : ∀ t ∈ Icc p.nextActivation (P.slab (n + 2) p.nextActivation), physical.E t = p.wave.error t
  current_vector : crossing.waveVector = wave.waveVector
  current_amplitude : crossing.amplitude = wave.amplitude
  prescribed_ratio : physical.ratio = couplingRatioOfGain (4 * Real.log (P.frequency (n + 3)))
  comparison_ratio : (P.comparisonConstant : ℝ) * physical.ratio ≤ 1
  comparison_error : (P.comparisonConstant : ℝ) * window ^ P.comparisonConstant * physical.errorSize ≤ physical.ratio

namespace InductiveEulerStep

/-- The tip after a step: the last stage of the old tip, the new stage, the new wave, and as next
activation time the crossing of the growing wave of the step. -/
def tip {P : InductiveEulerParameters} {n : ℕ} {p : InductiveEulerTip P n}
    (d : InductiveEulerStep p) (h : P.LifetimeBounds) : InductiveEulerTip P (n + 1) :=
  ⟨p.activation, p.nextActivation, d.crossing.crossing, p.parent, d.child, d.wave,
    p.next_activation_nonnegative, (p.next_slab_lt h).le⟩

end InductiveEulerStep

/-- A prefix is indexed by its exact tip. Each constructor appends a step
to the previous tip without a choice of replacement stages or wave data.

A prefix of index `n` is a base followed by `n` steps, each over the tip that the steps before it
produce; its tip holds the stages `U_n` and `U_{n+1}`. It is the hypothesis of the inductive step
in Lean: the proof of Theorem 7.1 supposes that the construction has been carried out through
the step before the new one, and a rule for the next step receives the whole prefix. Most of a
step uses the tip only. `TorusEuler.InductiveEulerPrefix.next_coupling_bounds` uses all the
crossings of a prefix. -/
inductive InductiveEulerPrefix (P : InductiveEulerParameters) (h : P.LifetimeBounds) :
    (n : ℕ) → InductiveEulerTip P n → Type where
  | initial (base : InductiveEulerBase P) : InductiveEulerPrefix P h 0 (base.tip h)
  | append {n : ℕ} {p : InductiveEulerTip P n} (prior : InductiveEulerPrefix P h n p)
      (step : InductiveEulerStep p) : InductiveEulerPrefix P h (n + 1) (step.tip h)

namespace InductiveEulerPrefix

variable {P : InductiveEulerParameters} {h : P.LifetimeBounds}

/-- Recover the exact stage tip and compatible prefix at an earlier index. -/
noncomputable def lookup {n : ℕ} {tip : InductiveEulerTip P n} (p : InductiveEulerPrefix P h n tip) :
    (k : ℕ) → k ≤ n → Σ q : InductiveEulerTip P k, InductiveEulerPrefix P h k q :=
  match p with
  | .initial b => by
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact ⟨b.tip h, .initial b⟩
  | @InductiveEulerPrefix.append _ _ n tip p step => fun k hk =>
    if hEq : k = n + 1 then by
      subst k
      exact ⟨step.tip h, .append p step⟩
    else p.lookup k (by omega)

/-- Looking up a prefix at its own index returns its tip and the prefix itself. -/
@[simp] theorem lookup_self {n : ℕ} {tip : InductiveEulerTip P n} (p : InductiveEulerPrefix P h n tip)
    (hn : n ≤ n) : p.lookup n hn = ⟨tip, p⟩ := by
  cases p with
  | initial _ => rfl
  | append _ _ => simp [lookup]

/-- Appending a stage preserves the exact prefix at every earlier index. -/
theorem lookup_append_le {n : ℕ} {tip : InductiveEulerTip P n}
    (p : InductiveEulerPrefix P h n tip) (d : InductiveEulerStep tip)
    {k : ℕ} (hk : k ≤ n) (hk' : k ≤ n + 1) :
    (p.append d).lookup k hk' = p.lookup k hk := by
  simp [lookup, show k ≠ n + 1 by omega]

/-- Looking up an earlier stage in a looked-up prefix yields the same exact prefix. -/
theorem lookup_lookup {n : ℕ} {tip : InductiveEulerTip P n}
    (p : InductiveEulerPrefix P h n tip) {k l : ℕ} (hkl : k ≤ l) (hln : l ≤ n) :
    (p.lookup l hln).2.lookup k hkl = p.lookup k (hkl.trans hln) := by
  induction p generalizing l with
  | initial _ =>
    obtain rfl := Nat.eq_zero_of_le_zero hln
    rw [lookup_self]
  | @append n tip prior step ih =>
    by_cases hl : l = n + 1
    · subst l
      rw [lookup_self]
    · have hln' : l ≤ n := by omega
      rw [lookup_append_le prior step hln', lookup_append_le prior step (hkl.trans hln')]
      exact ih hkl hln'


/-- Consecutive lookup results are joined by the actual recorded step, including its crossing. -/
theorem exists_lookup_step {n : ℕ} {tip : InductiveEulerTip P n}
    (p : InductiveEulerPrefix P h n tip) {k : ℕ} (hk : k + 1 ≤ n) :
    let old := p.lookup k ((Nat.le_succ k).trans hk)
    ∃ d : InductiveEulerStep old.1, p.lookup (k + 1) hk = ⟨d.tip h, old.2.append d⟩ := by
  dsimp only
  have hL := p.lookup_lookup (Nat.le_succ k) hk
  rw [← hL]
  rcases p.lookup (k + 1) hk with ⟨_, q⟩
  cases q with
  | append prior step =>
    rw [lookup_append_le prior step (le_refl k), lookup_self]
    exact ⟨step, rfl⟩


end InductiveEulerPrefix


namespace InductiveEulerTip

/-- The latest wave's first coupling at the activation it selected. -/
def exitCoupling {P : InductiveEulerParameters} {n : ℕ} (p : InductiveEulerTip P n) : ℝ :=
  entry (frame p.wave.waveVector p.wave.amplitude p.nextActivation)
    (fderiv ℝ (p.older.velocity p.nextActivation) 0) 0 1

end InductiveEulerTip

namespace InductiveEulerStep

variable {P : InductiveEulerParameters} {n : ℕ} {p : InductiveEulerTip P n}

/-- The strain of the stored physical window is the actual parent gradient. -/
theorem parent_gradient (d : InductiveEulerStep p) (h : P.LifetimeBounds) :
    EqOn d.physical.gradient (fun t => fderiv ℝ (p.parent.velocity t) 0)
      (Icc p.nextActivation (P.slab (n + 2) p.nextActivation)) := by
  intro t ht
  have hprev := p.next_activeSlab_subset h ht
  have hs := p.wave.gradient_split t hprev
  rw [p.wave.cutoff_complete t ⟨ht.1, hprev.2⟩, one_smul] at hs
  rw [PhysicalAmplification.gradient, d.preceding_vector, d.preceding_amplitude,
    d.older_gradient t ht, d.preceding_error t ht]
  exact hs.symm

/-- A stored successor records the physical crossing between the two exact
couplings in the prefix. -/
theorem scheduledPhysicalCrossing (d : InductiveEulerStep p) (h : P.LifetimeBounds) :
    IsScheduledPhysicalCrossing p.exitCoupling (d.tip h).exitCoupling
      (scheduledCrossingRatio P.frequency n) (scheduledCrossingRatio P.frequency (n + 1)) := by
  refine ⟨_, _, d.window, P.frequency (n + 2), P.frequency (n + 2) ^ (-3 / 4 : ℝ),
    d.physical, d.crossing, ?_, d.prescribed_ratio, ?_⟩
  · unfold PhysicalAmplification.firstCoupling PhysicalAmplification.basis InductiveEulerTip.exitCoupling
    rw [d.preceding_vector, d.preceding_amplitude,
      d.older_gradient _ d.physical.activation]
  · have ht := d.crossing.crossing_in_slab
    have ht' : d.crossing.crossing ∈ Icc p.nextActivation (P.slab (n + 2) p.nextActivation) :=
      ⟨ht.1, ht.2.trans_eq d.physical_window⟩
    have hGrad := d.parent_gradient h ht'
    change d.physical.gradient d.crossing.crossing = fderiv ℝ (p.parent.velocity d.crossing.crossing) 0 at hGrad
    unfold PhysicalAmplification.physicalNu
    rw [hGrad, d.current_vector, d.current_amplitude]
    rfl

end InductiveEulerStep

namespace InductiveEulerPrefix

variable {P : InductiveEulerParameters} {h : P.LifetimeBounds}
  {n : ℕ} {p : InductiveEulerTip P n} (a : InductiveEulerPrefix P h n p)

/-- In every prefix the first coupling of the first wave at time zero is `2π`, the value (6.4) of
the stationary shear. This is the starting value of the sum that bounds the later couplings. -/
theorem initial_coupling : (a.lookup 0 (Nat.zero_le n)).1.exitCoupling = 2 * Real.pi := by
  induction a with
  | initial b => exact b.initial_coupling
  | @append n p prior d ih =>
    rw [lookup_append_le _ _ (Nat.zero_le n)]
    exact ih

/-- Each adjacent pair of looked-up tips inherits the actual crossing of its
stored successor, including its prescribed geometric ratio. -/
theorem scheduledPhysicalCrossing {i : ℕ} (hi : i + 1 ≤ n) :
    IsScheduledPhysicalCrossing
      (a.lookup i ((Nat.le_succ i).trans hi)).1.exitCoupling
      (a.lookup (i + 1) hi).1.exitCoupling
      (scheduledCrossingRatio P.frequency i) (scheduledCrossingRatio P.frequency (i + 1)) := by
  obtain ⟨d, hd⟩ := a.exists_lookup_step hi
  rw [hd]
  exact d.scheduledPhysicalCrossing h

include a in
/-- The new coupling bound follows from the finite prefix and the newly
selected crossing. The physical construction of the new stage can use it
before the new stage or its wave has been added to the prefix.

Statement: let `frequency 0 ≥ e⁴`, let `a` be a prefix with tip `p`, and let `w` be amplification
data whose first coupling is the first coupling of the last wave of `p` at its next activation
time and whose ratio of couplings is the scheduled ratio of the index `n`. For every growing wave
`d` over `w` with a crossing at the scheduled ratio of the index `n + 1`, the first coupling of
the gradient of `w` in the frame of `d`, at the crossing, lies between `π` and `4π`. This is the
bound `π ≤ ν ≤ 4π` of (7.3) for the wave that is being constructed;
`TorusEuler.InductiveEulerPrefix.later_wave_exit_coupling` applies it to the selected later wave.

In the proof the couplings at the crossings of the prefix and the new one form a finite sequence
that starts at `2π`. Consecutive terms are joined by a crossing, which changes the logarithm of
the coupling by at most twice the ratio of that crossing, and the ratios decrease at least by the
factor `32` at each step. `TorusEuler.frequencySchedule_physical_coupling_prefix_bounds` sums
these changes. -/
theorem next_coupling_bounds (hLarge : Real.exp 4 ≤ P.frequency 0)
    {I : Set ℝ} {start window scale peak : ℝ} {w : PhysicalAmplification I start}
    (d : w.GrowingCrossing window scale peak (scheduledCrossingRatio P.frequency (n + 1)))
    (hfirst : w.firstCoupling = p.exitCoupling) (hratio : w.ratio = scheduledCrossingRatio P.frequency n) :
    Real.pi ≤ w.physicalNu d.waveVector d.amplitude d.crossing ∧
      w.physicalNu d.waveVector d.amplitude d.crossing ≤ 4 * Real.pi := by
  let νnext := w.physicalNu d.waveVector d.amplitude d.crossing
  let ν (i : ℕ) := if hi : i ≤ n then (a.lookup i hi).1.exitCoupling else νnext
  have h0 : ν 0 = 2 * Real.pi := by
    simpa only [ν, dite_eq_left (Nat.zero_le n)] using a.initial_coupling
  have hCross (i : ℕ) (hi : i < n + 1) :
      IsScheduledPhysicalCrossing (ν i) (ν (i + 1))
        (scheduledCrossingRatio P.frequency i) (scheduledCrossingRatio P.frequency (i + 1)) := by
    by_cases hl : i + 1 ≤ n
    · simpa only [ν, dite_eq_left ((Nat.le_succ i).trans hl), dite_eq_left hl] using a.scheduledPhysicalCrossing hl
    · have heq : i = n := by omega
      subst i
      simp only [ν, dite_eq_left le_rfl, lookup_self, dite_eq_right hl]
      exact ⟨I, start, window, scale, peak, w, d, hfirst, hratio, rfl⟩
  have hbound := frequencySchedule_physical_coupling_prefix_bounds (ν := ν) (n + 1)
    P.exponentParameter_ge hLarge P.frequency_step P.order_maximum h0 hCross (n + 1) le_rfl
  change Real.pi ≤ νnext ∧ νnext ≤ 4 * Real.pi
  simpa only [ν, dite_eq_right (show ¬ n + 1 ≤ n by omega)] using hbound.2.2

end InductiveEulerPrefix



/-- The inputs to the infinite induction are an initial pair and a local
successor construction on certified finite prefixes: the lifetime bounds of the schedule, a base,
and a rule `successor` that gives a step over the tip of every prefix. From these the stages
`TorusEuler.InductiveEulerConstruction.stage`, the activation times and the waves are defined by
recursion, and `TorusEuler.InductiveEulerConstruction.stages` and
`TorusEuler.InductiveEulerConstruction.centralWaves` put them in the form that the limit theorem
takes. The record is the Lean form of the sequence of Theorem 7.1. Its existence is proved in
`Euler.Torus.Induction.ScheduledConstruction`. -/
structure InductiveEulerConstruction (P : InductiveEulerParameters) where
  lifetime : P.LifetimeBounds
  base : InductiveEulerBase P
  successor : ∀ (n : ℕ) (p : InductiveEulerTip P n),
    InductiveEulerPrefix P lifetime n p → InductiveEulerStep p

namespace InductiveEulerConstruction

variable {P : InductiveEulerParameters} (c : InductiveEulerConstruction P)

/-- The exact finite prefixes generated by repeated local extension. -/
def trace (n : ℕ) : Σ p : InductiveEulerTip P n, InductiveEulerPrefix P c.lifetime n p :=
  match n with
  | 0 => ⟨c.base.tip c.lifetime, .initial c.base⟩
  | j + 1 =>
    let a := trace j
    let d := c.successor j a.1 a.2
    ⟨d.tip c.lifetime, .append a.2 d⟩

/-- The tip of a construction at the index `n`: the stages `U_n` and `U_{n+1}`, the wave between
them and the activation time of the wave after it. -/
abbrev tip (n : ℕ) : InductiveEulerTip P n := (c.trace n).1

/-- A local step is chosen once at its generated prefix. -/
def selectedStep (n : ℕ) : InductiveEulerStep (c.tip n) :=
  c.successor n (c.trace n).1 (c.trace n).2

/-- The activation sequence is read from the successively appended stages. -/
def activation : ℕ → ℝ
  | 0 => 0
  | n + 1 => (c.tip n).activation

/-- The physical stage retained at each index, with its actual activation. -/
def stage : ∀ n, InductiveEulerStage P n (c.activation n)
  | 0 => c.base.stationary
  | n + 1 => (c.tip n).parent

/-- The activation time of the index `0` is zero. This index belongs to the stationary shear, which
has no wave; the value is a convention. -/
@[simp] theorem activation_zero : c.activation 0 = 0 := rfl
/-- The first wave is activated at time zero: `t₁ = 0`. -/
@[simp] theorem activation_one : c.activation 1 = 0 := rfl
/-- The second wave is activated at time zero: `t₂ = 0`. -/
@[simp] theorem activation_two : c.activation 2 = 0 := rfl

/-- From the third wave on, the activation time is the crossing of the wave before it:
`t_{n+3}` is the crossing of the growing wave of the step selected at the index `n`. -/
theorem activation_crossing (n : ℕ) :
    c.activation (n + 3) = (c.selectedStep n).crossing.crossing := rfl

private theorem older_velocity (n : ℕ) : (c.tip n).older.velocity = (c.stage n).velocity := by
  cases n <;> rfl

/-- The closed time slab of each retained stage. -/
def slab (n : ℕ) : ℝ := P.slab n (c.activation n)

/-- The time slabs of a construction decrease strictly: `S_{n+1} < S_n`. So every stage is defined
on the slab of the next one, where it serves as the parent. -/
theorem slab_succ_lt (n : ℕ) : c.slab (n + 1) < c.slab n := by
  cases n with
  | zero =>
    change 0 + 2 * inductionHalfLength P.frequency 0 < 1
    linarith only [c.lifetime.first]
  | succ n => exact (c.tip n).next_slab_lt c.lifetime

/-- The oscillation `O_n` of the wave `n`, the field of the increments (7.4). It is zero at the
index `0`, where there is no wave. In a scheduled construction it is the oscillatory part of the
expansion over the stage `n - 1`, before the frequency cutoff. -/
def oscillation : ℕ → Velocity
  | 0 => 0
  | n + 1 => (c.tip n).wave.oscillation

/-- The wave vector at the origin of the wave `n`, as a function of time, and zero at the index
`0`. -/
def waveVector : ℕ → ℝ → Vec3
  | 0 => 0
  | n + 1 => (c.tip n).wave.waveVector

/-- The amplitude at the origin of the wave `n`, as a function of time, and zero at the index
`0`. -/
def amplitude : ℕ → ℝ → Vec3
  | 0 => 0
  | n + 1 => (c.tip n).wave.amplitude

/-- The switch in time of the wave `n`, and zero at the index `0`. -/
def cutoff : ℕ → ℝ → ℝ
  | 0 => 0
  | n + 1 => (c.tip n).wave.cutoff

/-- The error at the origin in the splitting (T4) of the gradient of the stage `n`, and zero at the
index `0`. -/
def error : ℕ → ℝ → Vec3 →L[ℝ] Vec3
  | 0 => 0
  | n + 1 => (c.tip n).wave.error

/-- Serialize the retained physical fields and certified increments into the
common stage family used by the limit argument: the schedule, the activation times and the
slabs, and for every index the velocity on the torus, the residual and the oscillation, with
(T1), the bounds of (T2) for the velocity and the residual, and (7.4). The record
`TorusEuler.InductiveEulerStages` is the hypothesis on the stages in the limit theorem
`TorusEuler.finiteTimeSingularity_of_inductiveEulerStages`. The pressures, the flows and the bound
(T3) are not part of it. Every field is a field of a stage or of a wave of the construction. -/
def stages : InductiveEulerStages where
  -- the schedule
  exponentParameter := P.exponentParameter
  threshold := P.threshold
  order := P.order
  frequency := P.frequency
  exponentParameter_ge := P.exponentParameter_ge
  initial_order := P.initial_order
  initial_threshold := P.initial_threshold
  frequency_step := P.frequency_step
  order_maximum := P.order_maximum
  threshold_pos := P.threshold_pos
  threshold_floor := P.threshold_floor
  -- the activation times and the ends of the time slabs
  activation := c.activation
  slab := c.slab
  activation_zero := c.activation_zero
  first_activation := c.activation_one
  second_activation := c.activation_two
  slab_base := rfl
  slab_step _ := rfl
  activation_step n := (c.tip n).wave.activation_step
  -- the fields of the stages, with (T1) and the bounds of (T2) for the velocity and the residual
  torusVelocity n := (c.stage n).torusVelocity
  residual n := (c.stage n).residual
  oscillation := c.oscillation
  smooth n := (c.stage n).smooth_velocity
  odd n := (c.stage n).odd_velocity
  divergence_free n := (c.stage n).divergence_free
  velocity_bound n := (c.stage n).velocity_bound
  velocity_band n := (c.stage n).velocity_band
  projected_residual n t ht := ((c.stage n).projected_eq t ht).symm
  residual_bound n := (c.stage n).residual_bound
  -- the increments (7.4), from the waves
  oscillation_bound n := (c.tip n).wave.oscillation_bound
  correction_bound n m hm t ht := by
    change SpatialHolderHalf m ((c.tip n).parent.velocity t - (c.stage n).velocity t -
      (c.tip n).wave.oscillation t) ∧ spatialHolderHalfNorm m
      ((c.tip n).parent.velocity t - (c.stage n).velocity t - (c.tip n).wave.oscillation t) ≤
        (P.frequency (n + 1))⁻¹
    rw [← c.older_velocity n]
    exact (c.tip n).wave.correction_bound m hm t ht
  oscillation_vanishes n hn := by
    cases n with
    | zero => omega
    | succ j => exact (c.tip j).wave.oscillation_vanishes hn
  oscillation_support n := (c.tip n).wave.oscillation_support

/-- The same prefix choices supply the entire family of central waves
and physical crossings used in the terminal estimates: for every index the wave vector, the
amplitude, the switch and the error at the origin with the splitting (T4) and the values (7.3),
and for every step its amplification data and its growing wave with the first crossing, tied to
the stages by the equations of the step. The record `TorusEuler.InductiveEulerCentralWaves` is
the hypothesis on the waves in the limit theorem, which derives from it the growth of the
vorticity at the origin and the divergence of its time integral. Every field is a field of a wave
or of a selected step of the construction. -/
def centralWaves : InductiveEulerCentralWaves c.stages where
  -- the waves at the origin, with the splitting (T4) and the values (7.3)
  waveVector := c.waveVector
  amplitude := c.amplitude
  cutoff := c.cutoff
  error := c.error
  strengthConstant := P.strengthConstant
  strengthConstant_ge := P.strengthConstant_ge
  gradient_split n t ht := by
    change fderiv ℝ ((c.tip n).parent.velocity t) 0 = fderiv ℝ ((c.stage n).velocity t) 0 +
      (c.tip n).wave.cutoff t • (innerSL ℝ ((c.tip n).wave.waveVector t)).smulRight ((c.tip n).wave.amplitude t) +
      (c.tip n).wave.error t
    rw [← c.older_velocity n]
    exact (c.tip n).wave.gradient_split t ht
  error_bound n := (c.tip n).wave.error_bound
  cutoff_complete n := (c.tip n).wave.cutoff_complete
  strength_at_crossing n := (c.tip n).wave.strength_at_crossing
  coupling_at_crossing n := by
    change Real.pi ≤ entry (frame (c.tip n).wave.waveVector (c.tip n).wave.amplitude (c.tip n).nextActivation)
      (fderiv ℝ ((c.stage n).velocity (c.tip n).nextActivation) 0) 0 1 ∧
      entry (frame (c.tip n).wave.waveVector (c.tip n).wave.amplitude (c.tip n).nextActivation)
        (fderiv ℝ ((c.stage n).velocity (c.tip n).nextActivation) 0) 0 1 ≤ 4 * Real.pi
    rw [← c.older_velocity n]
    exact (c.tip n).wave.coupling_at_crossing
  -- the amplification data and the growing wave of each step, with their equations
  comparisonConstant := P.comparisonConstant
  comparisonConstant_ge := P.comparisonConstant_ge
  window n := (c.selectedStep n).window
  physical n := (c.selectedStep n).physical
  crossing n := (c.selectedStep n).crossing
  physical_window n := (c.selectedStep n).physical_window
  window_ge n := (c.selectedStep n).window_ge
  preceding_vector n := (c.selectedStep n).preceding_vector
  preceding_amplitude n := (c.selectedStep n).preceding_amplitude
  older_gradient n t ht := by
    change (c.selectedStep n).physical.B t = fderiv ℝ ((c.stage n).velocity t) 0
    rw [← c.older_velocity n]
    exact (c.selectedStep n).older_gradient t ht
  preceding_error n := (c.selectedStep n).preceding_error
  current_vector n := (c.selectedStep n).current_vector
  current_amplitude n := (c.selectedStep n).current_amplitude
  crossing_time n := (c.activation_crossing n).symm
  prescribed_ratio n := (c.selectedStep n).prescribed_ratio
  comparison_ratio n := (c.selectedStep n).comparison_ratio
  comparison_error n := (c.selectedStep n).comparison_error

end InductiveEulerConstruction

/-- The real torus field obtained from the two signed Fourier modes of the stationary shear. -/
def stationaryShearTorus (s : ℝ) : C(Labels, Vec3) := by
  classical
  refine ⟨fun z => periodicRealPartVector (stationaryShearComplexTorus s z),
    periodicRealPartVector.continuous.comp ?_⟩
  unfold stationaryShearComplexTorus finiteFourierSum
  exact continuous_finsetSum _ fun k _ => (mFourier k).continuous.smul continuous_const

/-- The lift to `ℝ³` of the torus field `stationaryShearTorus s` is the stationary shear with the
parameter `s`. -/
@[simp] theorem stationaryShearTorus_lift (s : ℝ) (x : Vec3) :
    stationaryShearTorus s (toUnitTorus x) = stationaryShear s x := by
  change periodicRealPartVector (stationaryShearComplexTorus s (toUnitTorus x)) = _
  rw [stationaryShearComplexTorus_lift, periodicRealPartVector_complexifyVector]

/-- For `|s| ≤ 1` and `C ≥ 1 + 4π` the explicit flow (6.2) of the stationary shear is a flow of
the shear on `[0, 1]` that commutes with the lattice translations, and the Jacobians of the flow
and of its inverse have norm at most `C`. This is the bound of (T2) for the flow of `U₀`. -/
theorem stationaryShear_stage_deformation {s C : ℝ} (hs : |s| ≤ 1)
    (hC : 1 + 4 * Real.pi ≤ C) :
    DeformationOn (fun _ => stationaryShear s) (fun r t => stationaryShearFlow s (t - r)) 1 C := by
  refine ⟨stationaryShear_isLabelFlowOn s _, fun r _ t _ n x =>
    stationaryShearFlow_lattice_equiv s (t - r) n x, fun t ht => ?_⟩
  simp only [sub_zero, zero_sub]
  refine ⟨⟨stationaryShearFlow_inverse s t, fun x => ?_⟩, fun x => ?_, fun x => ?_⟩
  · simpa only [neg_neg] using stationaryShearFlow_inverse s (-t) x
  · exact ⟨(hasFDerivAt_stationaryShearFlow s t x).differentiableAt,
      (stationaryShearFlow_jacobian_norms hs ht x).1.trans hC⟩
  · have hinv : stationaryShearFlow s t (stationaryShearFlow s (-t) x) = x := by
      simpa only [neg_neg] using stationaryShearFlow_inverse s (-t) x
    have h := (stationaryShearFlow_jacobian_norms hs ht (stationaryShearFlow s (-t) x)).2
    rw [hinv] at h
    exact ⟨(hasFDerivAt_stationaryShearFlow s (-t) x).differentiableAt, h.trans hC⟩

/-- For the stationary shear the Leray projection of `∂ₜU + (U·∇)U` on the slab `[0, 1]` is zero,
because the shear does not depend on time and its advection term vanishes. So the residual of
`U₀` is its projected momentum, as a stage requires. -/
theorem stationaryShear_closedSlabLerayMomentum_zero (s t : ℝ) :
    closedSlabLerayMomentum 0 1 (fun _ => stationaryShear s) t = 0 := by
  have hzero : periodicLerayHolderLift (0 : Vec3 → Vec3) = 0 := by
    change periodicLerayHolderLift (fun _ => (0 : Vec3)) = (fun _ => 0)
    simpa only [map_zero] using periodicLerayHolderLift_pullback (0 : HalfHolder Labels Vec3)
  unfold closedSlabLerayMomentum
  have h : (fun x => derivWithin (fun _ : ℝ => stationaryShear s x) (Icc 0 1) t +
      fderiv ℝ (stationaryShear s) x (stationaryShear s x)) = 0 := by
    funext x
    simp [stationaryShear_advection]
  rw [h, hzero]

/-- The actual stationary shear, tilted by the scheduled first-wave gain
`4 * log (P.frequency 3)`, supplies the base stage.

Let `ε₁ = (4 log λ₃)⁻²` be the first ratio of the schedule, and assume `|ε₁| ≤ 1` and
`1 + 4π ≤ λ₀`. Then the shear `U₀(x) = sin(2π x₁)(e₀ + ε₁ e₂)` of (6.1), with coordinates counted
from zero, is a stage of index `0` on the slab `[0, 1]`: its pressure is zero, its flow is the
explicit one of (6.2), its residual is zero, and (T1), (T2) and (T3) hold. This is the case
`j = 0` of Theorem 7.1, and it shows that the record `TorusEuler.InductiveEulerStage` has an
instance. The first wave is selected over this stage.

The fields are checked one by one. Smoothness, oddness, zero divergence and the two Fourier modes
`±e₁` come from `TorusEuler.stationaryShear_base_T1`; the velocity is at most `2 ≤ λ₀`; the flow
bound is `TorusEuler.stationaryShear_stage_deformation`; and the Poisson equation, the residual
and the Hessian bound hold because the pressure and the advection term are zero. -/
def stationaryInductiveEulerStage (P : InductiveEulerParameters)
    (hs : |couplingRatioOfGain (4 * Real.log (P.frequency 3))| ≤ 1)
    (hfreq : 1 + 4 * Real.pi ≤ P.frequency 0) : InductiveEulerStage P 0 0 := by
  let s := couplingRatioOfGain (4 * Real.log (P.frequency 3))
  have htwo : 2 ≤ P.frequency 0 := by linarith only [hfreq, Real.pi_gt_three]
  have hfreq₁ : 0 ≤ P.frequency 1 := by
    rw [P.frequency_step 0]
    positivity
  have hT1 := stationaryShear_base_T1 (s := s) (show 1 ≤ P.frequency 0 by linarith only [htwo])
  have hvelocity : (fun (_ : ℝ) x => stationaryShearTorus s (toUnitTorus x)) =
      (fun _ => stationaryShear s) := by
    funext t x
    exact stationaryShearTorus_lift s x
  have hres (t : ℝ) : momentumResidual (Icc 0 1) (fun _ => stationaryShear s) (fun _ _ => 0) t = 0 :=
    funext (stationaryShear_closed_residual s t)
  refine {
    torusVelocity := fun _ => stationaryShearTorus s
    pressure := fun _ _ => 0
    flow := fun r t => stationaryShearFlow s (t - r)
    smooth_velocity := ?_
    odd_velocity := ?_
    divergence_free := ?_
    velocity_band := ?_
    velocity_bound := ?_
    smooth_pressure := contDiffOn_const
    periodic_pressure := fun _ _ _ _ => rfl
    mean_zero_pressure := fun _ _ => integral_zero _ _
    poisson := ?_
    projected_eq := ?_
    residual_bound := ?_
    deformation := ?_
    pressure_hessian := ?_ }
  -- (T1): the shear is smooth, odd and divergence free
  · change ContDiffOn ℝ ∞ (Function.uncurry (fun (_ : ℝ) x =>
      stationaryShearTorus s (toUnitTorus x))) (Icc 0 1 ×ˢ (univ : Set Vec3))
    rw [hvelocity]
    exact hT1.1
  · intro t _
    simp only [stationaryShearTorus_lift]
    exact odd_stationaryShear s
  · intro t _ x
    simp only [stationaryShearTorus_lift]
    exact divergence_stationaryShear s x
  -- (T1): its only Fourier modes are `±e₁`, which lie in the band
  · intro t _ k hk
    have hcomplex : (fun z => periodicComplexifyVector (stationaryShearTorus s z)) =
        stationaryShearComplexTorus s := by
      funext z
      obtain ⟨x, rfl⟩ := toUnitTorus_surjective z
      rw [stationaryShearTorus_lift, stationaryShearComplexTorus_lift]
    rw [hcomplex]
    exact hT1.2.2.2.2 k (fun hmem => (not_lt_of_ge ((mem_frequencyBand _ _).mp hmem)) hk)
  -- (T2): the velocity is at most `2 ≤ λ₀`
  · intro t _
    apply (ContinuousMap.norm_le (stationaryShearTorus s) (by linarith only [htwo])).mpr
    intro z
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective z
    rw [stationaryShearTorus_lift]
    exact (norm_stationaryShear_le hs x).trans htwo
  -- the zero pressure solves the Poisson equation, and the residual and its projection vanish
  · intro t _ x
    simp only [stationaryShearTorus_lift]
    exact (stationaryShear_normalized_pressure s).2 x
  · intro t _
    rw [hvelocity, InductiveEulerParameters.slab_zero, hres, stationaryShear_closedSlabLerayMomentum_zero]
  · intro t _ x
    rw [hvelocity, InductiveEulerParameters.slab_zero, hres, Pi.zero_apply, norm_zero]
    exact pow_nonneg (inv_nonneg.mpr hfreq₁) _
  -- (T2): the explicit flow and the bound for its Jacobians
  · rw [hvelocity, InductiveEulerParameters.slab_zero]
    exact stationaryShear_stage_deformation hs hfreq
  -- (T3): the Hessian of the zero pressure is zero, and the sum over no indices is zero
  · intro t _ x v
    simp

/-- The lifted velocity of the stage `stationaryInductiveEulerStage` is the stationary shear with
the first ratio of the schedule as its parameter, at every time. -/
@[simp] theorem stationaryInductiveEulerStage_velocity (P : InductiveEulerParameters)
    (hs : |couplingRatioOfGain (4 * Real.log (P.frequency 3))| ≤ 1)
    (hfreq : 1 + 4 * Real.pi ≤ P.frequency 0) (t : ℝ) (x : Vec3) :
    (stationaryInductiveEulerStage P hs hfreq).velocity t x =
      stationaryShear (couplingRatioOfGain (4 * Real.log (P.frequency 3))) x :=
  stationaryShearTorus_lift _ _


/-- Attach the selected comparison to the actual next stage and its wave. -/
noncomputable def InductiveEulerStep.ofLaterWaveSelection
    {P : InductiveEulerParameters} {n : ℕ} (p : InductiveEulerTip P n)
    (w : LaterPhysicalWindow p.older.velocity p.parent.velocity p.wave.waveVector
      p.wave.amplitude p.wave.error p.nextActivation (P.slab (n + 2) p.nextActivation))
    (d : LaterWaveSelection p.parent.velocity w.physical P.comparisonConstant
      (inductionHalfLength P.frequency (n + 1)) (P.frequency (n + 2))
      (4 * Real.log (P.frequency (n + 4))) (P.frequency (n + 1) ^ 9))
    (child : InductiveEulerStage P (n + 2) p.nextActivation)
    (wave : InductiveEulerWave P (n + 1) p.parent child d.crossing.crossing)
    (hk : d.crossing.waveVector = wave.waveVector)
    (ha : d.crossing.amplitude = wave.amplitude) : InductiveEulerStep p where
  physical := w.physical
  window := d.window
  crossing := d.crossing
  child := child
  wave := wave
  physical_window := d.clock_eq
  window_ge := d.window_ge
  preceding_vector := w.preceding_vector_eq
  preceding_amplitude := w.preceding_amplitude_eq
  older_gradient := fun t _ => congrFun w.older_gradient_eq t
  preceding_error := fun t _ => congrFun w.error_eq t
  current_vector := hk
  current_amplitude := ha
  prescribed_ratio := by
    unfold PhysicalAmplification.ratio PhysicalAmplification.firstCoupling
      PhysicalAmplification.thirdCoupling PhysicalAmplification.basis
    rw [w.preceding_vector_eq, w.preceding_amplitude_eq, w.older_gradient_eq]
    exact p.wave.ratio_at_crossing
  comparison_ratio := d.comparison_ratio
  comparison_error := d.comparison_error


/-- Recover the actual comparison window directly from a certified prefix tip. -/
theorem InductiveEulerTip.exists_laterPhysicalWindow
    {P : InductiveEulerParameters} {n : ℕ} (p : InductiveEulerTip P n)
    (h : P.LifetimeBounds) (hbase : 1 < P.frequency 0) :
    Nonempty (LaterPhysicalWindow p.older.velocity p.parent.velocity p.wave.waveVector
      p.wave.amplitude p.wave.error p.nextActivation (P.slab (n + 2) p.nextActivation)) := by
  let finish := P.slab (n + 2) p.nextActivation
  let start := p.nextActivation
  let parentFinish := P.slab (n + 1) p.activation
  let olderFinish := P.slab n p.olderActivation
  have hsub : Icc start finish ⊆ Icc p.activation parentFinish := p.next_activeSlab_subset h
  have htime : start ≤ finish := by
    change p.nextActivation ≤ p.nextActivation + 2 * inductionHalfLength P.frequency (n + 1)
    linarith only [(h.step (n + 1)).1]
  have hfit : finish < parentFinish := p.next_slab_lt h
  have htimeParent : 0 < parentFinish := (p.next_slab_pos h).trans hfit
  have htimeOlder : 0 < olderFinish := htimeParent.trans_le p.slab_le_parent
  have hfOlder : finish ≤ olderFinish := hfit.le.trans p.slab_le_parent
  have hprePos : 0 ≤ start := p.next_activation_nonnegative
  have hOldCont := MovingWaveVector.continuousOn_central_gradient_of_smooth
    (u := p.older.velocity) htimeOlder hprePos hfOlder p.older.smooth_velocity
  have hNewCont := MovingWaveVector.continuousOn_central_gradient_of_smooth
    (u := p.parent.velocity) htimeParent hprePos hfit.le p.parent.smooth_velocity
  let frameAt := frame p.wave.waveVector p.wave.amplitude start
  let B := fderiv ℝ (p.older.velocity start) 0
  have hν : 0 < entry frameAt B 0 1 := Real.pi_pos.trans_le p.wave.coupling_at_crossing.1
  have hm := frequencySchedule_frequency_mono P.exponentParameter P.order P.frequency
    P.exponentParameter_ge hbase.le P.frequency_step
  have hL : 0 < 4 * Real.log (P.frequency (n + 3)) :=
    mul_pos (by norm_num) (Real.log_pos (hbase.trans_le (hm (Nat.zero_le _))))
  have hη : 0 < entry frameAt B 2 1 := by
    have heps : 0 < couplingRatioOfGain (4 * Real.log (P.frequency (n + 3))) :=
      inv_pos.mpr (sq_pos_of_pos hL)
    have heq : entry frameAt B 2 1 / entry frameAt B 0 1 =
        couplingRatioOfGain (4 * Real.log (P.frequency (n + 3))) := p.wave.ratio_at_crossing
    have hquot : 0 < entry frameAt B 2 1 / entry frameAt B 0 1 := heq.symm ▸ heps
    exact (div_pos_iff_of_pos_right hν).mp hquot
  refine MovingWaveVector.exists_laterPhysicalWindow_of_stage htime hsub
    hOldCont hNewCont ?_ p.wave.center.nonzero p.wave.center.covector p.wave.center.amplitude
    p.wave.gradient_split ?_ hν hη
  · intro t ht
    exact p.older.divergence_free t ⟨hprePos.trans ht.1, ht.2.trans hfOlder⟩ 0
  · intro t ht
    exact p.wave.cutoff_complete t ⟨ht.1, ht.2.trans hfit.le⟩

/-- The older truncated stage supplies its raw central gradient bounds on
the actual later comparison interval. -/
theorem exists_inductiveEulerTip_olderGradient_threshold :
    ∃ N : ℝ, 1 ≤ N ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} (p : InductiveEulerTip P n),
        P.LifetimeBounds → N ≤ P.frequency 0 →
        let B := fun t => fderiv ℝ (p.older.velocity t) (0 : Vec3)
        let Bt := fun t => derivWithin B (Icc 0 (P.slab n p.olderActivation)) t
        ∀ t ∈ Icc p.nextActivation (P.slab (n + 2) p.nextActivation),
          HasDerivWithinAt B (Bt t) (Icc p.nextActivation (P.slab (n + 2) p.nextActivation)) t ∧
            ‖B t‖ ≤ P.frequency n ^ 9 ∧ ‖Bt t‖ ≤ P.frequency n ^ 18 := by
  obtain ⟨N, hN, hOld⟩ := exists_older_central_gradient_raw_bounds_of_projectedMomentum
  refine ⟨N, hN, ?_⟩
  intro P n p h hBase
  have hmono := frequencySchedule_frequency_mono P.exponentParameter P.order P.frequency
    P.exponentParameter_ge (hN.trans hBase) P.frequency_step
  have hParent := p.next_slab_lt h
  have hfit := hParent.le.trans p.slab_le_parent
  have hOlderPos := (p.next_slab_pos h).trans_le hfit
  exact hOld hOlderPos p.next_activation_nonnegative hfit
    (hBase.trans (hmono (Nat.zero_le n))) (hN.trans (hBase.trans (hmono (Nat.zero_le (n + 1)))))
    p.older.torusVelocity p.older.residual p.older.smooth_velocity
    (fun t ht => ⟨p.older.velocity_bound t ht, p.older.velocity_band t ht⟩)
    p.older.divergence_free (fun t ht => (p.older.projected_eq t ht).symm)
    p.older.residual_bound


set_option maxHeartbeats 550000 in
/-- A certified prefix tip supplies every input of the next physical
comparison, including the actual older gradient's time derivative.

Statement: for every strength constant `C ≥ 2` there are a comparison constant `C₀ ≥ 240` and a
number `N > 1` with the following property. Let `P` be a schedule with the lifetime bounds, with
`frequency 0 ≥ N` and with the constants `C` and `C₀`, and let `p` be a tip with stages `U_n` and
`U_{n+1}`. Then, on the interval from the next activation time of `p` to the end of the next
slab, there are amplification data whose older gradient is `∇U_n(·, 0)`, whose preceding wave and
error are those of the wave of `p`, and whose gradient is `∇U_{n+1}(·, 0)`. Over these data there
is a later wave: a growing wave whose wave vector has length `λ_{n+2}` at the start and whose
largest amplitude is `λ_{n+2}^(-3/4)`, its first crossing at the ratio `(4 log λ_{n+4})⁻²`, which
lies in the first half of the interval, the two smallness conditions (2.5), and the two
conditions (5.5) with `D = λ_{n+1}⁹`.

This is item 2 and the first part of item 3 of the proof of Theorem 7.1 for a later wave, and
`TorusEuler.InductiveEulerTip.exists_selectedLaterInput_threshold` builds the next wave on it.
The proof reads from the tip the hypotheses of the selection theorem
`TorusEuler.MovingWaveVector.exists_frequencySchedule_selectLaterWave`. The ratio, the strength
and the first coupling at the next activation time are the values (7.3) of the wave of the tip,
the error is at most `λ_{n+1}^(-1/4)` by (T4), and the older gradient and its time derivative are
bounded by `λ_n⁹` and `λ_n¹⁸` as in (7.6). -/
theorem exists_inductiveEulerTip_laterWave_threshold (C : ℝ) (hC : 2 ≤ C) :
    ∃ (C₀ : ℕ) (N : ℝ), 240 ≤ C₀ ∧ 1 < N ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} (p : InductiveEulerTip P n),
        P.LifetimeBounds → N ≤ P.frequency 0 →
        P.strengthConstant = C → P.comparisonConstant = C₀ →
        ∃ w : LaterPhysicalWindow p.older.velocity p.parent.velocity p.wave.waveVector
          p.wave.amplitude p.wave.error p.nextActivation (P.slab (n + 2) p.nextActivation),
          Nonempty (LaterWaveSelection p.parent.velocity w.physical P.comparisonConstant
            (inductionHalfLength P.frequency (n + 1)) (P.frequency (n + 2))
            (4 * Real.log (P.frequency (n + 4))) (P.frequency (n + 1) ^ 9)) := by
  have hCp : 0 < C := (by norm_num : (0 : ℝ) < 2).trans_le hC
  -- the selection theorem for the strength bounds `C⁻¹` and `C`, and the older gradient bounds
  obtain ⟨C₀, Nsel, hC₀, hNsel, hSel⟩ :=
    MovingWaveVector.exists_frequencySchedule_selectLaterWave C⁻¹ C (inv_pos.mpr hCp) hCp
  obtain ⟨Nold, _, hOld⟩ := exists_inductiveEulerTip_olderGradient_threshold
  refine ⟨C₀, max Nsel Nold, hC₀, hNsel.trans_le (le_max_left _ _), ?_⟩
  intro P n p h hBase hStrengthConstant hComparisonConstant
  have hBaseSel : Nsel ≤ P.frequency 0 := (le_max_left _ _).trans hBase
  have hBaseOld : Nold ≤ P.frequency 0 := (le_max_right _ _).trans hBase
  -- the amplification data on the next interval, from the splitting (T4) of the tip
  obtain ⟨w⟩ := p.exists_laterPhysicalWindow h (hNsel.trans_le hBaseSel)
  let Bt (t : ℝ) := derivWithin (fun u => fderiv ℝ (p.older.velocity u) (0 : Vec3))
    (Icc 0 (P.slab n p.olderActivation)) t
  have hBt := hOld p h hBaseOld
  -- the strength, the first coupling and the ratio of the data are the values (7.3) of the tip
  have hB : w.physical.initialStrength =
      ‖p.wave.waveVector p.nextActivation‖ * ‖p.wave.amplitude p.nextActivation‖ := by
    unfold PhysicalAmplification.initialStrength
    rw [w.preceding_vector_eq, w.preceding_amplitude_eq]
  have hν : w.physical.firstCoupling =
      entry (frame p.wave.waveVector p.wave.amplitude p.nextActivation)
        (fderiv ℝ (p.older.velocity p.nextActivation) 0) 0 1 := by
    unfold PhysicalAmplification.firstCoupling PhysicalAmplification.basis
    rw [w.preceding_vector_eq, w.preceding_amplitude_eq, w.older_gradient_eq]
  have hRatio : w.physical.ratio = couplingRatioOfGain (4 * Real.log (P.frequency (n + 3))) := by
    unfold PhysicalAmplification.ratio PhysicalAmplification.thirdCoupling
      PhysicalAmplification.firstCoupling PhysicalAmplification.basis
    rw [w.preceding_vector_eq, w.preceding_amplitude_eq, w.older_gradient_eq]
    exact p.wave.ratio_at_crossing
  have hσlo : C⁻¹ * P.frequency (n + 1) ^ (1 / 4 : ℝ) ≤ w.physical.initialStrength := by
    rw [hB, ← hStrengthConstant]
    exact p.wave.strength_at_crossing.1
  have hσhi : w.physical.initialStrength ≤
      C * P.frequency (n + 1) ^ (1 / 4 : ℝ) * (4 * Real.log (P.frequency (n + 3))) ^ 2 := by
    rw [hB, ← hStrengthConstant]
    exact p.wave.strength_at_crossing.2
  obtain ⟨hνlo, hνhi⟩ : Real.pi ≤ w.physical.firstCoupling ∧ w.physical.firstCoupling ≤ 4 * Real.pi := by
    rw [hν]
    exact p.wave.coupling_at_crossing
  have hSlab := p.next_activeSlab_subset h
  -- the selection, with the bounds for the older gradient and the error bound of (T4)
  have hSelect := hSel P.exponentParameter P.order P.threshold P.frequency
    P.exponentParameter_ge P.initial_order P.initial_threshold hBaseSel P.frequency_step
    P.order_maximum P.threshold_pos P.threshold_floor n w Bt rfl
    hRatio hσlo hσhi hνlo hνhi
    (fun t ht => (hBt t ht).1) (fun t ht => (hBt t ht).2.1) (fun t ht => (hBt t ht).2.2)
    (fun t ht => p.wave.error_bound t (hSlab ht))
  exact ⟨w, by simpa only [hComparisonConstant] using hSelect⟩


/-- The selected exit's first-coupling bounds and ratio use the actual parent
gradient. They are available before constructing the cutoff child. -/
theorem InductiveEulerPrefix.later_wave_exit_coupling
    {P : InductiveEulerParameters} {h : P.LifetimeBounds} {n : ℕ} {p : InductiveEulerTip P n}
    (a : InductiveEulerPrefix P h n p) (hLarge : Real.exp 4 ≤ P.frequency 0)
    (w : LaterPhysicalWindow p.older.velocity p.parent.velocity p.wave.waveVector
      p.wave.amplitude p.wave.error p.nextActivation (P.slab (n + 2) p.nextActivation))
    (d : LaterWaveSelection p.parent.velocity w.physical P.comparisonConstant
      (inductionHalfLength P.frequency (n + 1)) (P.frequency (n + 2))
      (4 * Real.log (P.frequency (n + 4))) (P.frequency (n + 1) ^ 9)) :
    let t := d.crossing.crossing
    let E := frame d.crossing.waveVector d.crossing.amplitude t
    let B := fderiv ℝ (p.parent.velocity t) 0
    Real.pi ≤ entry E B 0 1 ∧ entry E B 0 1 ≤ 4 * Real.pi ∧
      entry E B 2 1 / entry E B 0 1 = couplingRatioOfGain (4 * Real.log (P.frequency (n + 4))) := by
  have hFirst : w.physical.firstCoupling = p.exitCoupling := by
    unfold PhysicalAmplification.firstCoupling PhysicalAmplification.basis InductiveEulerTip.exitCoupling
    rw [w.preceding_vector_eq, w.preceding_amplitude_eq, w.older_gradient_eq]
  have hRatio : w.physical.ratio = scheduledCrossingRatio P.frequency n := by
    unfold PhysicalAmplification.ratio PhysicalAmplification.firstCoupling
      PhysicalAmplification.thirdCoupling PhysicalAmplification.basis scheduledCrossingRatio
    rw [w.preceding_vector_eq, w.preceding_amplitude_eq, w.older_gradient_eq]
    exact p.wave.ratio_at_crossing
  have hν := a.next_coupling_bounds hLarge d.crossing hFirst hRatio
  let t := d.crossing.crossing
  have ht : t ∈ Icc p.nextActivation (P.slab (n + 2) p.nextActivation) :=
    ⟨d.crossing.crossing_in_slab.1, d.crossing.crossing_in_slab.2.trans_eq d.clock_eq⟩
  have hB : w.physical.gradient t = fderiv ℝ (p.parent.velocity t) 0 := w.parent_gradient_eq ht
  have hη := d.crossing.crossing_ratio
  change w.physical.physicalEta d.crossing.waveVector d.crossing.amplitude t /
      w.physical.physicalNu d.crossing.waveVector d.crossing.amplitude t = _ at hη
  change Real.pi ≤ w.physical.physicalNu d.crossing.waveVector d.crossing.amplitude t ∧
    w.physical.physicalNu d.crossing.waveVector d.crossing.amplitude t ≤ 4 * Real.pi at hν
  simp only [PhysicalAmplification.physicalNu, PhysicalAmplification.physicalEta, hB] at hν hη
  exact ⟨hν.1, hν.2, hη⟩


end

end TorusEuler
