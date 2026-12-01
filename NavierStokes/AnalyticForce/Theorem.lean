/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.AnalyticForce.ClayForce
import NavierStokes.AnalyticForce.NoGlobalSolution
import NavierStokes.AnalyticForce.Slice
import NavierStokes.AnalyticForce.UniformAnalytic
import NavierStokes.Comparator.Bridge.Paper
import NavierStokes.R3.Theorem
import NavierStokes.Robustness.AxisymmetricCore
import NavierStokes.Robustness.Theorem
import Questions.NavierStokes

/-!
# Forced blowup with a force that is real-analytic in space before the singular time

## Motivation

Question `analytic` (Hou's third question, "Could this blowup be built with a real-analytic
force?", thought experiment `analytic-force`): is there a forced blowup from rest whose force is
real-analytic in the space variable at the times before the singular time? Theorem 1.1 gives,
for every viscosity `ν > 0`, a smooth flow from rest with compact support that blows up at time
one, with a smooth force of compact support that has no global smooth solution of uniformly
bounded energy from rest. A force with compact support is real-analytic in space only at the
times at which it vanishes (`NavierStokes.AnalyticForce.force_eq_zero_of_analyticOnNhd`). This
file states what the companion flows of `NavierStokes.AnalyticForce.Companion` give when compact
support is given up. Some results also bear on other questions. A companion changes velocity
and pressure by as little as prescribed and keeps the blowup, with a changed force whose size is
not compared (question `perturbation`, Hou's first question). For `ν > 0` the force of a
companion determines the velocity before time one and has no global smooth solution of
uniformly bounded energy from rest (question `force`, Hou's second question).

## The idea

The fields of this file are an analytic companion of a flow of Theorem 1.1. The companions that
this file constructs change the velocity and the pressure of the flow on time slabs to Gaussian
averages in space; the new force is the residual of the new velocity and pressure, and is not
an average of the old force. The relation `AnalyticCompanion` records the properties and not
this formula: the three corrections are decaying fields and vanish at the times outside
`(0, 1)`. Every flow with the properties of Theorem 1.1 has analytic companions whose velocity
and pressure differ from the original ones by at most a prescribed positive continuous function
`η` of time at every point, and for each order in the weighted derivatives up to that order at
the times close enough to the ends of the time interval
(`exists_analyticCompanion`, `SmallAtEnds`). For `ν > 0` the velocity of the companion is the
velocity of every smooth solution of uniformly bounded energy from rest with its force before
time one; the pressures are not compared (`AnalyticCompanion.velocity_eq`). A global smooth
solution would be continuous up to time one, and the speed of the companion is unbounded near
time one. So the force of the companion has no global smooth solution of uniformly bounded
energy from rest (`AnalyticCompanion.no_global_solution`).

So for every `ν > 0` there are fields with the properties `AnalyticBlowup ν`, which are listed
under the main results, whose force has no global smooth solution of uniformly bounded energy
from rest (`breakdown_analytic`); the zero datum and this force satisfy the three clauses of
statement (C) of the Clay problem (`AnalyticBlowup.breakdown_R3`). No fields have both these
properties and the properties of Theorem 1.1 (`not_analyticBlowup_of_candidate`): the velocity
of a flow of Theorem 1.1 has compact support in space and is not zero at some time `0 < t < 1`,
and a real-analytic function on `ℝ³` with compact support vanishes.

`breakdown_companion` is the statement for a flow of Theorem 1.1 whose core is exactly
axisymmetric and whose velocity at the origin is known (`NavierStokesR3.RefinedProperties`; the
proof of Theorem 1.1 builds such a flow): this flow has analytic companions as close as prescribed,
without a global solution for their forces. Further properties are stated without the flow
(`breakdown_analytic_core`). There are `c > 0` and `T < 1` such that for every positive
continuous function `η` on `(0, 1)` the fields can be chosen with `√(1 - t) ‖u (t, 0)‖ → ∞` as
`t ↑ 1`, with a force that is flat at the point `(1, 0)`, and so that for `T < t < 1` the velocity
commutes with the rotations about the vertical axis on the ball `‖x‖ < c √(1 - t)` up to an
error of norm at most `η t`. The reasons are short. The correction of the velocity is bounded,
so the origin stays singular (`AnalyticCompanion.typeII`). The correction of the force is smooth
and vanishes at the times `t > 1`, so the force stays flat (`AnalyticCompanion.flatAt_force`). A
velocity within `e` of a velocity that commutes with a rotation at a point commutes with that
rotation at the point up to `2 e` (`exists_core_of_refined`).

## Main results

* **definition** `NavierStokes.AnalyticForce.AnalyticBlowup ν u p f` collects the properties:
  - `(u, p)` is a smooth flow of bounded energy on `[0, 1)` with the force `f`, from rest, whose
    speed is bounded on `[0, T'] × ℝ³` for every `T' < 1` and unbounded near time one in a ball;
  - `f` is smooth on space-time with every derivative bounded, vanishes at the times `t ≤ 0`,
    and satisfies the force condition of the Clay statement (decay of all derivatives,
    `NavierStokes.Comparator.ForceConditionDecay`);
  - at every time `0 < t < 1` the functions `u (t, ·)`, `p (t, ·)`, `f (t, ·)` are
    real-analytic on `ℝ³`, with bounds `‖D^k‖ ≤ M k! r^(-k)` for the derivatives in space of
    every order `k` that are uniform on the compact subsets of `(0, 1) × ℝ³`: on
    `[a, b] × {‖x‖ ≤ R}` for all `0 < a`, `b < 1` and `R`.
* **definition** `NavierStokes.AnalyticForce.AnalyticCompanion ν u p f u' p' f'`: `(u', p', f')`
  has the properties `AnalyticBlowup ν`, and `u' - u`, `p' - p`, `f' - f` are decaying fields
  that vanish at the times outside `(0, 1)`.
* **construction** `NavierStokes.AnalyticForce.analyticCompanion`: the companion fields of
  every flow with the properties of Theorem 1.1, at every real viscosity and for all admissible
  widths, are an analytic companion of the flow.
* **construction** `NavierStokes.AnalyticForce.exists_analyticCompanion`: every flow with the
  properties of Theorem 1.1, at every real viscosity, has for every positive continuous
  function `η` on `(0, 1)` an analytic companion whose velocity and pressure differ from the
  original ones by fields that are below `η`, with their weighted derivatives toward the ends of
  the time interval (`SmallAtEnds`). The witness is the companion of this folder; the forces are
  not compared in size.
* **all** `NavierStokes.AnalyticForce.AnalyticCompanion.velocity_eq`: for `ν > 0`, uniqueness
  of the velocity of a companion flow before time one. The velocity of every analytic companion
  of a flow of Theorem 1.1 is the velocity of every smooth solution of uniformly bounded energy
  from rest with its force on `[0, T)`, for `T ≤ 1`. The pressures are not compared.
* **all** `NavierStokes.AnalyticForce.AnalyticCompanion.no_global_solution`: for `ν > 0`, no
  global smooth solution of uniformly bounded energy from rest for the force of any analytic
  companion of a flow of Theorem 1.1.
* **all** `NavierStokes.AnalyticForce.not_analyticBlowup_of_candidate`: no flow with the
  properties of Theorem 1.1 at a real viscosity `ν` has the properties `AnalyticBlowup ν`.
* **all** `NavierStokes.AnalyticForce.not_existenceAndSmoothnessRn`: a force without a global
  smooth solution of uniformly bounded energy from rest has, with the zero datum, no solution in
  the sense of the Clay statement (C). This holds for every force and every `ν`.
* **all** `NavierStokes.AnalyticForce.AnalyticBlowup.breakdown_R3`: for an analytic blowup whose
  force has no global smooth solution of uniformly bounded energy from rest, the three clauses
  of that statement hold.
* **family** `NavierStokes.AnalyticForce.AnalyticCompanion.typeII`: every analytic companion of
  fields with `NavierStokesR3.RefinedProperties` has a singular origin: `√(1 - t) ‖u' (t, 0)‖`
  tends to infinity as `t ↑ 1`.
* **all** `NavierStokes.AnalyticForce.AnalyticCompanion.flatAt_force`: if a force is flat at a
  point `(1, x₀)`, so is the force of every analytic companion. For fields with
  `RefinedProperties` this gives a companion force that is flat at the point `(1, 0)`.
* **family** `NavierStokes.AnalyticForce.exists_core_of_refined`: for fields with
  `RefinedProperties` there are `c > 0` and `T < 1` such that every velocity within `e t` of
  their velocity at every point of the times `0 < t < 1` commutes with the rotations about the
  vertical axis up to `2 e t`, for `T < t < 1` and `‖x‖ < c √(1 - t)`.
* **construction** `NavierStokes.AnalyticForce.breakdown_companion`: for every `ν > 0`, a flow
  of Theorem 1.1 with `RefinedProperties` and, for every positive continuous `η` on `(0, 1)`, an
  analytic companion of it that is `η`-close in the sense of `SmallAtEnds` and whose force has
  no global smooth solution of uniformly bounded energy from rest. The statement is
  existential: one base flow for each `ν`, which does not depend on `η`, and one companion for
  each `η`.
* **construction** `NavierStokes.AnalyticForce.breakdown_analytic_core`: for every `ν > 0`,
  fields with `AnalyticBlowup ν` whose force has no global smooth solution of uniformly bounded
  energy from rest, with a velocity that is unbounded at the origin faster than the
  self-similar rate, a force that is flat at the point `(1, 0)`, and a core that is
  axisymmetric up to a prescribed error. One flow is chosen for each positive continuous `η` on
  `(0, 1)`. The statement is existential.
* **construction** `NavierStokes.AnalyticForce.breakdown_analytic`: for every `ν > 0`, fields
  with `AnalyticBlowup ν` whose force has no global smooth solution of uniformly bounded energy
  from rest. The statement is existential: one triple of fields for each `ν`. A family of such
  fields, one for each flow of Theorem 1.1 and each admissible choice of widths, is given by
  `analyticCompanion` and `AnalyticCompanion.no_global_solution`.

## Relations

* `breakdown_analytic_core` is a corollary of `breakdown_companion`: it takes the base flow
  and its companion for `η / 2`, and applies `AnalyticCompanion.typeII`,
  `AnalyticCompanion.flatAt_force` and `exists_core_of_refined`. `breakdown_analytic` is a
  corollary of `breakdown_analytic_core`: the case `η = 1`, without the further properties.
* `breakdown_companion` extends `NavierStokesR3.breakdown_refined`
  (`NavierStokes/Robustness/Theorem.lean`): the base flow is the flow of that theorem, with its
  three conclusions, and the companions are added (`exists_analyticCompanion`,
  `AnalyticCompanion.no_global_solution`).
* Relation to `NavierStokesR3.breakdown` (`NavierStokes/R3/Theorem.lean`): the properties
  `AnalyticBlowup` ask no compact support, and no fields have both `AnalyticBlowup` and the
  properties of Theorem 1.1 (`not_analyticBlowup_of_candidate`). So `breakdown_analytic` is a
  statement about other fields than those of Theorem 1.1.
* `AnalyticCompanion.no_global_solution` is not a case of
  `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`
  (`NavierStokes/Robustness/Breakdown.lean`): no support of the companion velocity is used. In
  the other direction that statement is a case of `no_global_solution_of_smoothBlowup`, on which
  `AnalyticCompanion.no_global_solution` rests (`NavierStokes.AnalyticForce.Relations` proves
  it again in this way, with `recovers`).
* `AnalyticBlowup.breakdown_R3` gives the three clauses of
  `NavierStokes.Comparator.navier_stokes_breakdown_R3` (`NavierStokes/Comparator/Solution.lean`)
  for the force of an analytic blowup, if that force has no global smooth solution of uniformly
  bounded energy from rest. With `breakdown_analytic` this proves the statement of that
  theorem again, with other witnesses (in `NavierStokes.AnalyticForce.Relations`, with
  `recovers`).
* Used here, of this folder: the companion fields `velocity`, `pressure`, `force`, the widths
  `Admissible` and `exists_admissible`, `smoothBlowup_companion`, `smallAtEnds_tsum_piece`, and
  the decay and the vanishing of the corrections (`NavierStokes.AnalyticForce.Companion`);
  `Decaying` and `SmallAtEnds` (`NavierStokes.AnalyticForce.Small`); `BoundedSmooth`
  (`NavierStokes.AnalyticForce.Average`); `wide` and `exists_Icc_wide`
  (`NavierStokes.AnalyticForce.TimePartition`); `analyticOnNhd_velocity`,
  `analyticOnNhd_pressure`, `analyticOnNhd_force` (`NavierStokes.AnalyticForce.Analytic`);
  `AnalyticBounds`, `analyticBounds_velocity`, `analyticBounds_pressure`, `analyticBounds_force`
  (`NavierStokes.AnalyticForce.UniformAnalytic`); `forceConditionDecay_companion`
  (`NavierStokes.AnalyticForce.ClayForce`); `velocity_eq_of_smoothBlowup`,
  `exists_gradient_bound_of_sub`, `no_global_solution_of_boundedSmooth_sub`
  (`NavierStokes.AnalyticForce.NoGlobalSolution`);
  `eq_zero_of_analyticOnNhd_of_hasCompactSupport` (`NavierStokes.AnalyticForce.Slice`);
  `flatAt_of_eqOn_of_mem_closure` (`NavierStokes.AnalyticForce.CurlReduction`).
* Used here, of the older library: `NavierStokesR3.SmoothBlowup` (`NavierStokes/Relax/Gap.lean`);
  `NavierStokesR3.ProblemStatement.CandidateProperties` and `GlobalFiniteEnergySolution`
  (`NavierStokes/R3/ProblemStatement.lean`); `NavierStokesR3.RefinedProperties` and
  `RefinedProperties.typeII` (`NavierStokes/Robustness/Theorem.lean`); `NavierStokes.FlatAt`
  (`NavierStokes/Robustness/Gevrey.lean`); the rotations `NavierStokes.CylindricalResidual.frame`;
  `AxisymmetricCore.norm_frame` (`NavierStokes/Robustness/AxisymmetricCore.lean`); the
  conditions of the Clay statement `ForceConditionDecay`, `InitialVelocityConditionDecay` and
  `NavierStokesExistenceAndSmoothnessRn` (`NavierStokes/Comparator/Definitions.lean`).
* Of this folder, only `NavierStokes.AnalyticForce.Relations` imports this file.

## What stays open

Analyticity is in the space variable at each fixed time `0 < t < 1`. Nothing is proved here
about analyticity in time. No analyticity is asserted at the times `t ≥ 1`, where the force of
a companion is the force of the original flow; if that force is flat at a point of the time
one, so is the force of the companion (`AnalyticCompanion.flatAt_force`). The constants `M`, `r`
of the bounds depend on `a`, `b`, `R`; nothing is proved about them as `b ↑ 1`.
No analyticity jointly in `(t, x)` is proved.

The velocity and the pressure of a companion are compared with the original ones
(`SmallAtEnds`). The forces are not compared in size. No bound for the derivatives at the times
of the compact intervals is prescribed (`exists_analyticCompanion`). In
`AnalyticCompanion.velocity_eq` the pressures are not compared.

About the core of `breakdown_analytic_core`, which is axisymmetric up to `η`: the error bound
is for the values of the velocity; it is an upper bound, and that the error is not zero is not
proved.

Constantin, Ignatova and Vicol prove (their Theorem 1.1, at viscosity one, on a parabolic
cylinder below the terminal point): a suitable weak solution that is smooth before the terminal
time, is exactly axisymmetric on a ball of positive radius at each time (1.8), and whose angular
mean satisfies their bounds (1.7) for some `0 < h < 1/2`, is regular at the terminal point if
its force is bounded in `C²` in space uniformly up to the terminal time (1.5) and has bounds
`M a^(-|α|) |α|!` for its partial derivatives in space on every ball of smaller radius and every
compact interval of times inside the open time interval of the cylinder (1.6). The fields of
`breakdown_analytic_core` have a force that is smooth with bounded derivatives, their bounds
`AnalyticBlowup.bounds` are the bounds (1.6) with the Fréchet derivative of order `k` in place
of the partial derivatives of order `k`, the origin is a singular point at the terminal time,
and (1.8) holds up to `η t` in the supremum norm on the core. Not proved here: the bounds (1.7)
for these fields, that they are suitable weak solutions in the sense of that paper, that the
defect of axisymmetry is not zero, and anything about that theorem.

## Implementation notes

`not_existenceAndSmoothnessRn` uses the translation `globalSolutionOfComparator` of
`NavierStokes.Comparator.Bridge.Paper`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1.
* C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation*, Clay Mathematics
  Institute, [PDF](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
  Statement (C) and the conditions (4), (5).
* P. Constantin, M. Ignatova and V. Vicol, *Regularity of asymptotically axisymmetric solutions
  to the 3D Navier-Stokes equations with analytic forcing*,
  [arXiv:2609.20803v2](https://arxiv.org/abs/2609.20803v2). Theorem 1.1 and Remark 2.4.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace NavierStokes.AnalyticForce

open NavierStokes.ProblemStatement (Space SpaceTime VelocityField PressureField
  spatialDivergence)
open NavierStokesR3.ProblemStatement (CandidateProperties GlobalFiniteEnergySolution
  navierStokesResidual UniformFiniteEnergy)
open NavierStokes.Comparator (ForceConditionDecay NavierStokesExistenceAndSmoothnessRn)
open NavierStokes.ComparatorBridge (toComparator)
open NavierStokes.CylindricalResidual (frame)

open NavierStokesR3 (globalSolutionOfComparator)

/-! ## The properties -/

/-- **A forced blowup from rest whose force is real-analytic in space before the singular
time.** The fields `(u, p, f)` have these properties at viscosity `ν`: `(u, p)` is a smooth flow
of bounded energy on `[0, 1)` with the force `f` that blows up at time one; `u` vanishes at time
zero; `f` is smooth on space-time with bounded derivatives, vanishes at the times `t ≤ 0` and
satisfies the force condition of the Clay statement; at every time `0 < t < 1` the functions
`u (t, ·)`, `p (t, ·)`, `f (t, ·)` are real-analytic on `ℝ³`, with analytic bounds that are
uniform on `[a, b] × {‖x‖ ≤ R}` for all `0 < a`, `b < 1` and `R`. No support condition is asked,
and nothing is asked at the times `t ≥ 1` beyond the smoothness and the decay of the force.
For every `ν > 0`, `breakdown_analytic` gives fields that have these properties. -/
structure AnalyticBlowup (ν : ℝ) (u : VelocityField) (p : PressureField) (f : VelocityField) :
    Prop where
  /-- `(u, p)` is a smooth flow of bounded energy on `[0, 1)` with the force `f` whose speed is
  bounded on `[0, T'] × ℝ³` for every `T' < 1` and unbounded near time one in a ball. -/
  blowup : NavierStokesR3.SmoothBlowup ν 1 u p f
  /-- The velocity vanishes at time zero. -/
  initial : ∀ x : Space, u (0, x) = 0
  /-- The force is smooth on space-time and each of its derivatives is bounded. -/
  force_smooth : BoundedSmooth f
  /-- The force vanishes at the times `t ≤ 0`. -/
  force_initial : ∀ z : SpaceTime, z.1 ≤ 0 → f z = 0
  /-- The force, with the space variable first, is smooth on `ℝ³ × [0, ∞)` and all its
  derivatives decay faster than every power of `1 + ‖x‖ + t`. -/
  force_decay : ForceConditionDecay (toComparator f)
  /-- At every time `0 < t < 1` velocity, pressure and force are real-analytic on `ℝ³`. -/
  analytic : ∀ t ∈ Ioo (0 : ℝ) 1, AnalyticOnNhd ℝ (fun x : Space ↦ u (t, x)) univ ∧
    AnalyticOnNhd ℝ (fun x : Space ↦ p (t, x)) univ ∧
    AnalyticOnNhd ℝ (fun x : Space ↦ f (t, x)) univ
  /-- For `0 < a`, `b < 1` and every `R` there are constants `M` and `r > 0` that bound the
  derivatives in space of every order `k` of velocity, pressure and force by `M k! r^(-k)` at
  the times of `[a, b]` and the points with `‖x‖ ≤ R`. The constants depend on `a`, `b`, `R`. -/
  bounds : ∀ a b : ℝ, 0 < a → b < 1 → ∀ R : ℝ,
    AnalyticBounds u (Icc a b) (Metric.closedBall 0 R) ∧
    AnalyticBounds p (Icc a b) (Metric.closedBall 0 R) ∧
    AnalyticBounds f (Icc a b) (Metric.closedBall 0 R)

/-- `(u', p', f')` is an analytic companion of the fields `(u, p, f)` at viscosity `ν`:
`(u', p', f')` has the properties `AnalyticBlowup ν`, and the differences `u' - u`, `p' - p`,
`f' - f` are decaying fields (smooth on space-time, every derivative bounded by a constant times
every negative power of `1 + ‖x‖`, uniformly in time) that vanish at the times outside `(0, 1)`.
`analyticCompanion` gives one for every flow with the properties of Theorem 1.1. -/
structure AnalyticCompanion (ν : ℝ) (u : VelocityField) (p : PressureField) (f : VelocityField)
    (u' : VelocityField) (p' : PressureField) (f' : VelocityField) : Prop
    extends AnalyticBlowup ν u' p' f' where
  /-- The difference of the velocities is a decaying field. -/
  velocity_sub : Decaying fun z ↦ u' z - u z
  /-- The difference of the pressures is a decaying field. -/
  pressure_sub : Decaying fun z ↦ p' z - p z
  /-- The difference of the forces is a decaying field. -/
  force_sub : Decaying fun z ↦ f' z - f z
  /-- At the times outside `(0, 1)` the fields are not changed. -/
  eq_outside : ∀ z : SpaceTime, z.1 ∉ Ioo (0 : ℝ) 1 → u' z = u z ∧ p' z = p z ∧ f' z = f z

variable {ν : ℝ} {u u' f f' : VelocityField} {p p' : PressureField} {K : Set Space}
  {ρ : ℤ → ℝ}

/-! ## Analytic companions of a flow of Theorem 1.1 -/

/-- **The companion fields are an analytic companion.** For a flow `(u, p, f, K)` with the
properties of Theorem 1.1 at viscosity `ν` and admissible widths `ρ`, the fields `velocity u ρ`,
`pressure p ρ`, `force ν u p f ρ` are an analytic companion of `(u, p, f)`.

Why it matters: it collects what the other files of this folder prove about the companion
fields into the one relation `AnalyticCompanion`.

Proof idea: each field of the structure is a result of this folder: the blowup
(`smoothBlowup_companion`), the force condition (`forceConditionDecay_companion`), the
analyticity and its bounds (`analyticOnNhd_velocity`, `analyticBounds_velocity` and their
analogues), and the decay and the vanishing of the corrections. -/
@[answers analytic : construction]
theorem analyticCompanion (h : CandidateProperties ν u p f K) (hρ : Admissible u p ρ) :
    AnalyticCompanion ν u p f (velocity u ρ) (pressure p ρ) (force ν u p f ρ) := by
  have hu := slabField_velocity h
  have hp := slabField_pressure h
  have hne : ∀ n, ρ n ≠ 0 := fun n ↦ (hρ.pos n).ne'
  have hfc := decaying_forceCorr hρ ν
  -- the differences of the companion fields and the original fields are the three corrections
  have hvel : (fun z ↦ velocity u ρ z - u z) = velCorr u ρ := funext fun z ↦ by
    simp [velocity]
  have hpre : (fun z ↦ pressure p ρ z - p z) = preCorr p ρ := funext fun z ↦ by
    simp [pressure]
  have hfor : (fun z ↦ force ν u p f ρ z - f z) = forceCorr ν u p ρ := funext fun z ↦ by
    simp [force]
  -- each property of the relation is a result of this folder for the companion fields
  exact
    { blowup := smoothBlowup_companion h hρ
      initial := fun x ↦ by
        have h0 : velCorr u ρ ((0 : ℝ), x) = 0 := velCorr_eq_zero u ρ (by simp)
        simp only [velocity]
        rw [h.zero_initial_velocity x, h0, add_zero]
      force_smooth :=
        (BoundedSmooth.of_hasCompactSupport h.force_smooth h.force_support.1).add
          hfc.boundedSmooth
      force_initial := fun z hz ↦ by
        have hz' : z.1 ∉ Ioo (0 : ℝ) 1 := fun hI ↦ absurd hI.1 (not_lt.2 hz)
        simp only [force]
        rw [forceCorr_eq_zero hu hρ ν hz', add_zero]
        exact h.force_support.eq_zero_of_nonpos hz z.2
      force_decay := forceConditionDecay_companion h hρ
      analytic := fun t ht ↦ ⟨analyticOnNhd_velocity hu hne ht,
        analyticOnNhd_pressure hp hne ht, analyticOnNhd_force h hρ ht⟩
      bounds := fun a b ha hb R ↦ ⟨analyticBounds_velocity hu hne ha hb R,
        analyticBounds_pressure hp hne ha hb R, analyticBounds_force h hρ ha hb R⟩
      velocity_sub := by
        rw [hvel]
        exact decaying_velCorr hρ
      pressure_sub := by
        rw [hpre]
        exact decaying_preCorr hρ
      force_sub := by
        rw [hfor]
        exact hfc
      eq_outside := fun z hz ↦ by
        refine ⟨?_, ?_, ?_⟩
        · simp only [velocity]
          rw [velCorr_eq_zero u ρ hz, add_zero]
        · simp only [pressure]
          rw [preCorr_eq_zero p ρ hz, add_zero]
        · simp only [force]
          rw [forceCorr_eq_zero hu hρ ν hz, add_zero] }

/-- Positive numbers `ε n` that are at most a third of a positive continuous function `η` on
`(0, 1)` at the times at which the wide bump `n` does not vanish. -/
private theorem exists_eps {η : ℝ → ℝ} (hη : ContinuousOn η (Ioo (0 : ℝ) 1))
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < η t) :
    ∃ ε : ℤ → ℝ, (∀ n, 0 < ε n) ∧ ∀ n t, wide n t ≠ 0 → ε n ≤ η t / 3 := by
  have key : ∀ n : ℤ, ∃ e : ℝ, 0 < e ∧ ∀ t, wide n t ≠ 0 → e ≤ η t / 3 := by
    intro n
    obtain ⟨a, b, ha, hab, hb, hz⟩ := exists_Icc_wide n
    have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
    obtain ⟨t₀, ht₀, hmin⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) (hη.mono hsub)
    refine ⟨η t₀ / 3, div_pos (hpos t₀ (hsub ht₀)) (by norm_num), fun t ht ↦ ?_⟩
    have htI : t ∈ Icc a b := by
      by_contra hnot
      exact ht (hz t hnot)
    have hle : η t₀ ≤ η t := isMinOn_iff.1 hmin t htI
    linarith
  choose ε h1 h2 using key
  exact ⟨ε, h1, h2⟩

/-- **An analytic companion as close as prescribed.** Every flow `(u, p, f, K)` with the
properties of Theorem 1.1 at a viscosity `ν` has, for every positive continuous function `η` on
`(0, 1)`, an analytic companion `(u', p', f')` such that `u' - u` and `p' - p` are small toward
the ends with the bound `η` (`SmallAtEnds`): they are at most `η t` at every point of every time
`0 < t < 1`, and for every `j` their derivatives in `(t, x)` of order at most `j`, with the
weight `(1 + ‖x‖) ^ j`, are at most `η t` at the times outside a compact interval inside
`(0, 1)` that depends on `j`. The function `η` may tend to zero at the singular time as fast as
one likes. One companion is chosen for each `η`. The forces are not compared in size, and no
bound for the derivatives at the times of the compact intervals is prescribed.

Why it matters: the companion can be taken as close to the flow as prescribed in velocity and
pressure, also toward the singular time, where `η` may tend to zero.

Proof idea: choose positive numbers `ε n` that are at most `η / 3` at the times at which the
wide bump `n` does not vanish (`exists_eps`), and admissible widths for which the corrections
of the time slab `n` and their weighted jets are at most `ε n` (`exists_admissible`). Then
`smallAtEnds_tsum_piece` bounds the sums of the corrections. -/
@[answers analytic perturbation : construction]
theorem exists_analyticCompanion (h : CandidateProperties ν u p f K) {η : ℝ → ℝ}
    (hη : ContinuousOn η (Ioo (0 : ℝ) 1)) (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < η t) :
    ∃ (u' : VelocityField) (p' : PressureField) (f' : VelocityField),
      AnalyticCompanion ν u p f u' p' f' ∧ SmallAtEnds η (fun z ↦ u' z - u z) ∧
        SmallAtEnds η fun z ↦ p' z - p z := by
  -- numbers `ε n` that are at most `η / 3` where the wide bump `n` does not vanish
  obtain ⟨ε, hε, hεη⟩ := exists_eps hη hpos
  -- thresholds for the widths; the thresholds themselves are taken as the widths
  obtain ⟨ρ, hρ0, hall⟩ := exists_admissible (slabField_velocity h) (slabField_pressure h) hε
  obtain ⟨hρ, hle⟩ := hall ρ fun n ↦ ⟨hρ0 n, le_rfl⟩
  have hvel : (fun z ↦ velocity u ρ z - u z) = fun z ↦ ∑' n, piece u n (ρ n) z :=
    funext fun z ↦ by simp [velocity, velCorr]
  have hpre : (fun z ↦ pressure p ρ z - p z) = fun z ↦ ∑' n, piece p n (ρ n) z :=
    funext fun z ↦ by simp [pressure, preCorr]
  -- the companion fields for these widths; it remains to bound the two sums of corrections
  refine ⟨velocity u ρ, pressure p ρ, force ν u p f ρ, analyticCompanion h hρ, ?_, ?_⟩
  · rw [hvel]
    exact smallAtEnds_tsum_piece hρ.vel.contDiff (fun n k hk N hN z ↦ (hle n k hk N hN z).1) hεη
  · rw [hpre]
    exact smallAtEnds_tsum_piece hρ.pre.contDiff (fun n k hk N hN z ↦ (hle n k hk N hN z).2) hεη

/-- **The velocity of the companion flow is the only one before time one.** Let `ν > 0`, let
`(u, p, f, K)` have the properties of Theorem 1.1 at viscosity `ν` and let `(u', p', f')` be an
analytic companion of it. Let `T ≤ 1` and let `(v, q)` be smooth on `[0, T) × ℝ³`, with `v`
divergence free and of uniformly bounded energy on `[0, T)`, such that the equations at
viscosity `ν` with the force `f'` hold for `0 < t < T` and `v = 0` at time zero. Then `v = u'`
on `[0, T) × ℝ³`. So every such solution with `T = 1` has unbounded speed near time one. The
pressures are not compared.

Why it matters: among the smooth solutions of uniformly bounded energy from rest, the force
`f'` determines the velocity before time one.

Proof idea: `velocity_eq_of_smoothBlowup`, with the bound for the spatial gradient of `u'`
before time one from `exists_gradient_bound_of_sub`; the correction `u' - u` is smooth with
bounded derivatives. -/
@[answers analytic force : all]
theorem AnalyticCompanion.velocity_eq (hν : 0 < ν) (h : CandidateProperties ν u p f K)
    (hc : AnalyticCompanion ν u p f u' p' f') {T : ℝ} (hT : T ≤ 1) {v : VelocityField}
    {q : PressureField} (hv : ContDiffOn ℝ ∞ v (Ico (0 : ℝ) T ×ˢ (univ : Set Space)))
    (hq : ContDiffOn ℝ ∞ q (Ico (0 : ℝ) T ×ˢ (univ : Set Space)))
    (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, spatialDivergence v t x = 0)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, navierStokesResidual ν v q t x = f' (t, x))
    (hev : UniformFiniteEnergy (Ico (0 : ℝ) T) v) (hzero : ∀ x : Space, v (0, x) = 0) :
    ∀ t ∈ Ico (0 : ℝ) T, ∀ x : Space, v (t, x) = u' (t, x) :=
  velocity_eq_of_smoothBlowup hν hc.blowup
    (fun _ hS ↦ exists_gradient_bound_of_sub h hc.velocity_sub.boundedSmooth hS.1 hS.2) hT hv hq
    hdv hNS hev fun x ↦ (hzero x).trans (hc.initial x).symm

/-- **No global solution for the force of an analytic companion.** For `ν > 0`, a flow with the
properties of Theorem 1.1 at viscosity `ν` and an analytic companion `(u', p', f')` of it: the
equations with the force `f'` have no global smooth solution of uniformly bounded energy from
rest. No support of the companion velocity is used, so this is not a case of
`NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`.

Why it matters: it is the second half of Theorem 1.1 for the fields of the companion, which
are not asked to have compact support.

Proof idea: `no_global_solution_of_boundedSmooth_sub`. A global solution would agree with `u'`
before time one and be continuous up to time one, and `u'` has no such extension. -/
@[answers analytic force : all]
theorem AnalyticCompanion.no_global_solution (hν : 0 < ν) (h : CandidateProperties ν u p f K)
    (hc : AnalyticCompanion ν u p f u' p' f') : ¬ Nonempty (GlobalFiniteEnergySolution ν f') :=
  no_global_solution_of_boundedSmooth_sub hν h hc.blowup hc.initial hc.velocity_sub.boundedSmooth

/-! ## The two classes are disjoint, and the Clay statement -/

/-- **No fields have both the properties of Theorem 1.1 and the properties `AnalyticBlowup`.**
The velocity of a flow of Theorem 1.1 has compact support in space and is not zero at some time
`0 < t < 1`; a real-analytic function on `ℝ³` with compact support vanishes. So the velocity of a
flow of Theorem 1.1 is not real-analytic on `ℝ³` at some time before time one.

Why it matters: the fields of `breakdown_analytic` are never fields of Theorem 1.1, so the
compact supports have to be given up.

Proof idea: at a time `0 < t < 1` at which the speed exceeds one somewhere, the slice of the
velocity has compact support, and `eq_zero_of_analyticOnNhd_of_hasCompactSupport` would make
it zero. -/
@[answers analytic : all]
theorem not_analyticBlowup_of_candidate (h : CandidateProperties ν u p f K) :
    ¬ AnalyticBlowup ν u p f := by
  intro hb
  obtain ⟨t, x, ht, -, hlarge⟩ := h.speed_unbounded 1 one_pos 1 one_pos
  have hs : HasCompactSupport fun y : Space ↦ u (t, y) :=
    h.support_compact.of_isClosed_subset (isClosed_tsupport _)
      (h.velocity_support t ⟨ht.1.le, ht.2⟩)
  have h0 := eq_zero_of_analyticOnNhd_of_hasCompactSupport (hb.analytic t ht).1 hs x
  rw [h0, norm_zero] at hlarge
  exact absurd hlarge (by norm_num)

/-- **From the library's solutions to the solutions of the Clay statement.** If the equations at
viscosity `ν` with the force `f` have no global smooth solution of uniformly bounded energy from
rest (`GlobalFiniteEnergySolution ν f` is empty), then the zero datum and the force `f`, with the
space variable first, have no solution in the sense of statement (C) of the Clay problem
(`NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessRn`). This holds for every force and
every `ν`. It does not say that the force satisfies the force condition of that statement.

Why it matters: it carries the nonexistence statement of this library to the solutions of the
Clay statement, for every force.

Proof idea: a solution in the sense of the Clay statement is translated into a
`GlobalFiniteEnergySolution` by `globalSolutionOfComparator`. -/
@[answers analytic : all]
theorem not_existenceAndSmoothnessRn (h : ¬ Nonempty (GlobalFiniteEnergySolution ν f)) :
    ¬ ∃ v q, NavierStokesExistenceAndSmoothnessRn ν (fun _ ↦ 0) (toComparator f) v q :=
  fun ⟨_, _, hv⟩ ↦ h ⟨globalSolutionOfComparator hv⟩

/-- **The three clauses of statement (C) for an analytic blowup.** Let `(u, p, f)` have the
properties `AnalyticBlowup ν` and let the equations with the force `f` have no global smooth
solution of uniformly bounded energy from rest. Then the zero datum satisfies the condition on
the initial velocity of the Clay statement, the force `f`, with the space variable first,
satisfies its force condition, and these data have no solution in its sense: the three clauses
of `NavierStokes.Comparator.navier_stokes_breakdown_R3`, for the force of a flow that blows up
at time one and is real-analytic in space before it. A remark that is not a theorem of this
file: without the flow, a statement of that form would also be met by a later time shift of the
force of Theorem 1.1, which is zero on `(0, 1)`.

Why it matters: it states the zero datum and a force that is real-analytic in space before the
singular time in the form of statement (C), for the flow that blows up at time one.
Proof idea: the zero datum satisfies its condition (`zero_initial_condition_decay`), the force
condition is a field of `AnalyticBlowup`, and `not_existenceAndSmoothnessRn` gives the third
clause. -/
@[answers analytic : all]
theorem AnalyticBlowup.breakdown_R3 (hb : AnalyticBlowup ν u p f)
    (hno : ¬ Nonempty (GlobalFiniteEnergySolution ν f)) :
    NavierStokes.Comparator.InitialVelocityConditionDecay (fun _ : Space ↦ (0 : Space)) ∧
      ForceConditionDecay (toComparator f) ∧
      ¬ ∃ v q, NavierStokesExistenceAndSmoothnessRn ν (fun _ ↦ 0) (toComparator f) v q :=
  ⟨NavierStokes.ComparatorBridge.zero_initial_condition_decay, hb.force_decay,
    not_existenceAndSmoothnessRn hno⟩

/-! ## Companions of a flow with a singular origin and an axisymmetric core -/

/-- **The companion of a flow with a singular origin has a singular origin.** For fields
`(u, p, f)` with `NavierStokesR3.RefinedProperties` (the velocity at the origin is
`j (1 - t)^(-(1/2 + h)) e_z` for `t` close to `1`) and an analytic companion `(u', p', f')` of
them, `√(1 - t) ‖u' (t, 0)‖` tends to infinity as `t ↑ 1`: the correction `u' - u` is bounded.

Why it matters: the velocity of the companion is unbounded at the origin as `t ↑ 1`, faster
than the self-similar rate.

Proof idea: with a bound `C₀` for the correction, `√(1 - t) ‖u' (t, 0)‖` is at least
`√(1 - t) ‖u (t, 0)‖ - |C₀|` for `0 < t < 1`, and the latter tends to infinity
(`RefinedProperties.typeII`). -/
@[answers analytic : family]
theorem AnalyticCompanion.typeII (hr : NavierStokesR3.RefinedProperties u p f)
    (hc : AnalyticCompanion ν u p f u' p' f') :
    Tendsto (fun t : ℝ ↦ Real.sqrt (1 - t) * ‖u' (t, 0)‖) (𝓝[<] 1) atTop := by
  -- `C₀` bounds the correction `u' - u` on space-time
  obtain ⟨C₀, hC₀⟩ := hc.velocity_sub.boundedSmooth.exists_norm_le
  -- it suffices that `√(1 - t) ‖u (t, 0)‖ - |C₀|` is a lower bound for `0 < t < 1`
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-|C₀|) hr.typeII)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)]
    with t ht1 ht0
  have h0 : 0 ≤ Real.sqrt (1 - t) := Real.sqrt_nonneg _
  have h1 : Real.sqrt (1 - t) ≤ 1 := Real.sqrt_le_one.2 (by linarith [mem_Ioi.1 ht0])
  -- the triangle inequality at the origin
  have h2 : ‖u (t, 0)‖ ≤ ‖u' (t, 0)‖ + C₀ := by
    have h3 : ‖u' (t, 0) - u (t, 0)‖ ≤ C₀ := hC₀ (t, 0)
    have h4 : ‖u' (t, 0) - (u' (t, 0) - u (t, 0))‖ ≤ ‖u' (t, 0)‖ + ‖u' (t, 0) - u (t, 0)‖ :=
      norm_sub_le _ _
    rw [sub_sub_cancel] at h4
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 h0
  have h6 := mul_le_mul_of_nonneg_left (le_abs_self C₀) h0
  have h7 := mul_le_of_le_one_left (abs_nonneg C₀) h1
  change Real.sqrt (1 - t) * ‖u (t, 0)‖ + -|C₀| ≤ Real.sqrt (1 - t) * ‖u' (t, 0)‖
  linarith

/-- **The companion force is as flat at the singular time as the original force.** For an
analytic companion `(u', p', f')` of `(u, p, f)`: if `f` is flat at a point `(1, x₀)`, that is, all
its derivatives in `(t, x)` vanish there, then so is `f'`. The correction `f' - f` is smooth and
vanishes at the times `t > 1`. So `f'` is real-analytic at `(1, x₀)` as a function of `(t, x)` only
if it vanishes on a neighbourhood of this point
(`NavierStokes.FlatAt.eventuallyEq_zero_of_analyticAt`).

Why it matters: the flatness of the force at the singular point, a property of the flow of
`NavierStokesR3.breakdown_refined`, passes to every companion.

Proof idea: `f'` and `f` are smooth and agree on the open set of the times `t > 1`, and the
point `(1, x₀)` is in the closure of that set (`flatAt_of_eqOn_of_mem_closure`). -/
@[answers analytic : all]
theorem AnalyticCompanion.flatAt_force (hc : AnalyticCompanion ν u p f u' p' f') {x₀ : Space}
    (hflat : NavierStokes.FlatAt f ((1 : ℝ), x₀)) : NavierStokes.FlatAt f' ((1 : ℝ), x₀) := by
  have hg : ContDiff ℝ ∞ fun z ↦ f' z - f z := hc.force_sub.boundedSmooth.contDiff
  -- the force `f` is smooth: it is `f'` minus the smooth correction
  have hf : ContDiff ℝ ∞ f := by
    have h := hc.force_smooth.contDiff.sub hg
    have heq : (fun z ↦ f' z - (f' z - f z)) = f := funext fun z ↦ sub_sub_cancel _ _
    rwa [heq] at h
  have hset : {z : SpaceTime | 1 < z.1} = Ioi (1 : ℝ) ×ˢ (univ : Set Space) := by
    ext z
    simp
  -- the point `(1, x₀)` is in the closure of the set of the times `t > 1`
  have hcl : ((1 : ℝ), x₀) ∈ closure {z : SpaceTime | 1 < z.1} := by
    rw [hset, closure_prod_eq, closure_Ioi, closure_univ]
    exact ⟨self_mem_Ici, mem_univ _⟩
  -- on that open set `f'` and `f` agree, so flatness passes from `f` to `f'`
  exact flatAt_of_eqOn_of_mem_closure hf hc.force_smooth.contDiff
    (isOpen_lt continuous_const continuous_fst)
    (fun z hz ↦ (hc.eq_outside z fun hI ↦ absurd hI.2 (not_lt.2 (le_of_lt hz))).2.2) hcl hflat

/-- A velocity within `e` of a velocity that commutes with the rotation `frame θ` at the point
`x` commutes with that rotation at `x` up to `2 e`. -/
private theorem norm_frame_sub_le {t : ℝ} {x : Space} {θ e : ℝ}
    (hcore : u (t, frame θ x) = frame θ (u (t, x)))
    (hclose : ∀ y : Space, ‖u' (t, y) - u (t, y)‖ ≤ e) :
    ‖u' (t, frame θ x) - frame θ (u' (t, x))‖ ≤ 2 * e := by
  have h3 : ‖frame θ (u (t, x)) - frame θ (u' (t, x))‖ = ‖u' (t, x) - u (t, x)‖ := by
    rw [← map_sub, AxisymmetricCore.norm_frame, norm_sub_rev]
  have h4 : u' (t, frame θ x) - frame θ (u' (t, x)) =
      (u' (t, frame θ x) - u (t, frame θ x)) + (frame θ (u (t, x)) - frame θ (u' (t, x))) := by
    rw [hcore]
    abel
  rw [h4]
  calc ‖(u' (t, frame θ x) - u (t, frame θ x)) + (frame θ (u (t, x)) - frame θ (u' (t, x)))‖
      ≤ ‖u' (t, frame θ x) - u (t, frame θ x)‖ +
          ‖frame θ (u (t, x)) - frame θ (u' (t, x))‖ := norm_add_le _ _
    _ ≤ e + e := add_le_add (hclose _) (h3 ▸ hclose x)
    _ = 2 * e := by ring

/-- **A velocity close to a velocity with an axisymmetric core.** For fields `(u, p, f)` with
`NavierStokesR3.RefinedProperties` there are `c > 0` and `T < 1` such that every velocity `u'`
with `‖u' (t, x) - u (t, x)‖ ≤ e t` for `0 < t < 1` and all `x` commutes, for `T < t < 1`, with the
rotations about the vertical axis on the ball `‖x‖ < c √(1 - t)` up to an error of norm at most
`2 e t`. The numbers `c` and `T` depend on `u` only.

Why it matters: closeness of the velocities at every point passes the axisymmetry of the core
on to the nearby velocity, up to twice the distance; this is an upper bound for the defect.

Proof idea: `c` and `T` are those of the exactly axisymmetric core of `u`
(`RefinedProperties.core`). At a point of the core the rotations preserve the norm, and the
triangle inequality gives the bound. -/
@[answers analytic : family]
theorem exists_core_of_refined (hr : NavierStokesR3.RefinedProperties u p f) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, T < 1 ∧ ∀ (u' : VelocityField) (e : ℝ → ℝ),
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space, ‖u' (t, x) - u (t, x)‖ ≤ e t) →
      ∀ t : ℝ, T < t → t < 1 → ∀ x : Space, ‖x‖ < c * Real.sqrt (1 - t) → ∀ θ : ℝ,
        ‖u' (t, frame θ x) - frame θ (u' (t, x))‖ ≤ 2 * e t := by
  obtain ⟨c, hc0, T, hT, hcore⟩ := hr.core
  refine ⟨c, hc0, max T 0, max_lt hT one_pos, fun u' e he t ht ht1 x hx θ ↦ ?_⟩
  have ht0 : t ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_right T 0).trans_lt ht, ht1⟩
  exact norm_frame_sub_le (hcore t ((le_max_left T 0).trans_lt ht) ht1 x hx θ)
    fun y ↦ he t ht0 y

/-! ## The theorems for every positive viscosity -/

/-- **The flow of Theorem 1.1 and its analytic companions.** For every viscosity `ν > 0` there
are fields `(u, p, f, K)` with the properties of Theorem 1.1, without a global smooth solution
of uniformly bounded energy from rest for `f`, and with `NavierStokesR3.RefinedProperties` (an
exactly axisymmetric core, and the velocity `j (1 - t)^(-(1/2 + h)) e_z` at the origin for `t`
close to `1`), such that for every positive continuous function `η` on `(0, 1)` there is an
analytic companion `(u', p', f')` of `(u, p, f)` (`AnalyticCompanion`: the properties
`AnalyticBlowup ν`, and differences that are decaying fields and vanish at the times outside
`(0, 1)`) with

* `u' - u` and `p' - p` below `η` toward the ends (`SmallAtEnds`): at most `η t` at every point
  of every time `0 < t < 1`, and for each order so in the weighted derivatives up to that order
  at the times close enough to the ends of the time interval;
* no global smooth solution of uniformly bounded energy from rest for the force `f'`.

One companion is chosen for each `η`. The fields `(u, p, f)` do not depend on `η`.

Why it matters: it records the relation to Theorem 1.1 that the existential statements drop.
The analytic velocity and pressure are within `η` of those of one flow of Theorem 1.1, and
that flow does not depend on `η`.

Proof idea: the flow is the one of `NavierStokesR3.breakdown_refined`.
`exists_analyticCompanion` gives a companion for each `η`, and
`AnalyticCompanion.no_global_solution` excludes a global solution for its force. -/
@[answers analytic : construction]
theorem breakdown_companion (ν : ℝ) (hν : 0 < ν) :
    ∃ (u : VelocityField) (p : PressureField) (f : VelocityField) (K : Set Space),
      CandidateProperties ν u p f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      NavierStokesR3.RefinedProperties u p f ∧
      ∀ η : ℝ → ℝ, ContinuousOn η (Ioo (0 : ℝ) 1) → (∀ t ∈ Ioo (0 : ℝ) 1, 0 < η t) →
        ∃ (u' : VelocityField) (p' : PressureField) (f' : VelocityField),
          AnalyticCompanion ν u p f u' p' f' ∧ SmallAtEnds η (fun z ↦ u' z - u z) ∧
          SmallAtEnds η (fun z ↦ p' z - p z) ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f') := by
  obtain ⟨u, p, f, K, hc, hno, hr⟩ := NavierStokesR3.breakdown_refined ν hν
  refine ⟨u, p, f, K, hc, hno, hr, fun η hη hpos ↦ ?_⟩
  obtain ⟨u', p', f', hcomp, h1, h2⟩ := exists_analyticCompanion hc hη hpos
  exact ⟨u', p', f', hcomp, h1, h2, hcomp.no_global_solution hν hc⟩

/-- **A forced blowup without compact supports whose force is real-analytic in space before the
singular time, with a singular origin and a core that is axisymmetric up to a prescribed
error.** For every viscosity `ν > 0` there are `c > 0` and `T < 1` such that for every positive
continuous function `η` on `(0, 1)` there are a velocity `u`, a pressure `p` and a force `f` with
the properties `AnalyticBlowup ν` (a smooth flow of bounded energy from rest that blows up at
time one; a force that is smooth with bounded derivatives, satisfies the force condition of the
Clay statement, and is real-analytic in space at every time `0 < t < 1`, with bounds
`M k! r^(-k)` for its derivatives in space that are uniform for `a ≤ t ≤ b` and `‖x‖ ≤ R`, for
all `0 < a`, `b < 1` and `R`) such that

* the equations with the force `f` have no global smooth solution of uniformly bounded energy
  from rest;
* `√(1 - t) ‖u (t, 0)‖` tends to infinity as `t ↑ 1`;
* the force is flat at the point `(1, 0)`: all its derivatives in `(t, x)` vanish there;
* for `T < t < 1` the velocity commutes with the rotations about the vertical axis on the ball
  `‖x‖ < c √(1 - t)` up to an error of norm at most `η t`.

The numbers `c` and `T` do not depend on `η`; one flow is chosen for each `η`. The statement is
existential: the fields are the companions of `breakdown_companion`, and the statement does
not record this relation. The fields do not have the properties of Theorem 1.1
(`not_analyticBlowup_of_candidate`). The last clause is an upper bound for the values of the
velocity. That the error is not zero is not proved.

Why it matters: the analytic fields keep three properties of the flow of
`NavierStokesR3.breakdown_refined` near the point `(1, 0)`: a velocity that is unbounded at
the origin faster than the self-similar rate, a force that is flat there, and a core that is
axisymmetric, here up to the prescribed error. The
module docstring compares them with the hypotheses of the theorem of Constantin, Ignatova and
Vicol and says what is not proved.

Proof idea: take the base flow of `breakdown_companion` and its companion for `η / 2`. Then
apply `AnalyticCompanion.typeII`, `AnalyticCompanion.flatAt_force` and
`exists_core_of_refined`, which turns the distance `η / 2` into the error `η`. -/
@[answers analytic : construction]
theorem breakdown_analytic_core (ν : ℝ) (hν : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, T < 1 ∧ ∀ η : ℝ → ℝ, ContinuousOn η (Ioo (0 : ℝ) 1) →
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < η t) →
      ∃ (u : VelocityField) (p : PressureField) (f : VelocityField),
        AnalyticBlowup ν u p f ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
        Tendsto (fun t : ℝ ↦ Real.sqrt (1 - t) * ‖u (t, 0)‖) (𝓝[<] 1) atTop ∧
        NavierStokes.FlatAt f ((1 : ℝ), (0 : Space)) ∧
        ∀ t : ℝ, T < t → t < 1 → ∀ x : Space, ‖x‖ < c * Real.sqrt (1 - t) → ∀ θ : ℝ,
          ‖u (t, frame θ x) - frame θ (u (t, x))‖ ≤ η t := by
  -- the base flow with its companions; `c` and `T` come from the core of the base flow
  obtain ⟨u, p, f, K, -, -, hr, hall⟩ := breakdown_companion ν hν
  obtain ⟨c, hc0, T, hT, hcore⟩ := exists_core_of_refined hr
  refine ⟨c, hc0, T, hT, fun η hη hpos ↦ ?_⟩
  -- the companion whose velocity is within `η / 2` of the base flow
  obtain ⟨u', p', f', hcomp, hclose, -, hno⟩ :=
    hall (fun t ↦ η t / 2) (hη.div_const 2) fun t ht ↦ half_pos (hpos t ht)
  refine ⟨u', p', f', hcomp.toAnalyticBlowup, hno, hcomp.typeII hr,
    hcomp.flatAt_force hr.force_flat, fun t ht ht1 x hx θ ↦ ?_⟩
  have h : ‖u' (t, frame θ x) - frame θ (u' (t, x))‖ ≤ 2 * (η t / 2) :=
    hcore u' (fun t ↦ η t / 2) hclose.1 t ht ht1 x hx θ
  linarith

/-- **A forced blowup without compact supports whose force is real-analytic in space before the
singular time.** For every viscosity `ν > 0` there are a velocity `u`, a pressure `p` and a force
`f` with the properties `AnalyticBlowup ν`: `(u, p)` is a smooth flow of bounded energy on
`[0, 1)` with the force `f`, from rest, whose speed is bounded on `[0, T'] × ℝ³` for every
`T' < 1` and unbounded near time one in a ball; `f` is smooth on space-time with bounded
derivatives, vanishes at the times `t ≤ 0` and satisfies the force condition of the Clay
statement; at every time `0 < t < 1` the functions `u (t, ·)`, `p (t, ·)`, `f (t, ·)` are
real-analytic on `ℝ³`, with bounds `M k! r^(-k)` for their derivatives in space that are uniform
for `a ≤ t ≤ b` and `‖x‖ ≤ R`, for all `0 < a`, `b < 1` and `R`. The equations with the force `f`
have no global smooth solution of uniformly bounded energy from rest. By
`AnalyticBlowup.breakdown_R3` the zero datum and the force `f` satisfy the three clauses of
statement (C) of the Clay problem. The fields do not have the properties of Theorem 1.1
(`not_analyticBlowup_of_candidate`).

Why it matters: it is the positive part of the answer to the question whether the force of the
blowup can be real-analytic: in the space variable, at every time before the singular time,
for fields that are not asked to have compact support.

Proof idea: the case `η = 1` of `breakdown_analytic_core`, without the further properties. -/
@[answers analytic : construction]
theorem breakdown_analytic (ν : ℝ) (hν : 0 < ν) :
    ∃ (u : VelocityField) (p : PressureField) (f : VelocityField),
      AnalyticBlowup ν u p f ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) := by
  obtain ⟨_, -, _, -, h⟩ := breakdown_analytic_core ν hν
  obtain ⟨u, p, f, hb, hno, -⟩ := h (fun _ ↦ 1) continuousOn_const fun _ _ ↦ one_pos
  exact ⟨u, p, f, hb, hno⟩

end NavierStokes.AnalyticForce
