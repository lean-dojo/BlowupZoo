/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Euler.Comparator.Solution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Order.Filter.ENNReal
import Mathlib.Tactic.Module
import Questions.NavierStokes

/-!
# Euler equations with linear damping: a dissipation of order zero

## Motivation

Question `unforced` (from Hou's second question): what must be given up to get a blowup without
a force? This module replaces the viscosity by a damping and asks: does a dissipation of order
zero prevent the breakdown of an unforced flow? The thought experiments are `relax`, with the
option of a damping of order zero in place of the viscosity, and `hypo`, on the order of the
dissipation.

The viscous term `-ν Δu` of the Navier-Stokes equations is a dissipation of order two. This
module treats a dissipation of order zero, the linear damping `κ w` (Rayleigh friction), on
`ℝ³` and without force:

`∂ₜ w + (w · ∇) w + κ w = -∇q`, `div w = 0`.

The term `κ w` is a damping for `κ > 0` and an amplification for `κ < 0`; the statements below
hold for every real `κ`. The answer is that a dissipation of order zero does not prevent the
breakdown: for the positive multiples `c u₀` of the datum `u₀` of the unforced Euler blowup of
level 6, with Euler lifespan `T*`, a solution in the Sobolev class of that level exists on
`[0, ∞)` exactly when the damping rate is at least `c / T*`.

## The idea

A damped flow is an Euler flow read on a slower clock, with a decaying amplitude. If `(v, p)`
solves the Euler equations, then the velocity `e^{-κ t} v(x, τ(t))` with the clock
`τ(t) = (1 - e^{-κ t}) / κ` solves the damped equations from the same initial velocity, and
every damped flow arises in this way. For `κ > 0` the clock `τ` stays below `1 / κ`. So an Euler
flow that breaks down at the time `T*` gives a damped flow that breaks down at a finite time if
`κ T* < 1`, and a damped flow for all time if `κ T* ≥ 1`. Multiplying the datum by `c > 0`
makes the Euler flow run `c` times faster, so for the datum `c u₀` the condition is `κ T* < c`.
A norm that is homogeneous of degree one, such as the `C¹` norm or the supremum of the
vorticity, is multiplied by the amplitude, and its time integral is carried over by the change
of variables `ds = e^{-κ t} dt`.

In formulas, the damped fields of an Euler solution `(v, p)` are
`w(x, t) = e^{-κ t} v(x, τ(t))` and `q(x, t) = e^{-2 κ t} p(x, τ(t))`, and conversely
`v(x, s) = e^{κ t(s)} w(x, t(s))` with `t(s) = -log (1 - κ s) / κ`, for `κ s < 1` (for `κ = 0`:
`τ(t) = t` and `t(s) = s`). This relation between the two systems is in the literature
(D. Chae, see the references); it is not a new remark. The module proves both directions in the
all-order Sobolev class of the unforced Euler blowup theorems of this repository, together with
the amplitude scaling `c v(x, c s)`, and transports the statements of those theorems.

The result is stated for every Euler singularity `(u₀, T*, v, p)` (`EulerSingularity`): an
initial velocity `u₀`, a time `T* > 0` and an Euler solution `(v, p)` in the class on `[0, T*)`
whose energy is the energy of `u₀`, such that solutions in the class exist on `[0, T]`, `T > 0`,
exactly for `T < T*`, the `C¹` norm of `v` is bounded on `[0, T']`, `T' < T*`, with infinite
upper limit at `T*`, the time integral of the supremum norm of the vorticity (the quantity of
the Beale-Kato-Majda criterion) is finite over `[0, T')` and infinite over `[0, T*)`, and the
supremum norm of the gradient is bounded on `[0, T']` with infinite upper limit at `T*`. This
repository has one, with a smooth, divergence-free, compactly supported, nonzero `u₀` and
`T* ≤ 1` (`exists_eulerSingularity`). For every Euler singularity, every factor `c > 0` and
every real `κ`, with the fields `w = e^{-κ t} c v(x, c τ(t))` and
`q = e^{-2 κ t} c² p(x, c τ(t))`:

* for `T > 0` the equations with damping `κ` have a solution in the class on `[0, T]` from the
  datum `c u₀` exactly when `c τ(T) < T*`;
* if `κ T* < c`, with `T_κ = -log (1 - κ T* / c) / κ` (`T_0 = T* / c`): solutions on `[0, T]`
  exist exactly for `T < T_κ`, none exists on `[0, ∞)`, `(w, q)` is a solution on `[0, T_κ)`,
  and `w` has at `T_κ` the four properties that `v` has at `T*` for the `C¹` norm and the
  vorticity integral, and the two for the gradient;
* if `κ T* > c`, `(w, q)` is a solution on `[0, ∞)` with bounded `C¹` norm and finite vorticity
  integral;
* if `κ T* = c`, `(w, q)` is a solution on `[0, ∞)` whose vorticity integral over `[0, ∞)` is
  infinite;
* the energy of `w` at a time `t ≥ 0` with `c τ(t) < T*` is `e^{-2 κ t}` times the energy of
  the datum `c u₀`.

So a solution in the class from `c u₀` exists on `[0, ∞)` exactly when `κ T* ≥ c`
(`EulerSingularity.damped_blowup`, `damped_global`). For the Euler singularity of this
repository these statements are collected in `exists_dampedEuler_family`: one initial velocity
`u₀`, all factors `c > 0`, all real `κ`.

All of this is a change of variables applied to the Euler theorems and is elementary once the
definitions are in place. The conclusions are those of the Euler theorems for the Sobolev class:
existence in the class, the `C¹` norm, the gradient and the vorticity integral. No statement is
made about the supremum of the velocity alone.

## Main results

* **definition** `Euler.eulerTime κ t`: the Euler time `τ(t) = (1 - e^{-κ t}) / κ`, and `t` for
  `κ = 0`. `Euler.dampedTime κ s`: the damped time `t(s) = -log (1 - κ s) / κ`, and `s` for
  `κ = 0`.
* **definition** `Euler.DampedEulerSobolevOn κ I u₀ w q`: the class
  `EulerSobolevExistenceAndSmoothnessR3On` with the equation `W + (w · ∇) w + κ w = -∇q`, where
  `W` is the strong `L²` time derivative of the velocity.
* **definition** `Euler.dampedVelocity κ c v`, `Euler.dampedPressure κ c p`: the fields
  `e^{-κ t} c v(x, c τ(t))` and `e^{-2 κ t} c² p(x, c τ(t))`.
* **definition** `Euler.gradientNorm v`: the supremum norm of the gradient of a field.
* **definition** `Euler.NormBlowupAt N v T`: `N` of the time slices of `v` is bounded on
  `[0, T']` for `0 < T' < T` and has infinite upper limit as `t ↑ T`.
* **definition** `Euler.SingularAt v T`: the four statements of the Euler theorem about its
  solution at the singular time: `NormBlowupAt` for the `C¹` norm, a finite vorticity integral
  over `[0, T')` for `0 < T' < T` and an infinite one over `[0, T)`.
* **definition** `Euler.TimeChange θ τ a S T`: the hypotheses on a change of time `θ` with
  amplitude `a` and inverse `τ` between `[0, T)` and `[0, S)` under which these statements are
  transported.
* **definition** `Euler.EulerSingularity u₀ T* v p`: the statements of the two Euler theorems
  of this repository, except the last clause of the first one, about one datum and one
  solution, with the conservation of energy in place of the energy bound.
* **all** `Euler.dampedEulerSobolevOn_zero`: for `κ = 0` the class is the Euler class.
* **all** `Euler.DampedEulerSobolevOn.timeChange`: for every solution `(w, q)` with damping `κ`
  on `I` and all functions `θ`, `a` of time, continuous on `J`, with `θ(0) = 0`, `θ(J) ⊆ I`,
  `θ` mapping interior times of `J` to interior times of `I`, and `θ' = a`, `a' = κ a² - μ a`
  at interior times of `J`, the fields `a(s) w(x, θ(s))`, `a(s)² q(x, θ(s))` solve the
  equations with damping `μ` on `J`, from the datum `a(0) u₀`.
* **all** `Euler.DampedEulerSobolevOn.toEuler`, `Euler.DampedEulerSobolevOn.ofEuler`: the two
  directions of the time change between damped and Euler solutions, for every real `κ` and all
  time sets.
* **all** `Euler.DampedEulerSobolevOn.scale`,
  `Euler.EulerSobolevExistenceAndSmoothnessR3On.scale`: the amplitude scaling `c w(x, c s)`,
  `c² q(x, c s)` maps damping `κ` and datum `u₀` to damping `c κ` and datum `c u₀`, for
  `c ≠ 0`.
* **all** `Euler.EulerSobolevExistenceAndSmoothnessR3On.damped`: for every Euler solution on
  `I`, every `c ≠ 0`, every real `κ` and every time set `J` with `c τ(J) ⊆ I`, the fields
  `dampedVelocity κ c v`, `dampedPressure κ c p` solve the damped equations on `J` from `c u₀`.
* **general lemma** `Euler.NormBlowupAt.timeChange`, `Euler.SingularAt.timeChange`: for every `N`
  that is absolutely homogeneous of degree one, the blowup of `N` at `S` for a field `v` gives the
  blowup at `T` for `a(t) v(x, θ(t))`, for every `TimeChange`; the same for `SingularAt`.
  `Euler.lintegral_smul_comp`: the time integrals of `N` for the two fields over corresponding
  sets of times are equal. `Euler.TimeChange.scale`, `Euler.TimeChange.damped`: the two changes
  of time used.
* **all** `Euler.exists_dampedEuler_iff_exists_euler`: for every datum, every real `κ` and
  every `T`, a damped solution exists on `[0, T]` exactly when an Euler solution exists on
  `[0, τ(T)]`. `Euler.exists_dampedEuler_smul_iff_lt`: the criterion `c τ(T) < T*` for every
  datum with an Euler lifespan `T*`, every `c > 0` and every `T > 0`.
* **construction** `Euler.exists_eulerSingularity`: the Euler singularity of this repository:
  a smooth, divergence-free, compactly supported, nonzero `u₀`, a time `T* ≤ 1` and a solution
  `(v, p)` with `EulerSingularity u₀ T* v p`.
* **all** `Euler.EulerSingularity.damped_blowup`, `Euler.EulerSingularity.damped_global`,
  `Euler.EulerSingularity.energy_damped`: the statements of the list above, for every Euler
  singularity, every `c > 0` and every real `κ`.
* **family** `Euler.exists_dampedEuler_family`: there is an initial velocity `u₀` (the witness is
  the datum of the Euler blowup of level 6) with these statements for all `c u₀`, `c > 0`, and
  every real `κ`: in the Sobolev class of that level the lifespan is finite exactly when `κ T* < c`,
  a solution on `[0, ∞)` exists otherwise, and the energy is `e^{-2 κ t}` times that of the datum.

## Relations

* Uses the unforced Euler blowup of level 6 (`Euler/Comparator`): the class
  `Euler.EulerSobolevExistenceAndSmoothnessR3On` and the lemmas from which
  `Euler.exists_compact_smooth_euler_singularity` and
  `Euler.exists_compact_smooth_euler_gradient_blowup` are assembled.
  `exists_eulerSingularity` is the joint form of these two theorems for one solution, except
  the last clause of the first one, with the conservation of energy in place of the energy
  bound.
* Inside the module: `DampedEulerSobolevOn.toEuler`, `DampedEulerSobolevOn.ofEuler` and
  `DampedEulerSobolevOn.scale` are instances of `DampedEulerSobolevOn.timeChange`, and
  `EulerSobolevExistenceAndSmoothnessR3On.damped` composes the scaling with `ofEuler`.
  `SingularAt.timeChange` uses `NormBlowupAt.timeChange` and `lintegral_smul_comp`.
  `EulerSingularity.damped_blowup` and `EulerSingularity.damped_global` put these together for
  every Euler singularity. `exists_dampedEuler_family` is their corollary, with
  `EulerSingularity.energy_damped`, for the Euler singularity of `exists_eulerSingularity`.
* The relation between the damped and the undamped equations is that of the survey of Chae
  (see the references), for a constant rate.
* Used later: `NavierStokes.Hypo.Flow.damped` of `NavierStokes.Hypo.Damped` is the damped flow
  in the class of `NavierStokes.Hypo.Flow`. It is built with the clocks `Euler.eulerTime` and
  `Euler.dampedTime` and their lemmas (`Euler.hasDerivAt_eulerTime`,
  `Euler.strictMono_eulerTime`, `Euler.eulerTime_dampedTime`, `Euler.eulerTime_lt_iff`,
  `Euler.dampedTime_pos`). The theorems of this module on the class `DampedEulerSobolevOn`
  are not used there.
* The tag `answers` on `exists_dampedEuler_family` names the question `unforced` of
  `Questions.NavierStokes`.

## What stays open

The change of time of this file does not apply to a dissipation of positive order, for example
a fractional power `(-Δ)^s` with `s > 0`; this module proves nothing for it. A damping rate that
depends on time is not treated: the relation in the survey of Chae covers such rates and
`DampedEulerSobolevOn.timeChange` takes any `θ`, `a`, but the class `DampedEulerSobolevOn` has a
constant rate. The statements about existence are for positive factors `c`. The nonexistence
statements are in the Sobolev class; the last clause of the Euler theorem, that no global
solution exists in the class `EulerExistenceAndSmoothnessR3` of jointly smooth solutions of
bounded energy, has no counterpart here. The statements about the `C¹` norm, the gradient, the
vorticity integral and the energy are about the fields `dampedVelocity`, `dampedPressure`;
uniqueness of the damped solution in the class is not addressed. At the threshold `κ T* = c`
the behaviour of the `C¹` norm as `t → ∞` is not determined. The theorems with a concrete datum
are about the positive multiples of one initial velocity, and only `0 < T* ≤ 1` is known about
its Euler lifespan: for `κ < c` the finite lifespan `T_κ` is given by a formula in the unknown
`T*`; no explicit `κ` with a solution on `[0, ∞)` is given.

## Implementation notes

`eulerTime` and `dampedTime` are defined for every real `κ`, with the limit value at `κ = 0`, so
that no case distinction appears in the statements; `κ < 0` (linear amplification) is included.
The time change in both directions and the amplitude scaling are instances of
`DampedEulerSobolevOn.timeChange`, in which the damping `μ` after the transformation satisfies
`a' = κ a² - μ a` (where `a ≠ 0` this is `μ = κ a - a' / a`). The two Euler theorems of this
repository, `exists_compact_smooth_euler_singularity` and
`exists_compact_smooth_euler_gradient_blowup`, are separate existential statements and do not
say that they are about the same solution;
`exists_eulerSingularity` is proved from the lemmas they are assembled from
(`Euler/Comparator/Maximal/Fields.lean`, `Euler/Comparator/Maximal/Solution.lean`). The
conservation of energy of the maximal solution is the lemma `maximalVelocityExtension_energy` of
`Euler/Comparator/Maximal/Fields.lean`, a consequence of
`EulerOrdinarySobolev.Evolution.kineticEnergy_conserved`. The amplitude scaling of the class of
the local theory is `EulerOrdinarySobolev.Evolution.rescale`; here it is proved for the class of
the Euler theorems and for all time sets. The energy law is stated with the factor
`(e^{-κ t})²`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1: the unforced Euler blowup that is transformed here.
* D. Chae, *Incompressible Euler equations: the blow-up problem and related results*, Handbook
  of Differential Equations: Evolutionary Equations, vol. 4 (2008), arXiv:math/0703405,
  Section 4.5 "Deformations of the Euler equations". Theorem 4.8 (iv) gives the relation
  `u(x, t) = φ'(t) v(x, φ(t))` between the solution `u` of an Euler system with a linear term,
  whose rate depends on time through the solution, and the solution `v` of the Euler system,
  with the datum of `u` a multiple of the datum of `v`; the system (P2) with Theorem 4.10 is
  the case of a damping term. The change of time of this file is this relation for a constant
  rate: `φ = τ`, `φ' = e^{-κ t}`. The survey refers to D. Chae, Comm. Math. Phys. 245 (2004),
  539-550, and D. Chae, *On the deformations of the incompressible Euler equations*, Math. Z.
  257 (2007), 563-580; these two papers are cited from the survey and were not consulted. The
  formula for `T_κ` and the threshold `κ T* = c` were not found in the survey; they follow from
  the relation at once and are not claimed as new.
* J. T. Beale, T. Kato and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D
  Euler equations*, Comm. Math. Phys. 94 (1984), 61-66: the vorticity integral.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Euler

open scoped Core

/-! ### The two clocks -/

/-- The Euler time `τ(t) = (1 - e^{-κ t}) / κ` reached at the damped time `t`, with the limit
value `t` for `κ = 0`. It solves `τ' = e^{-κ t}`, `τ(0) = 0`. -/
def eulerTime (κ t : ℝ) : ℝ :=
  if κ = 0 then t else (1 - Real.exp (-(κ * t))) / κ

/-- The damped time `t(s) = -log (1 - κ s) / κ` at the Euler time `s`, with the limit value `s`
for `κ = 0`. It inverts `eulerTime κ` on the Euler times `s` with `κ s < 1`; for `κ s ≥ 1` the
value has no meaning, and every statement about it assumes `κ s < 1`. -/
def dampedTime (κ s : ℝ) : ℝ :=
  if κ = 0 then s else -Real.log (1 - κ * s) / κ

/-- Without damping the Euler time is the damped time. -/
@[simp]
theorem eulerTime_zero_left (t : ℝ) : eulerTime 0 t = t :=
  ite_eq_left rfl

/-- Without damping the damped time is the Euler time. -/
@[simp]
theorem dampedTime_zero_left (s : ℝ) : dampedTime 0 s = s :=
  ite_eq_left rfl

/-- The formula for the Euler time when `κ ≠ 0`. -/
theorem eulerTime_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    eulerTime κ t = (1 - Real.exp (-(κ * t))) / κ :=
  ite_eq_right hκ

/-- The formula for the damped time when `κ ≠ 0`. -/
theorem dampedTime_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (s : ℝ) :
    dampedTime κ s = -Real.log (1 - κ * s) / κ :=
  ite_eq_right hκ

/-- `κ τ(t) = 1 - e^{-κ t}` for every real `κ`. -/
theorem mul_eulerTime (κ t : ℝ) : κ * eulerTime κ t = 1 - Real.exp (-(κ * t)) := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp
  · rw [eulerTime_of_ne_zero hκ, mul_div_cancel₀ _ hκ]

/-- The Euler time stays in the range `κ s < 1`, on which the damped time is defined. -/
theorem mul_eulerTime_lt_one (κ t : ℝ) : κ * eulerTime κ t < 1 := by
  rw [mul_eulerTime]
  linarith [Real.exp_pos (-(κ * t))]

/-- The Euler clock starts at zero. -/
@[simp]
theorem eulerTime_zero_right (κ : ℝ) : eulerTime κ 0 = 0 := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp
  · simp [eulerTime_of_ne_zero hκ]

/-- The damped clock starts at zero. -/
@[simp]
theorem dampedTime_zero_right (κ : ℝ) : dampedTime κ 0 = 0 := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp
  · simp [dampedTime_of_ne_zero hκ]

/-- The derivative of `e^{-κ t}` in `t`. -/
private theorem hasDerivAt_exp_neg_mul (κ t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-(κ * y))) (-κ * Real.exp (-(κ * t))) t := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -(κ * y)) (-κ) t := (hasDerivAt_const_mul κ).neg
  exact h1.exp.congr_deriv (mul_comm _ _)

/-- The Euler clock runs at the rate `τ'(t) = e^{-κ t}`. -/
theorem hasDerivAt_eulerTime (κ t : ℝ) :
    HasDerivAt (eulerTime κ) (Real.exp (-(κ * t))) t := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · have h : eulerTime 0 = fun t ↦ t := funext eulerTime_zero_left
    rw [h, zero_mul, neg_zero, Real.exp_zero]
    exact hasDerivAt_id' t
  · have h : eulerTime κ = fun y ↦ (1 - Real.exp (-(κ * y))) / κ :=
      funext (eulerTime_of_ne_zero hκ)
    rw [h]
    exact (((hasDerivAt_exp_neg_mul κ t).const_sub 1).div_const κ).congr_deriv
      (by rw [neg_mul, neg_neg, mul_div_cancel_left₀ _ hκ])

/-- The Euler clock is continuous. -/
theorem continuous_eulerTime (κ : ℝ) : Continuous (eulerTime κ) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_eulerTime κ t).continuousAt

/-- The Euler clock is strictly increasing, for every real `κ`. -/
theorem strictMono_eulerTime (κ : ℝ) : StrictMono (eulerTime κ) :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_eulerTime κ t).deriv]
    exact Real.exp_pos _

/-- The Euler time is nonnegative at nonnegative damped times. -/
theorem eulerTime_nonneg (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ eulerTime κ t := by
  have h := (strictMono_eulerTime κ).monotone ht
  rwa [eulerTime_zero_right] at h

/-- The Euler time is positive at positive damped times. -/
theorem eulerTime_pos (κ : ℝ) {t : ℝ} (ht : 0 < t) : 0 < eulerTime κ t := by
  have h := strictMono_eulerTime κ ht
  rwa [eulerTime_zero_right] at h

/-- The damped time of the Euler time of `t` is `t`. -/
@[simp]
theorem dampedTime_eulerTime (κ t : ℝ) : dampedTime κ (eulerTime κ t) = t := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp
  · rw [dampedTime_of_ne_zero hκ, mul_eulerTime, sub_sub_cancel, Real.log_exp, neg_neg,
      mul_div_cancel_left₀ _ hκ]

/-- The Euler time of the damped time of `s` is `s`, for `κ s < 1`. -/
theorem eulerTime_dampedTime {κ s : ℝ} (h : κ * s < 1) : eulerTime κ (dampedTime κ s) = s := by
  have h1 : 0 < 1 - κ * s := by linarith
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp
  · rw [eulerTime_of_ne_zero hκ, dampedTime_of_ne_zero hκ, mul_div_cancel₀ _ hκ, neg_neg,
      Real.exp_log h1, sub_sub_cancel, mul_div_cancel_left₀ _ hκ]

/-- The amplitude factor `e^{κ t(s)}` is `1 / (1 - κ s)`, for `κ s < 1`. -/
theorem exp_mul_dampedTime {κ s : ℝ} (h : κ * s < 1) :
    Real.exp (κ * dampedTime κ s) = (1 - κ * s)⁻¹ := by
  have h1 : 0 < 1 - κ * s := by linarith
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp
  · rw [dampedTime_of_ne_zero hκ, mul_div_cancel₀ _ hκ, Real.exp_neg, Real.exp_log h1]

/-- The damped clock runs at the rate `t'(s) = e^{κ t(s)} = 1 / (1 - κ s)`, for `κ s < 1`. -/
theorem hasDerivAt_dampedTime {κ s : ℝ} (h : κ * s < 1) :
    HasDerivAt (dampedTime κ) (Real.exp (κ * dampedTime κ s)) s := by
  have h1 : 1 - κ * s ≠ 0 := (by linarith : (0 : ℝ) < 1 - κ * s).ne'
  rw [exp_mul_dampedTime h]
  rcases eq_or_ne κ 0 with rfl | hκ
  · have hf : dampedTime 0 = fun s ↦ s := funext dampedTime_zero_left
    rw [hf, zero_mul, sub_zero, inv_one]
    exact hasDerivAt_id' s
  · have hf : dampedTime κ = fun y ↦ -Real.log (1 - κ * y) / κ :=
      funext (dampedTime_of_ne_zero hκ)
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 - κ * y) (-κ) s := (hasDerivAt_const_mul κ).const_sub 1
    have h3 : HasDerivAt (fun y : ℝ ↦ -Real.log (1 - κ * y)) (κ / (1 - κ * s)) s :=
      (h2.log h1).neg.congr_deriv (by rw [neg_div, neg_neg])
    rw [hf]
    exact (h3.div_const κ).congr_deriv (by rw [div_right_comm, div_self hκ, one_div])

/-- For `κ S < 1` the Euler clock is before `S` exactly when the damped clock is before the
damped time of `S`. -/
theorem eulerTime_lt_iff {κ S : ℝ} (h : κ * S < 1) (t : ℝ) :
    eulerTime κ t < S ↔ t < dampedTime κ S := by
  rw [← (strictMono_eulerTime κ).lt_iff_lt (b := dampedTime κ S), eulerTime_dampedTime h]

/-- For `κ > 0` and `κ S ≥ 1` the Euler clock never reaches `S`. -/
theorem eulerTime_lt_of_one_le_mul {κ S : ℝ} (hκ : 0 < κ) (h : 1 ≤ κ * S) (t : ℝ) :
    eulerTime κ t < S :=
  lt_of_mul_lt_mul_left ((mul_eulerTime_lt_one κ t).trans_le h) hκ.le

/-- For `κ > 0` the Euler clock stays before `1 / κ`. -/
theorem eulerTime_lt_inv {κ : ℝ} (hκ : 0 < κ) (t : ℝ) : eulerTime κ t < κ⁻¹ :=
  eulerTime_lt_of_one_le_mul hκ (mul_inv_cancel₀ hκ.ne').ge t

/-- The damped time of a positive Euler time `S` with `κ S < 1` is positive. -/
theorem dampedTime_pos {κ S : ℝ} (h : κ * S < 1) (hS : 0 < S) : 0 < dampedTime κ S :=
  (eulerTime_lt_iff h 0).1 (by rw [eulerTime_zero_right]; exact hS)

/-- The damped time of a nonnegative Euler time `s` with `κ s < 1` is nonnegative. -/
theorem dampedTime_nonneg {κ s : ℝ} (h : κ * s < 1) (hs : 0 ≤ s) : 0 ≤ dampedTime κ s :=
  (strictMono_eulerTime κ).le_iff_le.1 <| by
    rw [eulerTime_zero_right, eulerTime_dampedTime h]
    exact hs

/-- The range `κ s < 1` of the damped clock contains `[0, S]` when it contains `S`. -/
private theorem mul_lt_one_of_le {κ s S : ℝ} (hS : κ * S < 1) (hs0 : 0 ≤ s) (hs : s ≤ S) :
    κ * s < 1 := by
  rcases le_total κ 0 with hκ | hκ
  · have h1 := mul_nonpos_of_nonpos_of_nonneg hκ hs0
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hs hκ
    linarith

/-- For `κ > 0` the Euler clock maps `[0, ∞)` onto `[0, 1 / κ)`. -/
theorem image_eulerTime_Ici {κ : ℝ} (hκ : 0 < κ) : eulerTime κ '' Ici 0 = Ico 0 κ⁻¹ := by
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨eulerTime_nonneg κ (mem_Ici.1 ht), eulerTime_lt_inv hκ t⟩
  · intro hs
    have hs1 : κ * s < 1 := by
      have h := mul_lt_mul_of_pos_left hs.2 hκ
      rwa [mul_inv_cancel₀ hκ.ne'] at h
    exact ⟨dampedTime κ s, dampedTime_nonneg hs1 hs.1, eulerTime_dampedTime hs1⟩

/-- The condition `κ S < c` in the form used for the Euler time `S / c`. -/
private theorem mul_div_lt_one {κ S c : ℝ} (hc : 0 < c) (h : κ * S < c) : κ * (S / c) < 1 := by
  rw [mul_div_assoc', div_lt_one hc]
  exact h

/-- For `c > 0` and `S > 0`, a rate `κ` with `κ S ≥ c` is positive. -/
private theorem pos_of_le_mul {κ S c : ℝ} (hc : 0 < c) (hS : 0 < S) (h : c ≤ κ * S) : 0 < κ := by
  by_contra h0
  have h1 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) hS.le
  linarith

/-- For `c > 0`, `S > 0` and `κ S ≥ c` the scaled Euler clock `c τ(t)` never reaches `S`. -/
private theorem mul_eulerTime_lt {κ S c : ℝ} (hc : 0 < c) (hS : 0 < S) (h : c ≤ κ * S) (t : ℝ) :
    c * eulerTime κ t < S := by
  have h1 : 1 ≤ κ * (S / c) := by
    rw [mul_div_assoc', le_div_iff₀ hc, one_mul]
    exact h
  exact (lt_div_iff₀' hc).1 (eulerTime_lt_of_one_le_mul (pos_of_le_mul hc hS h) h1 t)

/-- A map `θ` whose inverse `τ` is continuous on an open set `D` that contains `θ(J)` maps the
interior of `J` into the interior of every set that contains `θ(J)`. -/
private theorem mapsTo_interior_of_inverse {θ τ : ℝ → ℝ} {I J D : Set ℝ} (hD : IsOpen D)
    (hτ : ContinuousOn τ D) (hθD : MapsTo θ J D) (hθτ : ∀ t ∈ D, θ (τ t) = t)
    (hτθ : ∀ s ∈ J, τ (θ s) = s) (hθ : MapsTo θ J I) :
    MapsTo θ (interior J) (interior I) := by
  intro s hs
  have hU : IsOpen (D ∩ τ ⁻¹' interior J) := hτ.isOpen_inter_preimage hD isOpen_interior
  have hUI : D ∩ τ ⁻¹' interior J ⊆ I := by
    rintro t ⟨htD, ht⟩
    have ht' : τ t ∈ interior J := ht
    have h := hθ (interior_subset ht')
    rwa [hθτ t htD] at h
  refine interior_maximal hUI hU ⟨hθD (interior_subset hs), ?_⟩
  rw [mem_preimage, hτθ s (interior_subset hs)]
  exact hs

/-! ### The `L²` class of a multiple and of a sum -/

/-- `toL2` of a square-integrable function is its `L²` class. -/
theorem toL2_of_memLp {V : Type*} [NormedAddCommGroup V] {f : ℝ³ → V} (hf : MemLp f 2 volume) :
    toL2 f = hf.toLp f := by
  rw [toL2, dite_eq_left hf]

/-- `toL2` of a function that is not square integrable is zero. -/
theorem toL2_of_not_memLp {V : Type*} [NormedAddCommGroup V] {f : ℝ³ → V}
    (hf : ¬ MemLp f 2 volume) : toL2 f = 0 := by
  rw [toL2, dite_eq_right hf]

/-- `toL2` commutes with multiplication by a constant, for every function. -/
theorem toL2_const_smul {𝕜 V : Type*} [NormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (c : 𝕜) (f : ℝ³ → V) : toL2 (c • f) = c • toL2 f := by
  by_cases hf : MemLp f 2 volume
  · rw [toL2_of_memLp hf, toL2_of_memLp (hf.const_smul c)]
    exact MemLp.toLp_const_smul c hf
  · rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul, zero_smul]
      by_cases h0 : MemLp (0 : ℝ³ → V) 2 volume
      · rw [toL2_of_memLp h0]
        exact MemLp.toLp_zero h0
      · exact toL2_of_not_memLp h0
    · have hcf : ¬ MemLp (c • f) 2 volume := fun h ↦ hf <| by
        have h' := h.const_smul c⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'
      rw [toL2_of_not_memLp hf, toL2_of_not_memLp hcf, smul_zero]

/-- `toL2` is additive on square-integrable functions. -/
theorem toL2_add {V : Type*} [NormedAddCommGroup V] {f g : ℝ³ → V} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : toL2 (f + g) = toL2 f + toL2 g := by
  rw [toL2_of_memLp hf, toL2_of_memLp hg, toL2_of_memLp (hf.add hg)]
  exact MemLp.toLp_add hf hg

/-! ### Sums, multiples and reparametrizations of Sobolev paths -/

/-- A path of the class `SobolevSmoothOn` on `I` is in the class on every subset of `I`. -/
theorem SobolevSmoothOn.mono {I J : Set ℝ} {v : ℝ³ → ℝ → ℝ³} (h : SobolevSmoothOn I v)
    (hJ : J ⊆ I) : SobolevSmoothOn J v :=
  ⟨fun t ht ↦ h.spatial_smooth t (hJ ht), fun t ht ↦ h.integrable t (hJ ht),
    fun m t ht ↦ h.jets_integrable m t (hJ ht), h.continuous.mono hJ,
    fun m ↦ (h.jets_continuous m).mono hJ⟩

/-- The sum of two paths of the class `SobolevSmoothOn` is in the class. -/
theorem SobolevSmoothOn.add {I : Set ℝ} {v w : ℝ³ → ℝ → ℝ³} (hv : SobolevSmoothOn I v)
    (hw : SobolevSmoothOn I w) : SobolevSmoothOn I (fun x t ↦ v x t + w x t) := by
  have hjet (m : ℕ) {t : ℝ} (ht : t ∈ I) :
      iteratedFDeriv ℝ m (fun x ↦ v x t + w x t) =
        iteratedFDeriv ℝ m (v · t) + iteratedFDeriv ℝ m (w · t) :=
    iteratedFDeriv_add (contDiff_infty.1 (hv.spatial_smooth t ht) m)
      (contDiff_infty.1 (hw.spatial_smooth t ht) m)
  refine ⟨fun t ht ↦ (hv.spatial_smooth t ht).add (hw.spatial_smooth t ht),
    fun t ht ↦ (hv.integrable t ht).add (hw.integrable t ht), fun m t ht ↦ ?_, ?_, fun m ↦ ?_⟩
  · rw [hjet m ht]
    exact (hv.jets_integrable m t ht).add (hw.jets_integrable m t ht)
  · exact (hv.continuous.add hw.continuous).congr fun t ht ↦
      toL2_add (hv.integrable t ht) (hw.integrable t ht)
  · refine ((hv.jets_continuous m).add (hw.jets_continuous m)).congr fun t ht ↦ ?_
    change toL2 (iteratedFDeriv ℝ m (fun x ↦ v x t + w x t)) =
      toL2 (iteratedFDeriv ℝ m (v · t)) + toL2 (iteratedFDeriv ℝ m (w · t))
    rw [hjet m ht]
    exact toL2_add (hv.jets_integrable m t ht) (hw.jets_integrable m t ht)

/-- A path of the class `SobolevSmoothOn` on `I`, reparametrized by a continuous map `θ` from `J`
into `I` and multiplied by a continuous function `a` of time, is in the class on `J`. -/
theorem SobolevSmoothOn.smul_comp {I J : Set ℝ} {w : ℝ³ → ℝ → ℝ³} (h : SobolevSmoothOn I w)
    {θ a : ℝ → ℝ} (hθ : MapsTo θ J I) (hθc : ContinuousOn θ J) (hac : ContinuousOn a J) :
    SobolevSmoothOn J (fun x s ↦ a s • w x (θ s)) := by
  have hjet (m : ℕ) {s : ℝ} (hs : s ∈ J) :
      iteratedFDeriv ℝ m (fun x ↦ a s • w x (θ s)) = a s • iteratedFDeriv ℝ m (w · (θ s)) :=
    funext fun x ↦ iteratedFDeriv_const_smul_apply'
      (contDiff_infty.1 (h.spatial_smooth (θ s) (hθ hs)) m).contDiffAt
  refine ⟨fun s hs ↦ (h.spatial_smooth (θ s) (hθ hs)).const_smul (a s),
    fun s hs ↦ (h.integrable (θ s) (hθ hs)).const_smul (a s), fun m s hs ↦ ?_, ?_, fun m ↦ ?_⟩
  · rw [hjet m hs]
    exact (h.jets_integrable m (θ s) (hθ hs)).const_smul (a s)
  · exact (hac.smul (h.continuous.comp hθc hθ)).congr fun s _ ↦
      toL2_const_smul (a s) (w · (θ s))
  · refine (hac.smul ((h.jets_continuous m).comp hθc hθ)).congr fun s hs ↦ ?_
    change toL2 (iteratedFDeriv ℝ m (fun x ↦ a s • w x (θ s))) =
      a s • toL2 (iteratedFDeriv ℝ m (w · (θ s)))
    rw [hjet m hs, toL2_const_smul]

/-! ### The divergence of a multiple of a field -/

/-- The divergence of a constant multiple of a field, with no differentiability hypothesis. -/
theorem divergence_const_smul (c : ℝ) (v : ℝ³ → ℝ³) (x : ℝ³) :
    divergence (c • v) x = c * divergence v x := by
  change LinearMap.trace ℝ ℝ³ (fderiv ℝ (c • v) x).toLinearMap =
    c * LinearMap.trace ℝ ℝ³ (fderiv ℝ v x).toLinearMap
  rw [fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.map_smul, smul_eq_mul]

/-! ### The norms of the Euler theorem under multiples and changes of time -/

/-- The supremum norm of the gradient of a field, with values in `[0, ∞]`: the second summand
of `velocityC1Norm`, and the quantity of `exists_compact_smooth_euler_gradient_blowup`. -/
def gradientNorm (v : ℝ³ → ℝ³) : ℝ≥0∞ :=
  ⨆ x, ENNReal.ofReal ‖fderiv ℝ v x‖

/-- The supremum norm of the gradient is absolutely homogeneous, for every field. -/
theorem gradientNorm_const_smul (c : ℝ) (v : ℝ³ → ℝ³) :
    gradientNorm (c • v) = ENNReal.ofReal |c| * gradientNorm v := by
  have h (x : ℝ³) : ENNReal.ofReal ‖fderiv ℝ (c • v) x‖ =
      ENNReal.ofReal |c| * ENNReal.ofReal ‖fderiv ℝ v x‖ := by
    rw [fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      ENNReal.ofReal_mul (abs_nonneg c)]
  simp only [gradientNorm, h, ENNReal.mul_iSup]

/-- The `C¹` norm of the Euler theorem is absolutely homogeneous, for every field. -/
theorem velocityC1Norm_const_smul (c : ℝ) (v : ℝ³ → ℝ³) :
    velocityC1Norm (c • v) = ENNReal.ofReal |c| * velocityC1Norm v := by
  have h (x : ℝ³) : ENNReal.ofReal ‖(c • v) x‖ = ENNReal.ofReal |c| * ENNReal.ofReal ‖v x‖ := by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg c)]
  change (⨆ x, ENNReal.ofReal ‖(c • v) x‖) + gradientNorm (c • v) =
    ENNReal.ofReal |c| * ((⨆ x, ENNReal.ofReal ‖v x‖) + gradientNorm v)
  rw [gradientNorm_const_smul, mul_add]
  simp only [h, ENNReal.mul_iSup]

/-- The vorticity of a constant multiple of a field, with no differentiability hypothesis. -/
theorem vorticity_const_smul (c : ℝ) (v : ℝ³ → ℝ³) (x : ℝ³) :
    vorticity (c • v) x = c • vorticity v x := by
  rw [vorticity, vorticity, fderiv_const_smul_field, ← WithLp.toLp_smul]
  congr 1
  funext i
  simp [mul_sub]

/-- The supremum norm of the vorticity is absolutely homogeneous, for every field. -/
theorem vorticityNorm_const_smul (c : ℝ) (v : ℝ³ → ℝ³) :
    vorticityNorm (c • v) = ENNReal.ofReal |c| * vorticityNorm v := by
  have h (x : ℝ³) : ENNReal.ofReal ‖vorticity (c • v) x‖ =
      ENNReal.ofReal |c| * ENNReal.ofReal ‖vorticity v x‖ := by
    rw [vorticity_const_smul, norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg c)]
  simp only [vorticityNorm, h, ENNReal.mul_iSup]

/-- The energy of a constant multiple of a field, with no integrability hypothesis. -/
theorem integral_norm_sq_const_smul (a : ℝ) (f : ℝ³ → ℝ³) :
    ∫ x, ‖a • f x‖ ^ 2 = a ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- A change of time with a positive amplitude between the time intervals `[0, T)` and `[0, S)`,
`S > 0`: the map `θ` has `θ(0) = 0` and derivative `a > 0` on `[0, T)`; the amplitude `a` is
continuous on `[0, T)` and at `T`, with `a(T) > 0`; and `τ` maps `[0, S)` into `[0, T)` with
`θ(τ(s)) = s` and `τ(s) → T` from the left as `s ↑ S`. Then `θ` is strictly increasing on
`[0, T)` and maps it into `[0, S)` (`TimeChange.strictMonoOn`, `TimeChange.lt`). -/
structure TimeChange (θ τ a : ℝ → ℝ) (S T : ℝ) : Prop where
  /-- The end `S` of the image interval is positive. -/
  pos : 0 < S
  /-- The change of time starts at zero. -/
  map_zero : θ 0 = 0
  /-- The derivative of the change of time is the amplitude. -/
  hasDerivAt : ∀ t ∈ Ico 0 T, HasDerivAt θ (a t) t
  /-- The amplitude is positive on `[0, T)`. -/
  amp_pos : ∀ t ∈ Ico 0 T, 0 < a t
  /-- The amplitude is continuous on `[0, T)`. -/
  amp_continuousOn : ContinuousOn a (Ico 0 T)
  /-- The amplitude is continuous at `T`. -/
  amp_continuousAt : ContinuousAt a T
  /-- The amplitude is positive at `T`. -/
  amp_pos_end : 0 < a T
  /-- The inverse maps `[0, S)` into `[0, T)`. -/
  inv_mapsTo : MapsTo τ (Ico 0 S) (Ico 0 T)
  /-- The inverse is a right inverse of the change of time on `[0, S)`. -/
  right_inv : ∀ s ∈ Ico 0 S, θ (τ s) = s
  /-- The inverse tends to `T` from the left as `s ↑ S`. -/
  inv_tendsto : Tendsto τ (𝓝[<] S) (𝓝[<] T)

/-- A change of time is strictly increasing on `[0, T)`. -/
theorem TimeChange.strictMonoOn {θ τ a : ℝ → ℝ} {S T : ℝ} (hc : TimeChange θ τ a S T) :
    StrictMonoOn θ (Ico 0 T) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 T)
    (fun t ht ↦ (hc.hasDerivAt t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [(hc.hasDerivAt t (interior_subset ht)).deriv]
      exact hc.amp_pos t (interior_subset ht)

/-- A change of time maps `[0, T)` before `S`. -/
theorem TimeChange.lt {θ τ a : ℝ → ℝ} {S T : ℝ} (hc : TimeChange θ τ a S T) {t : ℝ}
    (ht : t ∈ Ico 0 T) : θ t < S := by
  have h1 : ∀ᶠ s in 𝓝[<] S, τ s ∈ Ioo t T := hc.inv_tendsto.eventually (Ioo_mem_nhdsLT ht.2)
  have h2 : ∀ᶠ s in 𝓝[<] S, s ∈ Ioo 0 S := Ioo_mem_nhdsLT hc.pos
  obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
  have h3 := hc.strictMonoOn ht ⟨ht.1.trans hs1.1.le, hs1.2⟩ hs1.1
  rw [hc.right_inv s ⟨hs2.1.le, hs2.2⟩] at h3
  exact h3.trans hs2.2

/-- A change of time maps `[0, T']` into `[0, θ(T')]`, for `0 < T' < T`. -/
theorem TimeChange.mem_Icc {θ τ a : ℝ → ℝ} {S T : ℝ} (hc : TimeChange θ τ a S T) {T' t : ℝ}
    (hT' : T' ∈ Ioo 0 T) (ht : t ∈ Icc 0 T') : θ t ∈ Icc 0 (θ T') :=
  have ht' : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_lt hT'.2⟩
  ⟨hc.map_zero.symm.le.trans
    (hc.strictMonoOn.monotoneOn ⟨le_rfl, hT'.1.trans hT'.2⟩ ht' ht.1),
    hc.strictMonoOn.monotoneOn ht' ⟨hT'.1.le, hT'.2⟩ ht.2⟩

/-- A change of time maps a time `0 < T' < T` to a time `0 < θ(T') < S`. -/
theorem TimeChange.mem_Ioo {θ τ a : ℝ → ℝ} {S T : ℝ} (hc : TimeChange θ τ a S T) {T' : ℝ}
    (hT' : T' ∈ Ioo 0 T) : θ T' ∈ Ioo 0 S :=
  ⟨hc.map_zero.symm.le.trans_lt
    (hc.strictMonoOn ⟨le_rfl, hT'.1.trans hT'.2⟩ ⟨hT'.1.le, hT'.2⟩ hT'.1),
    hc.lt ⟨hT'.1.le, hT'.2⟩⟩

/-- The amplitude scaling `θ(s) = c s`, `a = c`, for `c > 0`, is a change of time between
`[0, S / c)` and `[0, S)`, for `S > 0`.

Why it matters: it is the first of the two changes of time that `NormBlowupAt.damped` and
`SingularAt.damped` compose; it moves the singular time from `S` to `S / c`.
Proof idea: every clause of `TimeChange` is elementary for the linear map `s ↦ c s`, with the
inverse `s ↦ s / c`. -/
theorem TimeChange.scale {S c : ℝ} (hS : 0 < S) (hc : 0 < c) :
    TimeChange (fun s ↦ c * s) (fun s ↦ s / c) (fun _ ↦ c) S (S / c) where
  pos := hS
  map_zero := mul_zero c
  hasDerivAt := fun _ _ ↦ hasDerivAt_const_mul c
  amp_pos := fun _ _ ↦ hc
  amp_continuousOn := continuousOn_const
  amp_continuousAt := continuousAt_const
  amp_pos_end := hc
  inv_mapsTo := fun _ hs ↦ ⟨div_nonneg hs.1 hc.le, div_lt_div_of_pos_right hs.2 hc⟩
  right_inv := fun s _ ↦ mul_div_cancel₀ s hc.ne'
  inv_tendsto := tendsto_nhdsWithin_iff.2 ⟨((continuous_id.div_const c).tendsto S).mono_left
    nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ hs ↦
      mem_Iio.2 (div_lt_div_of_pos_right (mem_Iio.1 hs) hc)⟩

/-- The Euler clock `θ = τ_κ` with the amplitude `a(t) = e^{-κ t}` is a change of time between
`[0, t_κ(S))` and `[0, S)`, for `S > 0` and `κ S < 1`.

Why it matters: it is the second of the two changes of time; it moves the singular time from
`S` to the damped time `t_κ(S)`. The hypothesis `κ S < 1` says that the Euler clock reaches `S`.
Proof idea: the Euler clock has the derivative `e^{-κ t} > 0`, and its inverse `dampedTime κ` is
continuous at `S` and maps `[0, S)` into `[0, t_κ(S))`. -/
theorem TimeChange.damped {S κ : ℝ} (hS : 0 < S) (hκ : κ * S < 1) :
    TimeChange (eulerTime κ) (dampedTime κ) (fun t ↦ Real.exp (-(κ * t))) S (dampedTime κ S) := by
  have hD {s : ℝ} (hs : s ∈ Ico 0 S) : κ * s < 1 := mul_lt_one_of_le hκ hs.1 hs.2.le
  have hlt {s : ℝ} (hs : s ∈ Ico 0 S) : dampedTime κ s < dampedTime κ S :=
    (eulerTime_lt_iff hκ _).1 (by rw [eulerTime_dampedTime (hD hs)]; exact hs.2)
  exact {
    pos := hS
    map_zero := eulerTime_zero_right κ
    hasDerivAt := fun t _ ↦ hasDerivAt_eulerTime κ t
    amp_pos := fun t _ ↦ Real.exp_pos _
    amp_continuousOn := fun t _ ↦ (hasDerivAt_exp_neg_mul κ t).continuousAt.continuousWithinAt
    amp_continuousAt := (hasDerivAt_exp_neg_mul κ _).continuousAt
    amp_pos_end := Real.exp_pos _
    inv_mapsTo := fun s hs ↦ ⟨dampedTime_nonneg (hD hs) hs.1, hlt hs⟩
    right_inv := fun s hs ↦ eulerTime_dampedTime (hD hs)
    inv_tendsto := tendsto_nhdsWithin_iff.2
      ⟨(hasDerivAt_dampedTime hκ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_of_mem (Ioo_mem_nhdsLT hS) fun s hs ↦ mem_Iio.2 (hlt ⟨hs.1.le, hs.2⟩)⟩ }

/-- **Homogeneous norms under a change of time and amplitude.** Let `N` be absolutely
homogeneous of degree one on fields. If on a set `s` of times `0 < a ≤ M` and `θ` takes its
values in `K`, then the supremum over `s` of `N` of the time slices of `a(t) v(x, θ(t))` is at
most `M` times the supremum over `K` of `N` of the time slices of `v`. -/
theorem iSup_smul_comp_le {N : (ℝ³ → ℝ³) → ℝ≥0∞}
    (hN : ∀ (c : ℝ) (f : ℝ³ → ℝ³), N (c • f) = ENNReal.ofReal |c| * N f) (v : ℝ³ → ℝ → ℝ³)
    {θ a : ℝ → ℝ} {s K : Set ℝ} {M : ℝ} (ha : ∀ t ∈ s, 0 < a t ∧ a t ≤ M) (hθ : MapsTo θ s K) :
    ⨆ t ∈ s, N (fun x ↦ a t • v x (θ t)) ≤ ENNReal.ofReal M * ⨆ σ ∈ K, N (v · σ) := by
  refine iSup₂_le fun t ht ↦ ?_
  have hC : N (fun x ↦ a t • v x (θ t)) = ENNReal.ofReal |a t| * N (v · (θ t)) :=
    hN (a t) (v · (θ t))
  rw [hC, abs_of_pos (ha t ht).1]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (ha t ht).2)
    (le_iSup₂ (f := fun σ (_ : σ ∈ K) ↦ N (v · σ)) (θ t) (hθ ht))

/-- **Time integrals of homogeneous norms under a change of time and amplitude.** Let `N` be
absolutely homogeneous of degree one on fields. If `θ` is monotone on a measurable set `s` of
times with derivative `a ≥ 0` within `s`, then the integral over `s` of `N` of the time slices of
`a(t) v(x, θ(t))` is the integral over `θ(s)` of `N` of the time slices of `v`, since
`ds = a dt`.

Why it matters: the vorticity integral of the transformed field over a set of times is the
vorticity integral of the field over the image of the set. So the quantity of the criterion of
Beale, Kato and Majda is carried over exactly.
Proof idea: the change of variables for a monotone map with derivative `a`, and
`N (a v) = a N (v)` for `a ≥ 0`. -/
theorem lintegral_smul_comp {N : (ℝ³ → ℝ³) → ℝ≥0∞}
    (hN : ∀ (c : ℝ) (f : ℝ³ → ℝ³), N (c • f) = ENNReal.ofReal |c| * N f) (v : ℝ³ → ℝ → ℝ³)
    {θ a : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hθ : MonotoneOn θ s)
    (hθd : ∀ t ∈ s, HasDerivWithinAt θ (a t) s t) (ha : ∀ t ∈ s, 0 ≤ a t) :
    ∫⁻ t in s, N (fun x ↦ a t • v x (θ t)) = ∫⁻ σ in θ '' s, N (v · σ) := by
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hs hθd hθ (fun σ ↦ N (v · σ))]
  refine setLIntegral_congr_fun hs fun t ht ↦ ?_
  have hV : N (fun x ↦ a t • v x (θ t)) = ENNReal.ofReal |a t| * N (v · (θ t)) :=
    hN (a t) (v · (θ t))
  rw [hV, abs_of_nonneg (ha t ht)]

/-- Let `N` be absolutely homogeneous of degree one on fields and `κ > 0`. The supremum over
`[0, ∞)` of `N` of the time slices of the field `e^{-κ t} v(x, τ(t))` of the damped equations is
at most the supremum over `[0, 1 / κ]` of `N` of the time slices of `v`: the Euler clock stays
before `1 / κ` and the amplitude is at most one. -/
theorem iSup_damped_le {N : (ℝ³ → ℝ³) → ℝ≥0∞}
    (hN : ∀ (c : ℝ) (f : ℝ³ → ℝ³), N (c • f) = ENNReal.ofReal |c| * N f) (v : ℝ³ → ℝ → ℝ³)
    {κ : ℝ} (hκ : 0 < κ) :
    ⨆ t ∈ Ici (0 : ℝ), N (fun x ↦ Real.exp (-(κ * t)) • v x (eulerTime κ t)) ≤
      ⨆ s ∈ Icc (0 : ℝ) κ⁻¹, N (v · s) :=
  (iSup_smul_comp_le hN v (s := Ici 0) (K := Icc 0 κ⁻¹) (M := 1)
    (fun _ ht ↦ ⟨Real.exp_pos _, Real.exp_le_one_iff.2
      (neg_nonpos.2 (mul_nonneg hκ.le (mem_Ici.1 ht)))⟩)
    (fun t ht ↦ ⟨eulerTime_nonneg κ (mem_Ici.1 ht), (eulerTime_lt_inv hκ t).le⟩)).trans_eq
      (by rw [ENNReal.ofReal_one, one_mul])

/-- Let `N` be absolutely homogeneous of degree one on fields and `κ > 0`. The integral over
`[0, ∞)` of `N` of the time slices of the field `e^{-κ t} v(x, τ(t))` of the damped equations is
the integral over `[0, 1 / κ)` of `N` of the time slices of `v`. -/
theorem lintegral_damped {N : (ℝ³ → ℝ³) → ℝ≥0∞}
    (hN : ∀ (c : ℝ) (f : ℝ³ → ℝ³), N (c • f) = ENNReal.ofReal |c| * N f) (v : ℝ³ → ℝ → ℝ³)
    {κ : ℝ} (hκ : 0 < κ) :
    ∫⁻ t in Ici (0 : ℝ), N (fun x ↦ Real.exp (-(κ * t)) • v x (eulerTime κ t)) =
      ∫⁻ s in Ico (0 : ℝ) κ⁻¹, N (v · s) := by
  rw [lintegral_smul_comp hN v measurableSet_Ici ((strictMono_eulerTime κ).monotone.monotoneOn _)
    (fun t _ ↦ (hasDerivAt_eulerTime κ t).hasDerivWithinAt) (fun t _ ↦ (Real.exp_pos _).le),
    image_eulerTime_Ici hκ]

/-- A function `N` of fields with values in `[0, ∞]` (a norm, in the applications), evaluated
on the time slices of a velocity `v`, blows up at the time `T`: it is bounded on every `[0, T']`
with `0 < T' < T`, and its upper limit as `t ↑ T` is infinite. -/
structure NormBlowupAt (N : (ℝ³ → ℝ³) → ℝ≥0∞) (v : ℝ³ → ℝ → ℝ³) (T : ℝ) : Prop where
  /-- The norm is bounded on `[0, T']` for `0 < T' < T`. -/
  bounded : ∀ T' ∈ Ioo 0 T, (⨆ t ∈ Icc (0 : ℝ) T', N (v · t)) < ⊤
  /-- The upper limit of the norm as `t ↑ T` is infinite. -/
  limsup_eq_top : limsup (fun t : ℝ ↦ N (v · t)) (𝓝[<] T) = ⊤

/-- **Blowup of a homogeneous norm under a change of time and amplitude.** Let `N` be absolutely
homogeneous of degree one on fields. If `N` of the slices of `v` blows up at `S` and `θ`, `a`
are a change of time between `[0, T)` and `[0, S)`, then `N` of the slices of `a(t) v(x, θ(t))`
blows up at `T`.

Why it matters: the blowup of the `C¹` norm and of the supremum norm of the gradient passes
from the Euler solution to the scaled and damped fields.
Proof idea: on `[0, T']` the amplitude is bounded and `θ` stays in `[0, θ(T')]`, which gives
the bound. Near `T` the amplitude stays above half its positive value at `T`, and the times
`θ(t)` reach every time near `S`, so the upper limit stays infinite. -/
theorem NormBlowupAt.timeChange {N : (ℝ³ → ℝ³) → ℝ≥0∞}
    (hN : ∀ (c : ℝ) (f : ℝ³ → ℝ³), N (c • f) = ENNReal.ofReal |c| * N f) {v : ℝ³ → ℝ → ℝ³}
    {S T : ℝ} {θ τ a : ℝ → ℝ} (h : NormBlowupAt N v S) (hc : TimeChange θ τ a S T) :
    NormBlowupAt N (fun x t ↦ a t • v x (θ t)) T := by
  refine ⟨fun T' hT' ↦ ?_, ?_⟩
  · obtain ⟨t₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT'.1.le)
      (hc.amp_continuousOn.mono (Icc_subset_Ico_right hT'.2))
    exact (iSup_smul_comp_le hN v (s := Icc 0 T') (K := Icc 0 (θ T')) (M := a t₀)
      (fun t ht ↦ ⟨hc.amp_pos t ⟨ht.1, ht.2.trans_lt hT'.2⟩, isMaxOn_iff.1 hmax t ht⟩)
      (fun t ht ↦ hc.mem_Icc hT' ht)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.bounded (θ T') (hc.mem_Ioo hT')))
  · have hev : ∀ᶠ s in 𝓝[<] S, θ (τ s) = s :=
      eventually_of_mem (Ioo_mem_nhdsLT hc.pos) fun s hs ↦ hc.right_inv s ⟨hs.1.le, hs.2⟩
    have h1 : limsup (fun s ↦ N (v · (θ (τ s)))) (𝓝[<] S) = ⊤ :=
      (limsup_congr (hev.mono fun s hs ↦ by rw [hs])).trans h.limsup_eq_top
    have h2 : limsup (fun t ↦ N (v · (θ t))) (𝓝[<] T) = ⊤ :=
      top_le_iff.1 (h1.symm.le.trans
        (hc.inv_tendsto.limsup_comp_le_limsup (u := fun t ↦ N (v · (θ t)))))
    have hev2 : ∀ᶠ t in 𝓝[<] T, a T / 2 < a t :=
      (hc.amp_continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt
        (half_lt_self hc.amp_pos_end)
    have h3 : limsup (fun t ↦ ENNReal.ofReal (a T / 2) * N (v · (θ t))) (𝓝[<] T) = ⊤ := by
      rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top, h2,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 (half_pos hc.amp_pos_end)).ne']
    refine top_le_iff.1 (h3.symm.le.trans (limsup_le_limsup (hev2.mono fun t ht ↦ ?_)))
    have hC : N (fun x ↦ a t • v x (θ t)) = ENNReal.ofReal |a t| * N (v · (θ t)) :=
      hN (a t) (v · (θ t))
    change _ ≤ N (fun x ↦ a t • v x (θ t))
    rw [hC]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (ht.le.trans (le_abs_self _))) le_rfl

/-- The description of the singularity at the time `T` in the Euler theorem
`exists_compact_smooth_euler_singularity`, for a velocity `v`: the `C¹` norm `velocityC1Norm`
blows up at `T` in the sense of `NormBlowupAt` (it is bounded on every `[0, T']` with
`0 < T' < T`, and its upper limit as `t ↑ T` is infinite); the time integral of the supremum norm
of the vorticity is finite over `[0, T')` for `0 < T' < T` and infinite over `[0, T)`. -/
structure SingularAt (v : ℝ³ → ℝ → ℝ³) (T : ℝ) : Prop where
  /-- The `C¹` norm blows up at `T`. -/
  c1 : NormBlowupAt velocityC1Norm v T
  /-- The vorticity integral over `[0, T')` is finite for `0 < T' < T`. -/
  vorticity_integrable : ∀ T' ∈ Ioo 0 T, (∫⁻ t in Ico (0 : ℝ) T', vorticityNorm (v · t)) < ⊤
  /-- The vorticity integral over `[0, T)` is infinite. -/
  vorticity_integral : (∫⁻ t in Ico (0 : ℝ) T, vorticityNorm (v · t)) = ⊤

/-- **The singularity under a change of time and amplitude.** If `v` is singular at `S` in the
sense of `SingularAt` and `θ`, `a` are a change of time between `[0, T)` and `[0, S)`, then
`a(t) v(x, θ(t))` is singular at `T`.

Why it matters: the description of the Euler singularity by the `C¹` norm and by the vorticity
integral is carried over by one statement.
Proof idea: `NormBlowupAt.timeChange` for the `C¹` norm. For the vorticity integral,
`lintegral_smul_comp`: the image of `[0, T')` under `θ` lies in `[0, θ(T'))`, and the image of
`[0, T)` contains `[0, S)`. -/
theorem SingularAt.timeChange {v : ℝ³ → ℝ → ℝ³} {S T : ℝ} {θ τ a : ℝ → ℝ} (h : SingularAt v S)
    (hc : TimeChange θ τ a S T) : SingularAt (fun x t ↦ a t • v x (θ t)) T := by
  have hcv {T' : ℝ} (hT' : T' ≤ T) :
      ∫⁻ t in Ico 0 T', vorticityNorm (fun x ↦ a t • v x (θ t)) =
        ∫⁻ s in θ '' Ico 0 T', vorticityNorm (v · s) :=
    lintegral_smul_comp vorticityNorm_const_smul v measurableSet_Ico
      (hc.strictMonoOn.monotoneOn.mono (Ico_subset_Ico_right hT'))
      (fun t ht ↦ (hc.hasDerivAt t (Ico_subset_Ico_right hT' ht)).hasDerivWithinAt)
      (fun t ht ↦ (hc.amp_pos t (Ico_subset_Ico_right hT' ht)).le)
  refine ⟨h.c1.timeChange velocityC1Norm_const_smul hc, fun T' hT' ↦ ?_, ?_⟩
  · rw [hcv hT'.2.le]
    refine lt_of_le_of_lt (lintegral_mono_set ?_)
      (h.vorticity_integrable (θ T') (hc.mem_Ioo hT'))
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(hc.mem_Icc hT' ⟨ht.1, ht.2.le⟩).1,
      hc.strictMonoOn ⟨ht.1, ht.2.trans hT'.2⟩ ⟨hT'.1.le, hT'.2⟩ ht.2⟩
  · rw [hcv le_rfl]
    exact top_le_iff.1 (h.vorticity_integral.symm.le.trans
      (lintegral_mono_set fun s hs ↦ ⟨τ s, hc.inv_mapsTo hs, hc.right_inv s hs⟩))

/-! ### The damped equations and the time change -/

/-- The Euler equations with linear damping `κ`, `∂ₜ w + (w · ∇) w + κ w = -∇q`, `div w = 0`, on
a time set `I` in the Sobolev class of `EulerSobolevExistenceAndSmoothnessR3On`: the same
structure, with the term `κ w` added to the equation. The velocity and its strong `L²` time
derivative `W` have continuous `L²` spatial jets of every order, the time derivative and the
equation are required at interior times, and the initial condition is imposed at time zero, even
if `0 ∉ I`. -/
structure DampedEulerSobolevOn (κ : ℝ) (I : Set ℝ) (u₀ : ℝ³ → ℝ³) (w : ℝ³ → ℝ → ℝ³)
    (q : ℝ³ → ℝ → ℝ) : Prop where
  /-- The velocity is divergence free at every time of `I`. -/
  div_free : ∀ x, ∀ t ∈ I, divergence (w · t) x = 0
  /-- The velocity at time zero is the datum. -/
  initial_condition : ∀ x, w x 0 = u₀ x
  /-- The velocity is a continuous path of smooth fields with all spatial jets in `L²`. -/
  velocity_smooth : SobolevSmoothOn I w
  /-- The pressure is differentiable in space at interior times. -/
  pressure_differentiable : ∀ t ∈ interior I, Differentiable ℝ (q · t)
  /-- The strong `L²` time derivative `W` of the velocity is a path of the same class and
  satisfies `W + (w · ∇) w + κ w = -∇q` at interior times. -/
  damped_euler : ∃ W : ℝ³ → ℝ → ℝ³,
    SobolevSmoothOn I W ∧
      (∀ t ∈ interior I, HasDerivAt (fun s ↦ toL2 (w · s)) (toL2 (W · t)) t) ∧
      (∀ x, ∀ t ∈ interior I,
        W x t + fderiv ℝ (w · t) x (w x t) + κ • w x t = -gradient (q · t) x)

/-- Without damping the class `DampedEulerSobolevOn` is the Euler class
`EulerSobolevExistenceAndSmoothnessR3On` of this repository, for every time set, datum,
velocity and pressure.

Why it matters: the Euler equations are the case `κ = 0` of the damped class. So the changes of
time between the two systems are statements inside one class, and each of them contains its
Euler case.
Proof idea: the two structures have the same fields, and the term `0 • w` vanishes. -/
theorem dampedEulerSobolevOn_zero {I : Set ℝ} {u₀ : ℝ³ → ℝ³} {w : ℝ³ → ℝ → ℝ³}
    {q : ℝ³ → ℝ → ℝ} :
    DampedEulerSobolevOn 0 I u₀ w q ↔ EulerSobolevExistenceAndSmoothnessR3On I u₀ w q := by
  constructor
  · rintro ⟨h1, h2, h3, h4, W, hW, hd, he⟩
    refine ⟨h1, h2, h3, h4, W, hW, hd, fun x t ht ↦ ?_⟩
    rw [← he x t ht, zero_smul, add_zero]
  · rintro ⟨h1, h2, h3, h4, W, hW, hd, he⟩
    refine ⟨h1, h2, h3, h4, W, hW, hd, fun x t ht ↦ ?_⟩
    rw [zero_smul, add_zero]
    exact he x t ht

/-- A solution of the damped equations on `I` is a solution on every subset of `I`, with the
same datum. -/
theorem DampedEulerSobolevOn.mono {κ : ℝ} {I J : Set ℝ} {u₀ : ℝ³ → ℝ³} {w : ℝ³ → ℝ → ℝ³}
    {q : ℝ³ → ℝ → ℝ} (h : DampedEulerSobolevOn κ I u₀ w q) (hJ : J ⊆ I) :
    DampedEulerSobolevOn κ J u₀ w q := by
  obtain ⟨W, hW, hWd, hWe⟩ := h.damped_euler
  exact ⟨fun x t ht ↦ h.div_free x t (hJ ht), h.initial_condition, h.velocity_smooth.mono hJ,
    fun t ht ↦ h.pressure_differentiable t (interior_mono hJ ht), W, hW.mono hJ,
    fun t ht ↦ hWd t (interior_mono hJ ht), fun x t ht ↦ hWe x t (interior_mono hJ ht)⟩

/-- **The change of time and amplitude.** Let `(w, q)` solve the equations with damping `κ` on
`I` from the datum `u₀`, and let `θ`, `a` be functions of time with `θ(0) = 0`, `θ(J) ⊆ I`, `θ`
mapping interior times of `J` to interior times of `I`, both continuous on `J`, and
`θ' = a`, `a' = κ a² - μ a` at interior times of `J`. Then `a(s) w(x, θ(s))`,
`a(s)² q(x, θ(s))` solve the equations with damping `μ` on `J` from the datum `a(0) u₀`. This
holds for every solution of the class, all real `κ`, `μ` and all time sets.

Why it matters: the change to the Euler clock, its inverse and the amplitude scaling are
instances of this one statement (`DampedEulerSobolevOn.toEuler`, `DampedEulerSobolevOn.ofEuler`,
`DampedEulerSobolevOn.scale`).
Proof idea: the new velocity `a(s) w(x, θ(s))` has the strong `L²` time derivative
`a² W(θ) + a' w(θ)`, by the chain rule and the product rule. With `a' = κ a² - μ a`, the
equation with damping `κ` at the time `θ(s)`, multiplied by `a²`, is the equation with damping
`μ` at the time `s`. -/
theorem DampedEulerSobolevOn.timeChange {κ μ : ℝ} {I J : Set ℝ} {u₀ : ℝ³ → ℝ³}
    {w : ℝ³ → ℝ → ℝ³} {q : ℝ³ → ℝ → ℝ} {θ a : ℝ → ℝ} (h : DampedEulerSobolevOn κ I u₀ w q)
    (hθ : MapsTo θ J I) (hθi : MapsTo θ (interior J) (interior I)) (hθ0 : θ 0 = 0)
    (hθc : ContinuousOn θ J) (hac : ContinuousOn a J)
    (hθd : ∀ s ∈ interior J, HasDerivAt θ (a s) s)
    (had : ∀ s ∈ interior J, HasDerivAt a (κ * a s ^ 2 - μ * a s) s) :
    DampedEulerSobolevOn μ J (a 0 • u₀) (fun x s ↦ a s • w x (θ s))
      (fun x s ↦ a s ^ 2 * q x (θ s)) := by
  obtain ⟨W, hW, hWd, hWe⟩ := h.damped_euler
  -- the time derivative of the new velocity is `a² W(θ) + (κ a² - μ a) w(θ)`
  refine ⟨fun x s hs ↦ ?_, fun x ↦ ?_, h.velocity_smooth.smul_comp hθ hθc hac, fun s hs ↦ ?_,
    fun x s ↦ (a s * a s) • W x (θ s) + (κ * a s ^ 2 - μ * a s) • w x (θ s), ?_, fun s hs ↦ ?_,
    fun x s hs ↦ ?_⟩
  -- the divergence of the new velocity
  · have h1 := divergence_const_smul (a s) (w · (θ s)) x
    rw [h.div_free x (θ s) (hθ hs), mul_zero] at h1
    exact h1
  -- the initial condition
  · change a 0 • w x (θ 0) = a 0 • u₀ x
    rw [hθ0, h.initial_condition]
  -- the new pressure is differentiable in space
  · exact (h.pressure_differentiable (θ s) (hθi hs)).const_mul (a s ^ 2)
  -- the new time derivative is a path of the Sobolev class
  · exact (hW.smul_comp hθ hθc (hac.mul hac)).add (h.velocity_smooth.smul_comp hθ hθc
      (((continuousOn_const (c := κ)).mul (hac.pow 2)).sub ((continuousOn_const (c := μ)).mul hac)))
  -- it is the strong `L²` derivative of the new velocity: chain rule and product rule
  · have hθs : θ s ∈ I := interior_subset (hθi hs)
    have hw2 : MemLp (w · (θ s)) 2 volume := h.velocity_smooth.integrable (θ s) hθs
    have hW2 : MemLp (W · (θ s)) 2 volume := hW.integrable (θ s) hθs
    have hG : HasDerivAt (fun r ↦ toL2 (w · (θ r))) (a s • toL2 (W · (θ s))) s :=
      (hWd (θ s) (hθi hs)).scomp s (hθd s hs)
    have hP : HasDerivAt (fun r ↦ a r • toL2 (w · (θ r)))
        (a s • a s • toL2 (W · (θ s)) + (κ * a s ^ 2 - μ * a s) • toL2 (w · (θ s))) s :=
      (had s hs).smul hG
    have hfun : (fun r ↦ toL2 (a r • (w · (θ r)))) = fun r ↦ a r • toL2 (w · (θ r)) :=
      funext fun r ↦ toL2_const_smul (a r) (w · (θ r))
    have hval : toL2 ((a s * a s) • (W · (θ s)) + (κ * a s ^ 2 - μ * a s) • (w · (θ s))) =
        a s • a s • toL2 (W · (θ s)) + (κ * a s ^ 2 - μ * a s) • toL2 (w · (θ s)) := by
      rw [toL2_add (hW2.const_smul (a s * a s)) (hw2.const_smul (κ * a s ^ 2 - μ * a s)),
        toL2_const_smul, toL2_const_smul, mul_smul]
    have key : HasDerivAt (fun r ↦ toL2 (a r • (w · (θ r))))
        (toL2 ((a s * a s) • (W · (θ s)) + (κ * a s ^ 2 - μ * a s) • (w · (θ s)))) s := by
      rw [hfun, hval]
      exact hP
    exact key
  -- the equation with damping `μ`, from the equation with damping `κ` at the time `θ(s)`
  · have hE := hWe x (θ s) (hθi hs)
    have hfd : fderiv ℝ (fun y ↦ a s • w y (θ s)) x = a s • fderiv ℝ (w · (θ s)) x :=
      congrFun (fderiv_const_smul_field (f := (w · (θ s))) (a s)) x
    have hgr : gradient (fun y ↦ a s ^ 2 * q y (θ s)) x = a s ^ 2 • gradient (q · (θ s)) x := by
      change gradient (a s ^ 2 • (q · (θ s))) x = a s ^ 2 • gradient (q · (θ s)) x
      simp only [gradient, fderiv_const_smul_field, Pi.smul_apply, map_smulₛₗ, starRingEnd_apply,
        star_trivial]
    change (a s * a s) • W x (θ s) + (κ * a s ^ 2 - μ * a s) • w x (θ s) +
      fderiv ℝ (fun y ↦ a s • w y (θ s)) x (a s • w x (θ s)) + μ • a s • w x (θ s) =
        -gradient (fun y ↦ a s ^ 2 * q y (θ s)) x
    rw [hfd, hgr, ← smul_neg, ← hE, _root_.smul_apply, ContinuousLinearMap.map_smul]
    module

/-- **From the damped equations to the Euler equations.** For every solution `(w, q)` of the
equations with damping `κ` on `I`, every real `κ`, and every time set `J` of Euler times `s` with
`κ s < 1` whose damped times lie in `I`, the fields `e^{κ t(s)} w(x, t(s))`,
`e^{2 κ t(s)} q(x, t(s))` solve the Euler equations on `J` from the same datum.

Why it matters: a damped solution is an Euler solution on the Euler clock. This is the
direction of the lifespan criterion from a damped solution to an Euler solution.
Proof idea: `DampedEulerSobolevOn.timeChange` with `θ = t(s)`, the amplitude `a = e^{κ t(s)}`
and the new damping `μ = 0`; here `a' = κ a²`. -/
theorem DampedEulerSobolevOn.toEuler {κ : ℝ} {I J : Set ℝ} {u₀ : ℝ³ → ℝ³} {w : ℝ³ → ℝ → ℝ³}
    {q : ℝ³ → ℝ → ℝ} (h : DampedEulerSobolevOn κ I u₀ w q) (hJ : ∀ s ∈ J, κ * s < 1)
    (hθ : MapsTo (dampedTime κ) J I) :
    EulerSobolevExistenceAndSmoothnessR3On J u₀
      (fun x s ↦ Real.exp (κ * dampedTime κ s) • w x (dampedTime κ s))
      (fun x s ↦ Real.exp (κ * dampedTime κ s) ^ 2 * q x (dampedTime κ s)) := by
  have hθc : ContinuousOn (dampedTime κ) J := fun s hs ↦
    (hasDerivAt_dampedTime (hJ s hs)).continuousAt.continuousWithinAt
  have hθi : MapsTo (dampedTime κ) (interior J) (interior I) :=
    mapsTo_interior_of_inverse (θ := dampedTime κ) (τ := eulerTime κ) isOpen_univ
      (continuous_eulerTime κ).continuousOn (mapsTo_univ _ _)
      (fun t _ ↦ dampedTime_eulerTime κ t) (fun s hs ↦ eulerTime_dampedTime (hJ s hs)) hθ
  have key := h.timeChange (μ := 0) (a := fun s ↦ Real.exp (κ * dampedTime κ s)) hθ hθi
    (dampedTime_zero_right κ) hθc ((continuousOn_const (c := κ)).mul hθc).rexp
    (fun s hs ↦ hasDerivAt_dampedTime (hJ s (interior_subset hs)))
    (fun s hs ↦ ((hasDerivAt_dampedTime (hJ s (interior_subset hs))).const_mul κ).exp.congr_deriv
      (by ring))
  simp only [dampedTime_zero_right, mul_zero, Real.exp_zero, one_smul] at key
  exact dampedEulerSobolevOn_zero.1 key

/-- **From the Euler equations to the damped equations.** For every Euler solution `(v, p)` on
`I`, every real `κ`, and every time set `J` whose Euler times `τ(t)` lie in `I`, the fields
`e^{-κ t} v(x, τ(t))`, `e^{-2 κ t} p(x, τ(t))` solve the equations with damping `κ` on `J` from
the same datum.

Why it matters: an Euler solution gives a damped solution on the damped clock. With
`DampedEulerSobolevOn.toEuler` the two existence questions are equivalent.
Proof idea: `DampedEulerSobolevOn.timeChange` for the Euler solution, which has damping `0`,
with `θ = τ`, the amplitude `a = e^{-κ t}` and the new damping `κ`; here `a' = -κ a`. -/
theorem DampedEulerSobolevOn.ofEuler {I J : Set ℝ} {u₀ : ℝ³ → ℝ³} {v : ℝ³ → ℝ → ℝ³}
    {p : ℝ³ → ℝ → ℝ} (κ : ℝ) (h : EulerSobolevExistenceAndSmoothnessR3On I u₀ v p)
    (hθ : MapsTo (eulerTime κ) J I) :
    DampedEulerSobolevOn κ J u₀ (fun x t ↦ Real.exp (-(κ * t)) • v x (eulerTime κ t))
      (fun x t ↦ Real.exp (-(κ * t)) ^ 2 * p x (eulerTime κ t)) := by
  have hθi : MapsTo (eulerTime κ) (interior J) (interior I) :=
    mapsTo_interior_of_inverse (θ := eulerTime κ) (τ := dampedTime κ) (D := {s | κ * s < 1})
      (isOpen_lt (continuous_const.mul continuous_id') continuous_const)
      (fun s hs ↦ (hasDerivAt_dampedTime hs).continuousAt.continuousWithinAt)
      (fun t _ ↦ mul_eulerTime_lt_one κ t) (fun s hs ↦ eulerTime_dampedTime hs)
      (fun t _ ↦ dampedTime_eulerTime κ t) hθ
  have key := (dampedEulerSobolevOn_zero.2 h).timeChange (μ := κ)
    (a := fun t ↦ Real.exp (-(κ * t))) hθ hθi (eulerTime_zero_right κ)
    (continuous_eulerTime κ).continuousOn
    (fun t _ ↦ (hasDerivAt_exp_neg_mul κ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_eulerTime κ t)
    (fun t _ ↦ (hasDerivAt_exp_neg_mul κ t).congr_deriv (by ring))
  simp only [mul_zero, neg_zero, Real.exp_zero, one_smul] at key
  exact key

/-- **Amplitude scaling.** For every solution `(w, q)` with damping `κ` on `I` from the datum
`u₀`, every `c ≠ 0` and every time set `J` with `c J ⊆ I`, the fields `c w(x, c s)`,
`c² q(x, c s)` solve the equations with damping `c κ` on `J` from the datum `c u₀`.

Why it matters: multiplying the datum by `c` multiplies the damping rate by `c` and divides the
times by `c`. This reduces the data `c u₀` to the datum `u₀`.
Proof idea: `DampedEulerSobolevOn.timeChange` with `θ(s) = c s` and the constant amplitude
`a = c`; here `a' = 0 = κ c² - (c κ) c`. -/
theorem DampedEulerSobolevOn.scale {κ c : ℝ} {I J : Set ℝ} {u₀ : ℝ³ → ℝ³} {w : ℝ³ → ℝ → ℝ³}
    {q : ℝ³ → ℝ → ℝ} (h : DampedEulerSobolevOn κ I u₀ w q) (hc : c ≠ 0)
    (hθ : MapsTo (fun s ↦ c * s) J I) :
    DampedEulerSobolevOn (c * κ) J (c • u₀) (fun x s ↦ c • w x (c * s))
      (fun x s ↦ c ^ 2 * q x (c * s)) := by
  have hθi : MapsTo (fun s ↦ c * s) (interior J) (interior I) :=
    mapsTo_interior_of_inverse (θ := fun s ↦ c * s) (τ := fun t ↦ c⁻¹ * t) isOpen_univ
      (continuous_const.mul continuous_id').continuousOn (mapsTo_univ _ _)
      (fun t _ ↦ mul_inv_cancel_left₀ hc t) (fun s _ ↦ inv_mul_cancel_left₀ hc s) hθ
  exact h.timeChange (μ := c * κ) (a := fun _ ↦ c) hθ hθi (mul_zero c)
    (continuous_const.mul continuous_id').continuousOn continuousOn_const
    (fun s _ ↦ hasDerivAt_const_mul c) (fun s _ ↦ (hasDerivAt_const s c).congr_deriv (by ring))

/-- **Amplitude scaling of the Euler equations.** For every Euler solution `(v, p)` on `I` from
the datum `u₀`, every `c ≠ 0` and every time set `J` with `c J ⊆ I`, the fields `c v(x, c s)`,
`c² p(x, c s)` solve the Euler equations on `J` from the datum `c u₀`.

Why it matters: for `c > 0` the Euler lifespan of `c u₀` is `1 / c` times that of `u₀`; the
threshold `κ T* = c` of the damped problem comes from this.
Proof idea: `DampedEulerSobolevOn.scale` with `κ = 0`. -/
theorem EulerSobolevExistenceAndSmoothnessR3On.scale {c : ℝ} {I J : Set ℝ} {u₀ : ℝ³ → ℝ³}
    {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ} (h : EulerSobolevExistenceAndSmoothnessR3On I u₀ v p)
    (hc : c ≠ 0) (hθ : MapsTo (fun s ↦ c * s) J I) :
    EulerSobolevExistenceAndSmoothnessR3On J (c • u₀) (fun x s ↦ c • v x (c * s))
      (fun x s ↦ c ^ 2 * p x (c * s)) := by
  have key := (dampedEulerSobolevOn_zero.2 h).scale hc hθ
  rw [mul_zero] at key
  exact dampedEulerSobolevOn_zero.1 key

/-! ### The damped fields of an Euler solution -/

/-- The velocity `e^{-κ t} c v(x, c τ(t))` of the damped equations made from an Euler velocity
`v`, a factor `c` and the damping rate `κ`. -/
def dampedVelocity (κ c : ℝ) (v : ℝ³ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) : ℝ³ :=
  Real.exp (-(κ * t)) • c • v x (c * eulerTime κ t)

/-- The pressure `e^{-2 κ t} c² p(x, c τ(t))` of the damped equations made from an Euler pressure
`p`, a factor `c` and the damping rate `κ`. -/
def dampedPressure (κ c : ℝ) (p : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ :=
  Real.exp (-(κ * t)) ^ 2 * (c ^ 2 * p x (c * eulerTime κ t))

/-- **The damped fields solve the damped equations.** For every Euler solution `(v, p)` on `I`
from the datum `u₀`, every `c ≠ 0`, every real `κ` and every time set `J` with `c τ(J) ⊆ I`, the
fields `dampedVelocity κ c v`, `dampedPressure κ c p` solve the equations with damping `κ` on `J`
from the datum `c u₀`.

Why it matters: it gives the explicit damped solution from `c u₀` whose norms and energy the
theorems `EulerSingularity.damped_blowup` and `EulerSingularity.damped_global` describe.
Proof idea: scale the Euler solution by `c`
(`EulerSobolevExistenceAndSmoothnessR3On.scale`), then pass to the damped clock
(`DampedEulerSobolevOn.ofEuler`). -/
theorem EulerSobolevExistenceAndSmoothnessR3On.damped {c : ℝ} {I J : Set ℝ} {u₀ : ℝ³ → ℝ³}
    {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ} (h : EulerSobolevExistenceAndSmoothnessR3On I u₀ v p)
    (hc : c ≠ 0) (κ : ℝ) (hJ : MapsTo (fun t ↦ c * eulerTime κ t) J I) :
    DampedEulerSobolevOn κ J (c • u₀) (dampedVelocity κ c v) (dampedPressure κ c p) :=
  DampedEulerSobolevOn.ofEuler κ (h.scale hc (J := eulerTime κ '' J) (by
    rintro _ ⟨t, ht, rfl⟩
    exact hJ ht)) fun _ ht ↦ mem_image_of_mem _ ht

/-- **The energy of the damped velocity.** For every field `v`: the energy of
`dampedVelocity κ c v` at time `t` is `e^{-2 κ t} c²` times the energy of `v` at the Euler time
`c τ(t)`. -/
theorem integral_norm_sq_dampedVelocity (κ c : ℝ) (v : ℝ³ → ℝ → ℝ³) (t : ℝ) :
    ∫ x, ‖dampedVelocity κ c v x t‖ ^ 2 =
      Real.exp (-(κ * t)) ^ 2 * (c ^ 2 * ∫ x, ‖v x (c * eulerTime κ t)‖ ^ 2) := by
  simp only [dampedVelocity]
  rw [integral_norm_sq_const_smul, integral_norm_sq_const_smul]

/-- If a homogeneous norm `N` of the slices of `v` blows up at `S > 0`, then for `c > 0` and
`κ S < c` it blows up for `dampedVelocity κ c v` at the time `-log (1 - κ S / c) / κ`. -/
theorem NormBlowupAt.damped {N : (ℝ³ → ℝ³) → ℝ≥0∞}
    (hN : ∀ (c : ℝ) (f : ℝ³ → ℝ³), N (c • f) = ENNReal.ofReal |c| * N f) {v : ℝ³ → ℝ → ℝ³}
    {S c κ : ℝ} (h : NormBlowupAt N v S) (hS : 0 < S) (hc : 0 < c) (hκ : κ * S < c) :
    NormBlowupAt N (dampedVelocity κ c v) (dampedTime κ (S / c)) :=
  (h.timeChange hN (TimeChange.scale hS hc)).timeChange hN
    (TimeChange.damped (div_pos hS hc) (mul_div_lt_one hc hκ))

/-- If `v` is singular at `S > 0` in the sense of `SingularAt`, then for `c > 0` and `κ S < c`
the field `dampedVelocity κ c v` is singular at the time `-log (1 - κ S / c) / κ`. -/
theorem SingularAt.damped {v : ℝ³ → ℝ → ℝ³} {S c κ : ℝ} (h : SingularAt v S) (hS : 0 < S)
    (hc : 0 < c) (hκ : κ * S < c) :
    SingularAt (dampedVelocity κ c v) (dampedTime κ (S / c)) :=
  (h.timeChange (TimeChange.scale hS hc)).timeChange
    (TimeChange.damped (div_pos hS hc) (mul_div_lt_one hc hκ))

/-! ### Existence on a time interval -/

/-- For every datum `u₀`, every real `κ` and every `T`: the equations with damping `κ` have a
solution in the class on `[0, T]` exactly when the Euler equations have one on `[0, τ(T)]`. For
`T < 0` both time sets are empty and both sides hold; for `T = 0` both sides say that `u₀` is in
the class at time zero.

Why it matters: existence for the damped equations on `[0, T]` is existence for the Euler
equations on `[0, τ(T)]`, for every datum. The lifespan criterion follows from it.
Proof idea: `DampedEulerSobolevOn.toEuler` in one direction and `DampedEulerSobolevOn.ofEuler`
in the other; the two clocks map `[0, T]` and `[0, τ(T)]` onto each other. -/
theorem exists_dampedEuler_iff_exists_euler (κ : ℝ) (u₀ : ℝ³ → ℝ³) (T : ℝ) :
    (∃ w q, DampedEulerSobolevOn κ (Icc 0 T) u₀ w q) ↔
      ∃ v p, EulerSobolevExistenceAndSmoothnessR3On (Icc 0 (eulerTime κ T)) u₀ v p := by
  constructor
  · rintro ⟨w, q, h⟩
    have hJ : ∀ s ∈ Icc 0 (eulerTime κ T), κ * s < 1 := fun s hs ↦
      mul_lt_one_of_le (mul_eulerTime_lt_one κ T) hs.1 hs.2
    exact ⟨_, _, h.toEuler hJ fun s hs ↦ ⟨dampedTime_nonneg (hJ s hs) hs.1,
      not_lt.1 fun hlt ↦ not_lt.2 hs.2 ((eulerTime_lt_iff (hJ s hs) T).2 hlt)⟩⟩
  · rintro ⟨v, p, h⟩
    exact ⟨_, _, DampedEulerSobolevOn.ofEuler κ h (J := Icc 0 T) fun t ht ↦
      ⟨eulerTime_nonneg κ ht.1, (strictMono_eulerTime κ).monotone ht.2⟩⟩

/-- For every datum `u₀`, every `c > 0`, every real `κ` and every `T`: the equations with damping
`c κ` have a solution in the class on `[0, T]` from `c u₀` exactly when the equations with
damping `κ` have one on `[0, c T]` from `u₀`. -/
theorem exists_dampedEuler_smul_iff {c : ℝ} (hc : 0 < c) (κ : ℝ) (u₀ : ℝ³ → ℝ³) (T : ℝ) :
    (∃ w q, DampedEulerSobolevOn (c * κ) (Icc 0 T) (c • u₀) w q) ↔
      ∃ w q, DampedEulerSobolevOn κ (Icc 0 (c * T)) u₀ w q := by
  constructor
  · rintro ⟨w, q, h⟩
    have key := h.scale (c := c⁻¹) (inv_ne_zero hc.ne') (J := Icc 0 (c * T)) fun s hs ↦
      ⟨mul_nonneg (inv_nonneg.2 hc.le) hs.1,
        (mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.2 hc.le)).trans_eq
          (inv_mul_cancel_left₀ hc.ne' T)⟩
    rw [inv_mul_cancel_left₀ hc.ne', inv_smul_smul₀ hc.ne'] at key
    exact ⟨_, _, key⟩
  · rintro ⟨w, q, h⟩
    exact ⟨_, _, h.scale hc.ne' (J := Icc 0 T) fun s hs ↦
      ⟨mul_nonneg hc.le hs.1, mul_le_mul_of_nonneg_left hs.2 hc.le⟩⟩

/-- **The lifespan criterion.** Let `u₀` be a datum whose Euler solutions in the class exist on
`[0, T]`, `T > 0`, exactly for `T < T*`. Then for every `c > 0`, every real `κ` and every
`T > 0` the equations with damping `κ` have a solution in the class on `[0, T]` from the datum
`c u₀` exactly when `c τ(T) < T*`.

Why it matters: for a datum with a known Euler lifespan it decides existence with damping on
every interval by one inequality. For `κ > 0` the clock `τ` stays below `1 / κ`, so for
`κ T* ≥ c` the inequality holds for every `T`.
Proof idea: `exists_dampedEuler_iff_exists_euler` moves the question to the Euler equations on
`[0, τ(T)]`, the amplitude scaling (`exists_dampedEuler_smul_iff` at `κ = 0`) moves it to the
datum `u₀` on `[0, c τ(T)]`, and the hypothesis on the Euler lifespan answers it. -/
theorem exists_dampedEuler_smul_iff_lt {u₀ : ℝ³ → ℝ³} {Tstar : ℝ}
    (hT : ∀ T : ℝ, 0 < T →
      ((∃ v p, EulerSobolevExistenceAndSmoothnessR3On (Icc 0 T) u₀ v p) ↔ T < Tstar))
    {c : ℝ} (hc : 0 < c) (κ : ℝ) {T : ℝ} (hTpos : 0 < T) :
    (∃ w q, DampedEulerSobolevOn κ (Icc 0 T) (c • u₀) w q) ↔ c * eulerTime κ T < Tstar := by
  rw [exists_dampedEuler_iff_exists_euler,
    ← hT (c * eulerTime κ T) (mul_pos hc (eulerTime_pos κ hTpos))]
  have h := exists_dampedEuler_smul_iff hc 0 u₀ (eulerTime κ T)
  simp only [mul_zero, dampedEulerSobolevOn_zero] at h
  exact h

/-- **The lifespan with damping.** Let `u₀` be a datum whose Euler solutions in the class exist
on `[0, T]`, `T > 0`, exactly for `T < T*`. Then for every `c > 0`, every real `κ` with
`κ T* < c` and every `T > 0` the equations with damping `κ` have a solution in the class on
`[0, T]` from the datum `c u₀` exactly when `T < -log (1 - κ T* / c) / κ` (`T < T* / c` for
`κ = 0`). -/
theorem exists_dampedEuler_smul_iff_lt_dampedTime {u₀ : ℝ³ → ℝ³} {Tstar : ℝ}
    (hT : ∀ T : ℝ, 0 < T →
      ((∃ v p, EulerSobolevExistenceAndSmoothnessR3On (Icc 0 T) u₀ v p) ↔ T < Tstar))
    {c : ℝ} (hc : 0 < c) {κ : ℝ} (hκ : κ * Tstar < c) {T : ℝ} (hTpos : 0 < T) :
    (∃ w q, DampedEulerSobolevOn κ (Icc 0 T) (c • u₀) w q) ↔
      T < dampedTime κ (Tstar / c) := by
  rw [exists_dampedEuler_smul_iff_lt hT hc κ hTpos,
    ← eulerTime_lt_iff (mul_div_lt_one hc hκ) T, lt_div_iff₀' hc]

/-! ### The blowup theorem with damping -/

/-- The statements of the two Euler theorems of this repository,
`exists_compact_smooth_euler_singularity` and `exists_compact_smooth_euler_gradient_blowup`,
except the last clause of the first one (no global solution in the class
`EulerExistenceAndSmoothnessR3`), about one datum `u₀`, one time `T* > 0` and one solution
`(v, p)`: `(v, p)` solves the Euler equations in the class on `[0, T*)` from `u₀`; the energy of
`v` on `[0, T*)` is the energy of `u₀` (the Euler theorem states a bound; the repository proves
the conservation law); solutions in the class exist on `[0, T]`, `T > 0`, exactly for `T < T*`; `v`
is singular at `T*` in the sense of `SingularAt`; and the supremum norm of the gradient of `v`
blows up at `T*`. The conditions on `u₀` and the bound `T* ≤ 1` of those theorems are not part
of the structure. -/
structure EulerSingularity (u₀ : ℝ³ → ℝ³) (Tstar : ℝ) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) :
    Prop where
  /-- The singular time is positive. -/
  pos : 0 < Tstar
  /-- `(v, p)` solves the Euler equations in the class on `[0, T*)` from `u₀`. -/
  solution : EulerSobolevExistenceAndSmoothnessR3On (Ico 0 Tstar) u₀ v p
  /-- The energy of `v` at every time before `T*` is the energy of `u₀`. -/
  energy : ∀ t ∈ Ico (0 : ℝ) Tstar, ∫ x, ‖v x t‖ ^ 2 = ∫ x, ‖u₀ x‖ ^ 2
  /-- Euler solutions in the class from `u₀` exist on `[0, T]`, `T > 0`, exactly for `T < T*`. -/
  lifespan : ∀ T : ℝ, 0 < T →
    ((∃ w q, EulerSobolevExistenceAndSmoothnessR3On (Icc 0 T) u₀ w q) ↔ T < Tstar)
  /-- The `C¹` norm and the vorticity integral of `v` are singular at `T*`. -/
  singular : SingularAt v Tstar
  /-- The supremum norm of the gradient of `v` blows up at `T*`. -/
  gradient : NormBlowupAt gradientNorm v Tstar

open ComparatorBridge EulerPacketInduction in
/-- **The Euler theorems of level 6 for one solution.** There are a smooth, divergence-free,
compactly supported, nonzero initial velocity `u₀`, a time `T* ≤ 1` and an Euler solution
`(v, p)` with `EulerSingularity u₀ T* v p`. This is the joint form of
`exists_compact_smooth_euler_singularity`, except its last clause, and
`exists_compact_smooth_euler_gradient_blowup`, with the conservation of energy in place of the
energy bound. It is about one datum.

Why it matters: the theorems on damping are stated for every Euler singularity; this shows
that there is one, so they are not empty.
Proof idea: the lemmas from which those two theorems are assembled, which are about the maximal
solution of the datum of level 6, and the conservation of energy of that solution. -/
theorem exists_eulerSingularity :
    ∃ (u₀ : ℝ³ → ℝ³) (Tstar : ℝ) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      InitialVelocityConditionDecay u₀ ∧ HasCompactSupport u₀ ∧ u₀ ≠ 0 ∧ Tstar ≤ 1 ∧
      EulerSingularity u₀ Tstar v p := by
  have hen (t : ℝ) (ht : t ∈ Ico 0 lifespan.duration) :
      ∫ x, ‖maximalVelocityExtension lifespan x t‖ ^ 2 = ∫ x, ‖initialDatum.field x‖ ^ 2 :=
    (maximalVelocityExtension_energy lifespan t ht).trans
      ((maximalVelocityExtension_energy lifespan 0 ⟨le_rfl, lifespan.duration_pos⟩).symm.trans
        (integral_congr_ae (Eventually.of_forall fun x ↦ congrArg (fun a : ℝ³ ↦ ‖a‖ ^ 2)
          ((maximal_sobolevSolution lifespan).initial_condition x))))
  exact ⟨initialDatum.field, lifespan.duration, maximalVelocityExtension lifespan,
    maximalPressureExtension lifespan,
    initialVelocityConditionDecay_of_compact initialDatum.field initialDatum.smooth
      initialDatum_compact initialDatum_divergence,
    initialDatum_compact, initialDatum_nonzero, lifespan_le_one, lifespan.duration_pos,
    maximal_sobolevSolution lifespan, hen, fun T hT ↦ maximal_sobolev_existence_iff lifespan T hT,
    ⟨⟨fun T hT ↦ maximalVelocityExtension_c1_locally_bounded lifespan T hT.1 hT.2,
        maximalVelocityExtension_c1_limsup lifespan⟩,
      fun T hT ↦ maximalVelocityExtension_vorticity_locally_integrable lifespan T hT.1 hT.2,
      maximalVelocityExtension_vorticity_integral lifespan⟩,
    ⟨fun T hT ↦ maximalVelocityExtension_gradient_locally_bounded lifespan T hT.1 hT.2,
      maximalVelocityExtension_gradient_limsup lifespan⟩⟩

/-- **The energy law with damping.** For every Euler singularity, every `c > 0`, every real `κ`
and every time `t ≥ 0` with `c τ(t) < T*`, the energy of `dampedVelocity κ c v` at time `t` is
`e^{-2 κ t}` times the energy of the datum `c u₀`.

Why it matters: for `κ > 0` the energy of the damped solution decays like `e^{-2 κ t}` as long
as the solution is defined. A decaying energy does not prevent the breakdown.
Proof idea: `integral_norm_sq_dampedVelocity` and the conservation of energy of the Euler
solution. -/
theorem EulerSingularity.energy_damped {u₀ : ℝ³ → ℝ³} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    {Tstar c κ t : ℝ} (h : EulerSingularity u₀ Tstar v p) (hc : 0 < c) (ht : 0 ≤ t)
    (hlt : c * eulerTime κ t < Tstar) :
    ∫ x, ‖dampedVelocity κ c v x t‖ ^ 2 = Real.exp (-(κ * t)) ^ 2 * ∫ x, ‖c • u₀ x‖ ^ 2 := by
  rw [integral_norm_sq_dampedVelocity,
    h.energy (c * eulerTime κ t) ⟨mul_nonneg hc.le (eulerTime_nonneg κ ht), hlt⟩,
    integral_norm_sq_const_smul]

/-- **Finite-time singularity with weak damping.** For every Euler singularity `(u₀, T*, v, p)`,
every `c > 0` and every real `κ` with `κ T* < c`, with `T_κ = -log (1 - κ T* / c) / κ`
(`T_0 = T* / c`): `T_κ > 0`; the fields `dampedVelocity κ c v`, `dampedPressure κ c p` solve the
equations with damping `κ` in the class on `[0, T_κ)` from the datum `c u₀`; this velocity is
singular at `T_κ` in the sense of `SingularAt` and the supremum norm of its gradient blows up at
`T_κ`; solutions in the class from `c u₀` exist on `[0, T]`, `T > 0`, exactly for `T < T_κ`; and
none exists on `[0, ∞)`.

Why it matters: for a damping rate below `c / T*` the damped flow from `c u₀` breaks down at
the explicit time `T_κ`, with the same description of the singularity as the Euler flow.
Proof idea: `EulerSobolevExistenceAndSmoothnessR3On.damped` gives the solution,
`SingularAt.damped` and `NormBlowupAt.damped` carry the singularity over, and
`exists_dampedEuler_smul_iff_lt_dampedTime` gives the lifespan. A solution on `[0, ∞)` would be
a solution on `[0, T_κ]`. -/
theorem EulerSingularity.damped_blowup {u₀ : ℝ³ → ℝ³} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    {Tstar c κ : ℝ} (h : EulerSingularity u₀ Tstar v p) (hc : 0 < c) (hκ : κ * Tstar < c) :
    0 < dampedTime κ (Tstar / c) ∧
      DampedEulerSobolevOn κ (Ico 0 (dampedTime κ (Tstar / c))) (c • u₀)
        (dampedVelocity κ c v) (dampedPressure κ c p) ∧
      SingularAt (dampedVelocity κ c v) (dampedTime κ (Tstar / c)) ∧
      NormBlowupAt gradientNorm (dampedVelocity κ c v) (dampedTime κ (Tstar / c)) ∧
      (∀ T : ℝ, 0 < T → ((∃ w q, DampedEulerSobolevOn κ (Icc 0 T) (c • u₀) w q) ↔
        T < dampedTime κ (Tstar / c))) ∧
      ¬ ∃ w q, DampedEulerSobolevOn κ (Ici 0) (c • u₀) w q := by
  have hκ' : κ * (Tstar / c) < 1 := mul_div_lt_one hc hκ
  have hTκ : 0 < dampedTime κ (Tstar / c) := dampedTime_pos hκ' (div_pos h.pos hc)
  have hiff (T : ℝ) (hT : 0 < T) :=
    exists_dampedEuler_smul_iff_lt_dampedTime h.lifespan hc hκ hT
  exact ⟨hTκ, h.solution.damped hc.ne' κ fun t ht ↦
      ⟨mul_nonneg hc.le (eulerTime_nonneg κ ht.1),
        (lt_div_iff₀' hc).1 ((eulerTime_lt_iff hκ' t).2 ht.2)⟩,
    h.singular.damped h.pos hc hκ, h.gradient.damped gradientNorm_const_smul h.pos hc hκ, hiff,
    fun ⟨w, q, hw⟩ ↦ lt_irrefl _ ((hiff _ hTκ).1 ⟨w, q, hw.mono Icc_subset_Ici_self⟩)⟩

/-- **Global solution with strong damping.** For every Euler singularity `(u₀, T*, v, p)`, every
`c > 0` and every real `κ` with `κ T* ≥ c`: the fields `dampedVelocity κ c v`,
`dampedPressure κ c p` solve the equations with damping `κ` in the class on `[0, ∞)` from the
datum `c u₀`. If `κ T* > c`, the `C¹` norm of this velocity is bounded and its vorticity integral
is finite on `[0, ∞)`. If `κ T* = c`, its vorticity integral over `[0, ∞)` is infinite.

Why it matters: a damping rate of at least `c / T*` gives a solution for all time: the Euler
clock of the damped flow never reaches the singular time.
Proof idea: for `κ T* ≥ c` the times `c τ(t)` stay below `T*`. The supremum over `[0, ∞)` and
the vorticity integral of the damped velocity are bounded by, respectively equal to, those of
the scaled Euler field over `[0, 1 / κ]` and `[0, 1 / κ)` (`iSup_damped_le`,
`lintegral_damped`). The time `1 / κ` is before the scaled singular time `T* / c` if
`κ T* > c`, and equal to it if `κ T* = c`. -/
theorem EulerSingularity.damped_global {u₀ : ℝ³ → ℝ³} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    {Tstar c κ : ℝ} (h : EulerSingularity u₀ Tstar v p) (hc : 0 < c) (hκ : c ≤ κ * Tstar) :
    DampedEulerSobolevOn κ (Ici 0) (c • u₀) (dampedVelocity κ c v) (dampedPressure κ c p) ∧
      (c < κ * Tstar → (⨆ t ∈ Ici (0 : ℝ), velocityC1Norm (dampedVelocity κ c v · t)) < ⊤ ∧
        (∫⁻ t in Ici (0 : ℝ), vorticityNorm (dampedVelocity κ c v · t)) < ⊤) ∧
      (κ * Tstar = c → (∫⁻ t in Ici (0 : ℝ), vorticityNorm (dampedVelocity κ c v · t)) = ⊤) := by
  have hκpos : 0 < κ := pos_of_le_mul hc h.pos hκ
  have hs2 : SingularAt (fun x s ↦ c • v x (c * s)) (Tstar / c) :=
    h.singular.timeChange (TimeChange.scale h.pos hc)
  have hint : (∫⁻ t in Ici (0 : ℝ), vorticityNorm (dampedVelocity κ c v · t)) =
      ∫⁻ s in Ico (0 : ℝ) κ⁻¹, vorticityNorm (fun x ↦ c • v x (c * s)) :=
    lintegral_damped vorticityNorm_const_smul (fun x s ↦ c • v x (c * s)) hκpos
  refine ⟨h.solution.damped hc.ne' κ fun t ht ↦
    ⟨mul_nonneg hc.le (eulerTime_nonneg κ (mem_Ici.1 ht)), mul_eulerTime_lt hc h.pos hκ t⟩,
    fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · have h1 : κ⁻¹ ∈ Ioo 0 (Tstar / c) := by
      refine ⟨inv_pos.2 hκpos, ?_⟩
      rw [lt_div_iff₀ hc, inv_mul_lt_iff₀ hκpos]
      exact hlt
    refine ⟨(iSup_damped_le velocityC1Norm_const_smul (fun x s ↦ c • v x (c * s)) hκpos).trans_lt
      (hs2.c1.bounded κ⁻¹ h1), ?_⟩
    rw [hint]
    exact hs2.vorticity_integrable κ⁻¹ h1
  · have h1 : κ⁻¹ = Tstar / c := by
      rw [← heq, eq_div_iff (mul_pos hκpos h.pos).ne']
      exact inv_mul_cancel_left₀ hκpos.ne' Tstar
    rw [hint, h1]
    exact hs2.vorticity_integral

/-- **Unforced blowup of the Euler equations with linear damping, for the positive multiples of
one datum.** There are a smooth, divergence-free, compactly supported, nonzero initial velocity
`u₀` and a time `0 < T* ≤ 1` such that for every factor `c > 0` and every real damping rate `κ`:

* for `T > 0`, the Euler equations with damping `κ` have a solution in the Sobolev class
  `DampedEulerSobolevOn` on `[0, T]` from the datum `c u₀` exactly when `c τ(T) < T*`, with
  `τ(T) = (1 - e^{-κ T}) / κ` (`τ(T) = T` for `κ = 0`);
* if `κ T* < c`, the time `T_κ = -log (1 - κ T* / c) / κ` (`T_0 = T* / c`) is positive, a
  solution exists on `[0, T]`, `T > 0`, exactly when `T < T_κ`, none exists on `[0, ∞)`, and
  there is a solution `(w, q)` on `[0, T_κ)` such that `w` is singular at `T_κ` in the sense of
  `SingularAt` (the `C¹` norm is bounded and the vorticity integral is finite on `[0, T']`,
  `T' < T_κ`; the upper limit of the `C¹` norm as `t ↑ T_κ` and the vorticity integral over
  `[0, T_κ)` are infinite), the supremum norm of the gradient of `w` blows up at `T_κ`, and the
  energy of `w` at time `t` is `e^{-2 κ t}` times the energy of `c u₀`;
* if `κ T* ≥ c`, there is a solution `(w, q)` on `[0, ∞)` whose energy at time `t` is
  `e^{-2 κ t}` times the energy of `c u₀`; for `κ T* > c` the `C¹` norm of `w` is bounded and
  its vorticity integral is finite on `[0, ∞)`; for `κ T* = c` its vorticity integral over
  `[0, ∞)` is infinite.

This is one initial velocity with all its positive multiples, and every real `κ`: the theorems
`EulerSingularity.damped_blowup`, `EulerSingularity.damped_global` and
`EulerSingularity.energy_damped` for the Euler singularity of this repository
(`exists_eulerSingularity`). The statements about norms and energy are about one solution for
each `c` and `κ`.

Why it matters: a dissipation of order zero in place of the viscosity does not prevent the
breakdown of the unforced Euler flow of level 6, and the threshold of the damping rate is
exact: the lifespan from `c u₀` is finite exactly when `κ < c / T*`. The statement is a change
of amplitude and of time applied to the Euler theorems.
Proof idea: take the Euler singularity of `exists_eulerSingularity`. The first item is
`exists_dampedEuler_smul_iff_lt`, the second `EulerSingularity.damped_blowup`, the third
`EulerSingularity.damped_global`, and the energy law is `EulerSingularity.energy_damped`. -/
@[answers unforced : family]
theorem exists_dampedEuler_family :
    ∃ (u₀ : ℝ³ → ℝ³) (Tstar : ℝ),
      InitialVelocityConditionDecay u₀ ∧ HasCompactSupport u₀ ∧ u₀ ≠ 0 ∧ 0 < Tstar ∧
      Tstar ≤ 1 ∧
      ∀ c : ℝ, 0 < c → ∀ κ : ℝ,
        (∀ T : ℝ, 0 < T → ((∃ w q, DampedEulerSobolevOn κ (Icc 0 T) (c • u₀) w q) ↔
          c * eulerTime κ T < Tstar)) ∧
        (κ * Tstar < c → 0 < dampedTime κ (Tstar / c) ∧
          (∀ T : ℝ, 0 < T → ((∃ w q, DampedEulerSobolevOn κ (Icc 0 T) (c • u₀) w q) ↔
            T < dampedTime κ (Tstar / c))) ∧
          (¬ ∃ w q, DampedEulerSobolevOn κ (Ici 0) (c • u₀) w q) ∧
          ∃ w q, DampedEulerSobolevOn κ (Ico 0 (dampedTime κ (Tstar / c))) (c • u₀) w q ∧
            SingularAt w (dampedTime κ (Tstar / c)) ∧
            NormBlowupAt gradientNorm w (dampedTime κ (Tstar / c)) ∧
            ∀ t ∈ Ico 0 (dampedTime κ (Tstar / c)),
              ∫ x, ‖w x t‖ ^ 2 = Real.exp (-(κ * t)) ^ 2 * ∫ x, ‖c • u₀ x‖ ^ 2) ∧
        (c ≤ κ * Tstar → ∃ w q, DampedEulerSobolevOn κ (Ici 0) (c • u₀) w q ∧
          (∀ t ∈ Ici (0 : ℝ),
            ∫ x, ‖w x t‖ ^ 2 = Real.exp (-(κ * t)) ^ 2 * ∫ x, ‖c • u₀ x‖ ^ 2) ∧
          (c < κ * Tstar → (⨆ t ∈ Ici (0 : ℝ), velocityC1Norm (w · t)) < ⊤ ∧
            (∫⁻ t in Ici (0 : ℝ), vorticityNorm (w · t)) < ⊤) ∧
          (κ * Tstar = c → (∫⁻ t in Ici (0 : ℝ), vorticityNorm (w · t)) = ⊤)) := by
  obtain ⟨u₀, Tstar, v, p, hu, hcpt, hne, hle, h⟩ := exists_eulerSingularity
  refine ⟨u₀, Tstar, hu, hcpt, hne, h.pos, hle, fun c hc κ ↦
    ⟨fun T hT ↦ exists_dampedEuler_smul_iff_lt h.lifespan hc κ hT, fun hκ ↦ ?_, fun hκ ↦ ?_⟩⟩
  · obtain ⟨hpos, hsol, hsing, hgrad, hiff, hno⟩ := h.damped_blowup hc hκ
    exact ⟨hpos, hiff, hno, _, _, hsol, hsing, hgrad, fun t ht ↦ h.energy_damped hc ht.1
      ((lt_div_iff₀' hc).1 ((eulerTime_lt_iff (mul_div_lt_one hc hκ) t).2 ht.2))⟩
  · obtain ⟨hsol, hlt, heq⟩ := h.damped_global hc hκ
    exact ⟨_, _, hsol, fun t ht ↦ h.energy_damped hc (mem_Ici.1 ht)
      (mul_eulerTime_lt hc h.pos hκ t), hlt, heq⟩

end Euler
