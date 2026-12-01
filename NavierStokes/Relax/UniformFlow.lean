/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Relax.LinearFlow
import Questions.NavierStokes

/-!
# Velocities that are constant in space: an unforced blowup from rest, driven by the pressure

## Motivation

Question `unforced` (from Hou's second question; thought experiment `relax`): which clauses of
Theorem 1.1 must be given up for a blowup from rest without a force, in the simplest flow that
has one? This module is a companion of `NavierStokes.Relax.LinearFlow`. It treats the simplest
unforced flow without finite energy, a velocity that is constant in space, and lists the clauses
of Theorem 1.1 that this flow satisfies and those that it does not.

## The idea

A velocity that is constant in space, `u(t, x) = g(t)`, with the pressure
`p(t, x) = -⟪g'(t), x⟫`, has zero residual for every viscosity at every time at which `g` is
differentiable, and zero divergence. It is the fluid at rest seen in an accelerated frame. The
velocity is bounded in space at each time, its gradient is zero, and the pressure grows at most
linearly in space (for a constant `g` it is zero). The field is square integrable at time `t`
only if `g(t) = 0`.

With `g(t) = t e / (1 - t)`, `e ≠ 0` (`ramp e`), the flow starts from rest, is smooth on
`[0, 1) × ℝ³` with the pressure `-⟪e, x⟫ / (1 - t)²`, and its speed, the same at every point,
tends to infinity as `t ↑ 1`. So the clause `SpeedUnboundedAtOne` holds with the meaning it has
for fields that are bounded in space.

What this shows: without the clause on the energy, without the clauses on the supports and with
no condition on the pressure at infinity, a velocity that is bounded in space at each time can
blow up from rest with force zero. The flow exists only because the pressure grows linearly. Of
the clauses of `CandidateProperties ν u p 0 K` three fail, for every compact set `K`: the
supports of the velocity and of the pressure, and the energy (`ramp_fails`). In the periodic
statement of the tree, `NavierStokes.ProblemStatement.CandidateProperties`, the same fields with
force zero satisfy every clause except the periodicity of the pressure (`ramp_periodic`).

## Main results

* **definition** `NavierStokesR3.UniformFlow.velocity g`: the field `u(t, x) = g(t)`.
* **definition** `NavierStokesR3.UniformFlow.pressure g`: the pressure `p(t, x) = -⟪g'(t), x⟫`,
  `g' = deriv g`.
* **definition** `NavierStokesR3.UniformFlow.ramp e`: the function `g(t) = LinearFlow.ramp t • e`,
  which is `t e / (1 - t)` for `t ≠ 1`; its Lean value at `t = 1` is `-e`.

For the family of the velocities `u(t, x) = g(t)`, for every function `g`:

* **family** `NavierStokesR3.UniformFlow.residual_eq_zero`: zero residual for every `ν` at every
  time at which `g` is differentiable. `NavierStokesR3.UniformFlow.spatialDivergence_velocity`:
  zero divergence.
* **family** `NavierStokesR3.UniformFlow.squareIntegrableAtTime_velocity_iff`: square integrable
  at time `t` if and only if `g t = 0`. `NavierStokesR3.UniformFlow.not_tsupport_subset`,
  `NavierStokesR3.UniformFlow.not_tsupport_pressure_subset`: no compact support of the velocity
  where `g t ≠ 0` and of the pressure where `deriv g t ≠ 0`.
* **family** `NavierStokesR3.UniformFlow.unforced`: `LinearFlow.Unforced ν T` for `g` smooth
  near `[0, T)`.

For `g = ramp e` and every vector `e ≠ 0` (one direction and one amplitude for each `e`, one
profile in time):

* **family** `NavierStokesR3.UniformFlow.ramp_blowup`: `LinearFlow.Unforced ν 1` for every
  viscosity `ν`, rest at time `0`, a velocity that is constant in space, a speed that tends to
  infinity as `t ↑ 1`, the clause `SpeedUnboundedAtOne`, no square integrability on `(0, 1)`,
  and the pressure `-⟪e, x⟫ / (1 - t)²`.
* **family** `NavierStokesR3.UniformFlow.ramp_fails`: the three clauses of
  `CandidateProperties ν u p 0 K` that fail, for every compact set `K`.
* **family** `NavierStokesR3.UniformFlow.ramp_periodic`: with force zero, every clause of the
  periodic `NavierStokes.ProblemStatement.CandidateProperties` holds except `pressure_periodic`,
  which fails.

## Relations

* Used here, of `NavierStokes.Relax.LinearFlow`: the class `NavierStokesR3.LinearFlow.Unforced`
  of smooth unforced solutions on `[0, T) × ℝ³`, the amplitude `NavierStokesR3.LinearFlow.ramp`
  with its derivative, its smoothness and its limit (`LinearFlow.hasDerivAt_ramp`,
  `LinearFlow.contDiffOn_ramp`, `LinearFlow.tendsto_ramp`), and
  `NavierStokesR3.LinearFlow.speedUnboundedAtOne_of_tendsto`.
* Companion of `NavierStokesR3.LinearFlow.fromRest_blowup` and
  `NavierStokesR3.LinearFlow.fromRest_fails`. In the flows of `NavierStokes.Relax.LinearFlow` the
  velocity gradient is the matrix `M(t)`; here it is zero at all times and only the speed grows.
* Inside the module: `ramp_blowup` is `unforced` and `speedUnboundedAtOne` for `g = ramp e`;
  `ramp_fails` is `squareIntegrableAtTime_velocity_iff`, `not_tsupport_subset` and
  `not_tsupport_pressure_subset` for `g = ramp e`; `ramp_periodic` uses `ramp_blowup` at
  viscosity one.
* Used later: no module imports this one.

## What stays open

The example is elementary and known, and it does not remove the force from Theorem 1.1.

Nothing here concerns a flow of finite energy. That a pressure which is bounded in space or
periodic forces `g' = 0`, so that a flow of this kind from rest stays at rest, is not proved in
general (for compact support, `not_tsupport_pressure_subset` gives `deriv g t = 0` for every
`g`); `ramp_fails` and `ramp_periodic` show the failure of these clauses for the flow `ramp e`
only. The residual is computed with `deriv g`, which is zero where
`g` is not differentiable; the statements about the residual and the gradient of the pressure
assume that `g` is differentiable at the time in question.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1 and Corollary 10.6: the clauses that this flow satisfies and those that it does not.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace NavierStokesR3

open ProblemStatement
open NavierStokes.ProblemStatement (temporalDerivative spatialDerivative advection
  spatialDivergence spatialLaplacian pressureGradient coordinateVector UnitSpatialPeriodsOn
  CompactFutureTimeSupport)

namespace UniformFlow

/-! ## Velocities that are constant in space and their linear pressure -/

/-- The velocity field `u(t, x) = g(t)`, constant in space. -/
def velocity (g : ℝ → Space) : VelocityField := fun z ↦ g z.1

/-- The pressure `p(t, x) = -⟪g'(t), x⟫`, linear in space, with `g' = deriv g`. -/
def pressure (g : ℝ → Space) : PressureField := fun z ↦ -⟪deriv g z.1, z.2⟫_ℝ

/-- The value of `velocity g` at `(t, x)` is `g t`. -/
@[simp]
theorem velocity_apply (g : ℝ → Space) (t : ℝ) (x : Space) : velocity g (t, x) = g t := rfl

/-- The value of `pressure g` at `(t, x)` is `-⟪deriv g t, x⟫`. -/
theorem pressure_apply (g : ℝ → Space) (t : ℝ) (x : Space) :
    pressure g (t, x) = -⟪deriv g t, x⟫_ℝ := rfl

/-- The spatial derivative of a field that is constant in space is zero, at every time and
every point: the velocity gradient vanishes. -/
theorem spatialDerivative_velocity (g : ℝ → Space) (t : ℝ) (x : Space) :
    spatialDerivative (velocity g) t x = 0 :=
  (hasFDerivAt_const (g t) x).fderiv

/-- The time derivative of `u(t, x) = g(t)` is `g'`, if `g` has the derivative `g'` at `t`. -/
theorem temporalDerivative_velocity {g : ℝ → Space} {g' : Space} {t : ℝ}
    (hg : HasDerivAt g g' t) (x : Space) : temporalDerivative (velocity g) t x = g' :=
  hg.deriv

/-- The gradient of the pressure `-⟪g'(t), x⟫` is `-g'`, if `g` has the derivative `g'` at
`t`. -/
theorem pressureGradient_pressure {g : ℝ → Space} {g' : Space} {t : ℝ}
    (hg : HasDerivAt g g' t) (x : Space) : pressureGradient (pressure g) t x = -g' := by
  rw [← hg.deriv]
  refine ext_inner_left ℝ fun w ↦ ?_
  have h : HasFDerivAt (fun y : Space ↦ pressure g (t, y)) (-(innerSL ℝ (deriv g t))) x :=
    (innerSL ℝ (deriv g t)).hasFDerivAt.neg
  rw [NavierStokes.PeriodicUniqueness.inner_pressureGradient, h.fderiv, neg_apply,
    innerSL_apply_apply, inner_neg_right, real_inner_comm]

/-- **The momentum equation of a velocity that is constant in space, at every viscosity.** For
every `ν`, every function `g` that is differentiable at `t` and every point `x`, the residual of
`u(t, x) = g(t)` with the pressure `-⟪g'(t), x⟫` is zero at `(t, x)`.

Why it matters: every differentiable curve `g` gives a solution without force, so the unforced
equations alone put no bound on the speed.
Proof idea: the transport term and the Laplacian vanish because the velocity gradient is zero,
and the gradient of the pressure is `-g'(t)`, which cancels the time derivative. -/
theorem residual_eq_zero (ν : ℝ) {g : ℝ → Space} {t : ℝ} (hg : DifferentiableAt ℝ g t)
    (x : Space) : navierStokesResidual ν (velocity g) (pressure g) t x = 0 := by
  have hadv : advection (velocity g) t x = 0 := by
    rw [advection, spatialDerivative_velocity, zero_apply]
  have hlap : spatialLaplacian (velocity g) t x = 0 := by
    have h : ∀ i : Fin 3,
        fderiv ℝ (fun y : Space ↦ spatialDerivative (velocity g) t y (coordinateVector i)) x =
          0 := by
      intro i
      simp only [spatialDerivative_velocity, zero_apply]
      exact (hasFDerivAt_const (0 : Space) x).fderiv
    simp [spatialLaplacian, h]
  rw [navierStokesResidual, temporalDerivative_velocity hg.hasDerivAt, hadv, hlap,
    pressureGradient_pressure hg.hasDerivAt]
  simp

/-- A field that is constant in space has zero divergence, for every `g`, at every time and
every point.

Why it matters: it is the incompressibility clause for the flows of this file.
Proof idea: the spatial derivative of the field is zero (`spatialDerivative_velocity`). -/
theorem spatialDivergence_velocity (g : ℝ → Space) (t : ℝ) (x : Space) :
    spatialDivergence (velocity g) t x = 0 := by
  simp [spatialDivergence, spatialDerivative_velocity]

/-! ## The energy and the supports -/

/-- A field that is constant in space is square integrable over `ℝ³` at time `t` if and only if
it vanishes at that time.

Why it matters: a flow of this kind has no finite energy at a time at which it moves, so the
energy clause of Theorem 1.1 fails for it.
Proof idea: a constant is integrable over `ℝ³` only if it is zero, because `ℝ³` has infinite
volume. -/
theorem squareIntegrableAtTime_velocity_iff (g : ℝ → Space) (t : ℝ) :
    SquareIntegrableAtTime (velocity g) t ↔ g t = 0 := by
  have hinf : ¬ IsFiniteMeasure (volume : Measure Space) := fun h ↦ by
    have hlt := h.measure_univ_lt_top
    rw [measure_univ_of_isAddLeftInvariant] at hlt
    exact lt_irrefl _ hlt
  change Integrable (fun _ : Space ↦ ‖g t‖ ^ 2) volume ↔ g t = 0
  rw [integrable_const_iff]
  simp [hinf]

/-- The time slice of a field that is constant in space and does not vanish at time `t` is
supported in no compact set: its support is all of space.

Why it matters: the clause of Theorem 1.1 on the support of the velocity fails at every time at
which such a flow moves.
Proof idea: a compact set that contains the support would be all of `ℝ³`, which is not
compact. -/
theorem not_tsupport_subset {g : ℝ → Space} {t : ℝ} (h : g t ≠ 0) {K : Set Space}
    (hK : IsCompact K) : ¬ tsupport (fun x : Space ↦ velocity g (t, x)) ⊆ K := fun hsub ↦
  hK.ne_univ (eq_univ_of_forall fun _ ↦ hsub (subset_tsupport _ h))

/-- The time slice of the pressure `-⟪g'(t), x⟫` at a time with `deriv g t ≠ 0` is supported in
no compact set.

Why it matters: the clause of Theorem 1.1 on the support of the pressure fails at every time at
which such a flow accelerates.
Proof idea: the pressure does not vanish at the points `c g'(t)` with `c > 0`, and these points
leave every bounded set. -/
theorem not_tsupport_pressure_subset {g : ℝ → Space} {t : ℝ} (h : deriv g t ≠ 0)
    {K : Set Space} (hK : IsCompact K) :
    ¬ tsupport (fun x : Space ↦ pressure g (t, x)) ⊆ K := by
  intro hsub
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hpos : 0 < ‖deriv g t‖ := norm_pos_iff.mpr h
  have hne : ‖deriv g t‖ ≠ 0 := hpos.ne'
  have hc : 0 < (|R| + 1) / ‖deriv g t‖ := div_pos (by positivity) hpos
  have hcx : (|R| + 1) / ‖deriv g t‖ * ‖deriv g t‖ = |R| + 1 := by field
  have hmem : ((|R| + 1) / ‖deriv g t‖) • deriv g t ∈ K := by
    refine hsub (subset_tsupport _ ?_)
    change pressure g (t, ((|R| + 1) / ‖deriv g t‖) • deriv g t) ≠ 0
    rw [pressure_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, neg_ne_zero]
    exact mul_ne_zero hc.ne' (pow_ne_zero 2 hne)
  have hnorm := hR _ hmem
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, hcx] at hnorm
  linarith [le_abs_self R]

/-! ## Smoothness and the clauses of Theorem 1.1 -/

/-- The field `u(t, x) = g(t)` is `C^n` on `U × ℝ³` if `g` is `C^n` on `U`. -/
theorem contDiffOn_velocity {n : WithTop ℕ∞} {U : Set ℝ} {g : ℝ → Space}
    (hg : ContDiffOn ℝ n g U) : ContDiffOn ℝ n (velocity g) (U ×ˢ univ) :=
  hg.comp contDiffOn_fst fun _ hz ↦ hz.1

/-- The pressure `-⟪g'(t), x⟫` is `C^m` on `U × ℝ³` if `U` is open and `g` is `C^n` on `U` with
`m + 1 ≤ n`. -/
theorem contDiffOn_pressure {m n : WithTop ℕ∞} {U : Set ℝ} {g : ℝ → Space}
    (hg : ContDiffOn ℝ n g U) (hU : IsOpen U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (pressure g) (U ×ˢ univ) := by
  have h1 : ContDiffOn ℝ m (fun z : SpaceTime ↦ deriv g z.1) (U ×ˢ univ) :=
    (hg.deriv_of_isOpen hU hmn).comp contDiffOn_fst fun _ hz ↦ hz.1
  have h2 : ContDiffOn ℝ m (fun z : SpaceTime ↦ z.2) (U ×ˢ univ) := contDiffOn_snd
  exact (h1.inner ℝ h2).neg

/-- For every viscosity and every `g` that is smooth on an open set `U` of times containing
`[0, T)`, the fields `u(t, x) = g(t)` and `p(t, x) = -⟪g'(t), x⟫` are a smooth solution of the
unforced equations on `[0, T) × ℝ³`.

Why it matters: the flows of this file lie in the class `LinearFlow.Unforced`, in which the
linear flows of `NavierStokes.Relax.LinearFlow` are stated.
Proof idea: the four clauses are `contDiffOn_velocity`, `contDiffOn_pressure`,
`spatialDivergence_velocity` and `residual_eq_zero`. -/
theorem unforced (ν : ℝ) {g : ℝ → Space} {U : Set ℝ} {T : ℝ} (hU : IsOpen U)
    (hsub : Ico (0 : ℝ) T ⊆ U) (hg : ContDiffOn ℝ ∞ g U) :
    LinearFlow.Unforced ν T (velocity g) (pressure g) where
  velocity_smooth := (contDiffOn_velocity hg).mono (prod_mono hsub Subset.rfl)
  pressure_smooth :=
    (contDiffOn_pressure hg hU (by rfl : (∞ : WithTop ℕ∞) + 1 = ∞).le).mono
      (prod_mono hsub Subset.rfl)
  divergence_free t _ x := spatialDivergence_velocity g t x
  navier_stokes t ht x :=
    residual_eq_zero ν
      ((hg.contDiffAt (hU.mem_nhds (hsub ⟨ht.1.le, ht.2⟩))).differentiableAt (by simp)) x

/-- If `‖g(t)‖` tends to infinity as `t ↑ 1`, the field `u(t, x) = g(t)` has unbounded speed as
`t ↑ 1` in the sense of Theorem 1.1. The speed is the same at every point of space, so here the
clause is growth in time. -/
theorem speedUnboundedAtOne {g : ℝ → Space} (h : Tendsto (fun t ↦ ‖g t‖) (𝓝[<] 1) atTop) :
    SpeedUnboundedAtOne (velocity g) :=
  LinearFlow.speedUnboundedAtOne_of_tendsto (u := velocity g) (x := 0) h

/-! ## The flow from rest `t e / (1 - t)` -/

/-- The amplitude `LinearFlow.ramp` times the vector `e`: the function `g(t) = t e / (1 - t)` for
`t ≠ 1`; the Lean value of `ramp e 1` is `-e`. It vanishes at time `0`. -/
def ramp (e : Space) : ℝ → Space := fun t ↦ LinearFlow.ramp t • e

/-- The derivative of `ramp e` at a time `t ≠ 1` is `LinearFlow.amplitude 1 t ^ 2 • e`, which is
`e / (1 - t)²`. -/
private theorem hasDerivAt_ramp (e : Space) {t : ℝ} (ht : t ≠ 1) :
    HasDerivAt (ramp e) (LinearFlow.amplitude 1 t ^ 2 • e) t :=
  (LinearFlow.hasDerivAt_ramp ht).smul_const e

/-- The derivative of `ramp e` does not vanish at any time `t ≠ 1`, if `e ≠ 0`. So at these
times the pressure of the flow `t e / (1 - t)` has no compact support
(`not_tsupport_pressure_subset`). -/
theorem deriv_ramp_ne_zero {e : Space} (he : e ≠ 0) {t : ℝ} (ht : t ≠ 1) :
    deriv (ramp e) t ≠ 0 := by
  rw [(hasDerivAt_ramp e ht).deriv, LinearFlow.amplitude_one]
  exact smul_ne_zero (pow_ne_zero 2 (one_div_ne_zero (sub_ne_zero.mpr (Ne.symm ht)))) he

/-- For `e ≠ 0` the vector `ramp e t` is not zero at the times `0 < t < 1`. -/
private theorem ramp_ne_zero {e : Space} (he : e ≠ 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ramp e t ≠ 0 :=
  smul_ne_zero (LinearFlow.ramp_pos ht).ne' he

/-- The pressure of the flow `u(t, x) = t e / (1 - t)` is `-⟪e, x⟫ / (1 - t)²`, for `t ≠ 1`. -/
theorem pressure_ramp (e : Space) {t : ℝ} (ht : t ≠ 1) (x : Space) :
    pressure (ramp e) (t, x) = -(⟪e, x⟫_ℝ / (1 - t) ^ 2) := by
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  rw [pressure_apply, (hasDerivAt_ramp e ht).deriv, real_inner_smul_left,
    LinearFlow.amplitude_one]
  field

/-- **An unforced flow from rest, bounded in space at each time, that blows up at time one, for
every viscosity** (one direction `e ≠ 0`, one amplitude). The fields `u(t, x) = t e / (1 - t)`
and `p(t, x) = -⟪e, x⟫ / (1 - t)²` are smooth on `[0, 1) × ℝ³`, have zero divergence and zero
residual at every viscosity `ν`; the velocity vanishes at time `0` and is the same at every
point of space at each time; its norm tends to infinity as `t ↑ 1`, so the clause
`SpeedUnboundedAtOne` holds; and the velocity is not square integrable at any time of `(0, 1)`.
The pressure grows linearly in space; the clauses of Theorem 1.1 that fail are in
`ramp_fails`.

Why it matters: without the energy clause and the two support clauses of Theorem 1.1 a blowup
from rest needs no force, at every viscosity. So these clauses separate the forced blowup of
Theorem 1.1 from this elementary unforced one.
Proof idea: `unforced` and `speedUnboundedAtOne` for `g(t) = t e / (1 - t)`, which is smooth for
`t < 1`, vanishes at `t = 0` and has norm `t ‖e‖ / (1 - t)` for `0 ≤ t < 1`. -/
@[answers unforced : family]
theorem ramp_blowup (ν : ℝ) {e : Space} (he : e ≠ 0) :
    LinearFlow.Unforced ν 1 (velocity (ramp e)) (pressure (ramp e)) ∧
      (∀ x : Space, velocity (ramp e) (0, x) = 0) ∧
      (∀ (t : ℝ) (x y : Space), velocity (ramp e) (t, x) = velocity (ramp e) (t, y)) ∧
      (∀ x : Space, Tendsto (fun t ↦ ‖velocity (ramp e) (t, x)‖) (𝓝[<] 1) atTop) ∧
      SpeedUnboundedAtOne (velocity (ramp e)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ¬ SquareIntegrableAtTime (velocity (ramp e)) t) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space,
        pressure (ramp e) (t, x) = -(⟪e, x⟫_ℝ / (1 - t) ^ 2) := by
  have hsmooth : ContDiffOn ℝ ∞ (ramp e) (Iio 1) :=
    LinearFlow.contDiffOn_ramp.fun_smul contDiffOn_const
  have hlim : Tendsto (fun t ↦ ‖ramp e t‖) (𝓝[<] 1) atTop := by
    have h2 := (tendsto_abs_atTop_atTop.comp LinearFlow.tendsto_ramp).atTop_mul_const
      (norm_pos_iff.mpr he)
    refine h2.congr fun t ↦ ?_
    simp [ramp, norm_smul]
  refine ⟨unforced ν isOpen_Iio Ico_subset_Iio_self hsmooth, fun x ↦ by simp [ramp],
    fun _ _ _ ↦ rfl, fun _ ↦ hlim, speedUnboundedAtOne hlim, fun t ht ↦ ?_,
    fun t ht x ↦ pressure_ramp e ht.2.ne x⟩
  rw [squareIntegrableAtTime_velocity_iff]
  exact ramp_ne_zero he ht

/-- **The clauses of Theorem 1.1 that fail for the flow from rest.** For `e ≠ 0` the flow
`u(t, x) = t e / (1 - t)` fails `UniformFiniteEnergy` on `[0, 1)` because it is not square
integrable at the times of `(0, 1)` (the totalized `kineticEnergy` of such a field is `0`); at
every time of `(0, 1)` its velocity is supported in no compact set; and at every time of
`[0, 1)` its pressure is supported in no compact set. So for every compact set `K` the clause on
the energy, the clause on the support of the velocity and the clause on the support of the
pressure of `CandidateProperties ν u p 0 K` all fail.

Why it matters: it names what the flow of `ramp_blowup` gives up: the energy clause and the two
support clauses of Theorem 1.1.
Proof idea: `squareIntegrableAtTime_velocity_iff`, `not_tsupport_subset` and
`not_tsupport_pressure_subset`, because `ramp e t ≠ 0` for `0 < t < 1` and
`deriv (ramp e) t ≠ 0` for `t ≠ 1`. -/
@[answers unforced : family]
theorem ramp_fails {e : Space} (he : e ≠ 0) :
    ¬ UniformFiniteEnergy (Ico 0 1) (velocity (ramp e)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ K : Set Space, IsCompact K →
        ¬ tsupport (fun x : Space ↦ velocity (ramp e) (t, x)) ⊆ K) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ K : Set Space, IsCompact K →
        ¬ tsupport (fun x : Space ↦ pressure (ramp e) (t, x)) ⊆ K := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, fun t ht K hK ↦ not_tsupport_subset (ramp_ne_zero he ht) hK,
    fun t ht K hK ↦ not_tsupport_pressure_subset (deriv_ramp_ne_zero he ht.2.ne) hK⟩
  rintro ⟨E, -, hE⟩
  exact ramp_ne_zero he hhalf ((squareIntegrableAtTime_velocity_iff (ramp e) (1 / 2)).mp
    (hE (1 / 2) ⟨hhalf.1.le, hhalf.2⟩).1)

/-- **In the periodic statement only the periodicity of the pressure fails.** For `e ≠ 0` the
fields `u(t, x) = t e / (1 - t)`, `p(t, x) = -⟪e, x⟫ / (1 - t)²` and the force zero satisfy ten
of the eleven clauses of the periodic `NavierStokes.ProblemStatement.CandidateProperties`
(smoothness of the three fields, periodicity of the velocity and of the force, rest at time `0`,
the time support of the force, zero divergence, the equation at viscosity one, unbounded speed),
and the eleventh, the periodicity of the pressure, fails.

Why it matters: in the periodic statement the unforced flow from rest fails one clause only.
The periodicity of the pressure is what excludes it there.
Proof idea: the ten clauses come from `ramp_blowup` at viscosity one. If the pressure
`-⟪e, x⟫ / (1 - t)²` had the unit periods at time `0`, every coordinate of `e` would vanish. -/
@[answers unforced : family]
theorem ramp_periodic {e : Space} (he : e ≠ 0) :
    ContDiffOn ℝ ∞ (velocity (ramp e)) preSingularDomain ∧
      ContDiffOn ℝ ∞ (pressure (ramp e)) preSingularDomain ∧
      ContDiffOn ℝ ∞ (0 : VelocityField) futureDomain ∧
      UnitSpatialPeriodsOn (Ico 0 1) (velocity (ramp e)) ∧
      UnitSpatialPeriodsOn (Ici 0) (0 : VelocityField) ∧
      (∀ x : Space, velocity (ramp e) (0, x) = 0) ∧
      CompactFutureTimeSupport (0 : VelocityField) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, spatialDivergence (velocity (ramp e)) t x = 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space,
        NavierStokes.ProblemStatement.navierStokesResidual (velocity (ramp e))
          (pressure (ramp e)) t x = (0 : VelocityField) (t, x)) ∧
      SpeedUnboundedAtOne (velocity (ramp e)) ∧
      ¬ UnitSpatialPeriodsOn (Ico 0 1) (pressure (ramp e)) := by
  obtain ⟨hU, h0, -, -, hspeed, -, -⟩ := ramp_blowup 1 he
  refine ⟨hU.velocity_smooth, hU.pressure_smooth, contDiffOn_const, fun _ _ _ _ ↦ rfl,
    fun _ _ _ _ ↦ rfl, h0, ⟨0, le_rfl, fun _ _ _ ↦ rfl⟩, hU.divergence_free, fun t ht x ↦ ?_,
    hspeed, fun hper ↦ he (PiLp.ext fun i ↦ ?_)⟩
  · rw [← residual_at_viscosity_one]
    exact hU.navier_stokes t ht x
  · have h := hper 0 ⟨le_rfl, zero_lt_one⟩ 0 i
    rw [pressure_ramp e zero_ne_one, pressure_ramp e zero_ne_one, zero_add, inner_zero_right]
      at h
    simpa [coordinateVector, EuclideanSpace.inner_single_right] using h

end UniformFlow

end NavierStokesR3
