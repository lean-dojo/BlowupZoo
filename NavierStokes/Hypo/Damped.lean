/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Hypo.Vanishing
import NavierStokes.Relax.DampedEuler
import Questions.NavierStokes

/-!
# The damped Euler flow as a reference: dissipations close to the damping

## Motivation

Question `unforced` (from Hou's second question), thought experiment `hypo`: does the unforced
Euler blowup survive a dissipation of order zero, the damping `-κ u`, and a dissipation that is
close to the damping? Question `perturbation` (Hou's first question), thought experiment
`perturb`: do the gradient levels of the damped blowup survive a small change of the datum and
of the dissipation? This module answers both for every datum with a finite Euler lifespan `T*`
and every `0 ≤ κ` with `κ T* < 1`. For a dissipation other than the damping the solution is a
hypothesis.

## The idea

The damping `𝓛u = u` is a dissipation of order zero. It is removed exactly by a change of time
and of amplitude: if `u` solves the Euler equations, then `w(t) = e^{-κt} u(τ(t))` solves
`∂ₜw + (w · ∇)w + ∇q = -κ w` from the same datum, where `τ(t) = (1 - e^{-κt})/κ` for `κ ≠ 0` and
`τ(t) = t` for `κ = 0`. The gradient of `w` at the time `t` is `e^{-κt}` times the gradient of
`u` at the time `τ(t)`. For `κ T* < 1` the clock `τ` reaches `T*` at the finite time
`T_κ = -log (1 - κ T*)/κ` (`T_κ = T*` for `κ = 0`), and before it the factor `e^{-κt}` is at least
`1 - κ T*`. So the gradient of `w` exceeds every bound before `T_κ`. (For `κ T* ≥ 1` the damped
solution from the datum is global: the change of time never reaches `T*`.)

Three consequences follow. The damped flows are stage solutions for the reduction: if
solutions from data near a datum have unbounded gradients on intervals inside `[0, T]`, no
solution from the datum exists on `[0, T]`. So the datum has no damped flow on the closed
interval `[0, T_κ]`. Next, the Euler solutions of the nearby data, which exist and have large
gradients by the local theory, turn into damped flows of the nearby data with large gradients.
Last, a damped flow with a large gradient is a reference for the residual stability: every
solution of an equation in which this flow has a small residual, from a nearby datum, has a
large gradient at the same time and point. For the dissipation `κ (1 + δ 𝓠)` the residual of
the damped flow is `κ δ 𝓠w`, which is small for small `δ` because `𝓠w` is bounded along the flow.

## Main results

Let `A` be a datum with a finite Euler lifespan `T*` (`EulerOrdinarySobolev.FiniteLifespan`),
and `0 ≤ κ`, `κ T* < 1`. Write `T_κ = Euler.dampedTime κ T*`, which is `-log (1 - κ T*)/κ` for
`κ ≠ 0` and `T*` for `κ = 0`. The damped equation is `∂ₜw + (w · ∇)w + ∇q = -κ w`, and a flow is a
`Flow` of `NavierStokes/Hypo/Flow.lean`.

* **definition** `NavierStokes.Hypo.Flow.damped`: for an Euler evolution `u` on `[0, S]`, every
  real `κ` and `T ≥ 0` with `τ(T) ≤ S`, `τ = Euler.eulerTime κ`, the flow `w(t) = e^{-κt} u(τ(t))`
  on `[0, T]`. Its source is `-κ w` (`NavierStokes.Hypo.Flow.damped_isDissipative`) and it starts
  from the datum of `u` (`NavierStokes.Hypo.Flow.damped_initial`). The term `-κ w` is a damping
  for `κ ≥ 0`. With `NavierStokes.Hypo.Flow.exists_damped_of_evolution`: for an evolution on
  `[0, SE]`, `0 < SE ≤ R`, `0 ≤ κ`, `κ R < 1`, a gradient above `K/(1 - κ R)` at its final time
  `SE` gives a gradient above `K` of the damped flow at its final time `Euler.dampedTime κ SE`.
* **all** `NavierStokes.Hypo.exists_damped_gradient_gt`: for every `K` there are `0 < S < T_κ`, a
  point `x` and a flow of the damped equation from `A` on `[0, S]` whose gradient at the time `S`
  and the point `x` exceeds `K`.
* **all** `NavierStokes.Hypo.not_exists_damped_flow`: the datum `A` has no flow of the damped
  equation on the closed interval `[0, T_κ]`. It is an instance of the reduction
  `NavierStokes.Hypo.not_exists_flow_of_stages`: the premise of the reduction holds for the
  damping, in particular with a positive coefficient (`NavierStokes.Hypo.hasStages_damped`).
  (The finite lifespan of the damped equation is a theorem of
  `NavierStokes/Relax/DampedEuler.lean` in its own class; here it is an instance of the
  reduction.)
* **all** `NavierStokes.Hypo.exists_damped_gradient_gt_of_close_datum`: for every `G` there are
  `0 < S < T_κ`, a point `x` and `ε₀ > 0` such that every smooth divergence-free datum of the
  class within `ε₀` of `A` in `H³` has a flow of the damped equation on `[0, S]` whose gradient at
  the time `S` and the point `x` exceeds `G`. The flows exist: they are the damped flows of the
  Euler solutions of the nearby data.
* **all** `NavierStokes.Hypo.exists_gradient_gt_of_close_to_damping`: every finite gradient
  level of the damped blowup survives every dissipation that is close to the damping on a
  damped flow. For every `G` there are a time `0 < S < T_κ`, a flow `W` on `[0, S]` from `A` that
  solves the damped equation, a point `x` and `η, ε₀ > 0` such that for every dissipation
  operator `𝓛` and every `ν ≥ 0` for which the residual `ν 𝓛w - κ w` has `√E₃ ≤ η` on `[0, S]`,
  every solution `V` on `[0, S]` of `∂ₜv + (v · ∇)v + ∇p = -ν 𝓛v` from a datum within `ε₀` of `A`
  in `H³` has `‖∇v(S, x)‖ > G`. The gradient is read at the end of the interval, so the solution
  need only exist up to the time `S`. The solution `V` is a hypothesis: its existence is not
  asserted (for `𝓛 = 1`, `ν = κ` the flow `W` is one).
* **all** `NavierStokes.Hypo.exists_gradient_gt_of_damping_add`: the case `𝓛 = 1 + δ 𝓠`,
  `ν = κ`, for every dissipation operator `𝓠`. For every `G` there are `0 < S < T_κ`, a point `x`
  and `ε₀ > 0`, and for every dissipation operator `𝓠` a threshold `δ₀ > 0`, such that for
  `0 ≤ δ ≤ δ₀` every solution `V` on `[0, S]` of `∂ₜv + (v · ∇)v + ∇p = -κ (v + δ 𝓠v)` from a datum
  within `ε₀` of `A` in `H³` has `‖∇v(S, x)‖ > G`. For `𝓠 = -Δ` and `κ > 0` these are the
  Navier–Stokes equations with the damping `κ` and the viscosity `κ δ`. The solution `V` is a
  hypothesis: its existence is not asserted.

## Relations

* The change of time is that of `NavierStokes/Relax/DampedEuler.lean`, which proves it in the
  class of the Comparator statements, with the references: `Euler.eulerTime`,
  `Euler.dampedTime` and their calculus (`Euler.hasDerivAt_eulerTime`,
  `Euler.eulerTime_dampedTime`, `Euler.mul_eulerTime`) are used here.
  `NavierStokes.Hypo.Flow.damped` is the same flow in the class of `NavierStokes.Hypo.Flow`.
  That module proves the finite lifespan of the damped equation in its class
  (`Euler.EulerSingularity.damped_blowup`).
* `NavierStokes.Hypo.exists_damped_gradient_gt` is
  `NavierStokes.Hypo.exists_gradient_gt_endpoint` of `NavierStokes/Hypo/Vanishing.lean` (the
  gradient of the Euler solution exceeds every bound at the end of some interval) after the
  change of time `NavierStokes.Hypo.Flow.exists_damped_of_evolution`.
* `NavierStokes.Hypo.not_exists_damped_flow` is a corollary of
  `NavierStokes.Hypo.not_exists_flow_of_stages` with `NavierStokes.Hypo.hasStages_damped`
  (the premise `NavierStokes.Hypo.HasStages` for the damping).
* `NavierStokes.Hypo.exists_damped_gradient_gt_of_close_datum` is
  `NavierStokes.Hypo.exists_gradient_gt_of_close_datum` (the Euler solutions of nearby data)
  after the same change of time. For `κ = 0` it is that theorem, stated for flows with the
  source zero.
* `NavierStokes.Hypo.exists_gradient_gt_of_close_to_damping` is
  `NavierStokes.Hypo.Flow.exists_gradient_gt_of_residual` applied to the damped flow of
  `NavierStokes.Hypo.exists_damped_gradient_gt`.
* `NavierStokes.Hypo.exists_gradient_gt_of_damping_add` is a corollary of
  `NavierStokes.Hypo.exists_gradient_gt_of_close_to_damping`, with the bound
  `NavierStokes.Hypo.Dissipation.exists_sqrt_wordEnergy_le` for `𝓠w` along the damped flow.
* The hypothesis on the residual is stated for an abstract operator. Its instances proved in
  this module are the operators `1 + δ 𝓠` (for `δ = 0` the damping itself, whose residual
  vanishes by `NavierStokes.Hypo.Flow.IsDissipative.wordEnergy_residual`). For the fractional
  Laplacian of small exponent it is proved in `NavierStokes/Hypo/SmallOrder.lean`: let `𝓛ₛ` be
  the singular integral of the kernel `|z|^{-(3 + 2s)}`, whose mass on the long jumps is `2π/s`.
  If `ν (2π/s)` is within a small `γ` of `κ`, the residual `ν 𝓛ₛw - κ w` of a damped flow is below
  a prescribed bound in every word energy on `[0, S]`, for all sufficiently small `s`; for
  `ν = κ s/(2π)` it tends to zero as `s → 0`.
* Later modules: `NavierStokes.Hypo.exists_gradient_gt_of_farMassDominates` of
  `NavierStokes/Hypo/SmallOrder.lean` applies
  `NavierStokes.Hypo.exists_gradient_gt_of_close_to_damping` to jump operators whose far mass
  dominates. Through it, `NavierStokes.Hypo.exists_gradient_gt_of_farMass_le`,
  `NavierStokes.Hypo.exists_gradient_gt_of_small_order` and, in
  `NavierStokes/Hypo/Normalization.lean`,
  `NavierStokes.Hypo.exists_gradient_gt_of_small_order_normalized` use it.

## What stays open

No theorem here constructs a solution of an equation with a dissipation other than the damping,
and none is a blowup theorem for a dissipation of positive order. The two comparison theorems
take the solution `V` as a hypothesis, and their time, point and thresholds depend on the level
`G`; no uniformity as `S` approaches `T_κ` is proved. For the fractional Laplacian of small
exponent this gives the following and no more: for every `G`, the solutions of the
hypodissipative equations with the coefficients described under Relations and every
sufficiently small exponent, from data within `ε₀` of `A` in `H³`, that exist on `[0, S]` have a
gradient above `G` at the time `S`; the exponent below which this holds depends on `G`. The
theorem on nearby data says nothing about the damped flows of those data after the time `S`.
For `κ T* ≥ 1` this module states nothing: the damped solution is then global, which
`NavierStokes/Relax/DampedEuler.lean` proves in its class
(`Euler.EulerSingularity.damped_global`).

## References

* D. Chae, *Incompressible Euler equations: the blow-up problem and related results*, Handbook
  of Differential Equations: Evolutionary Equations, vol. 4 (2008), arXiv:math/0703405, Section
  4.5: the relation between the Euler equations and the Euler equations with a linear term.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerMeanClassical
  EulerOrdinarySobolev Euler.VolterraConvolution Euler.SmoothSobolev Finset
open Euler (eulerTime dampedTime)
open scoped ContDiff Topology

namespace NavierStokes.Hypo

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance

/-- The Euler clock `t ↦ τ(t) = Euler.eulerTime κ t` (`(1 - e^{-κt})/κ` for `κ ≠ 0`, `t` for
`κ = 0`) from `[0, T]` into `[0, S]`, when `τ(T) ≤ S`. -/
def clockMap (κ S T : ℝ) (hτ : eulerTime κ T ≤ S) : C(Icc (0 : ℝ) T, Icc (0 : ℝ) S) where
  toFun t := ⟨eulerTime κ t, Euler.eulerTime_nonneg κ t.property.1,
    ((Euler.strictMono_eulerTime κ).monotone t.property.2).trans hτ⟩
  continuous_toFun := ((Euler.continuous_eulerTime κ).comp continuous_subtype_val).subtype_mk _

/-- A scalar multiple with a continuous factor preserves continuity of jet paths. -/
theorem continuous_jetLp_scaleField_path {K : Type*} [TopologicalSpace K] (c : K → ℝ)
    (hc : Continuous c) (A : K → SmoothL2Field ℝ^3)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) (n : ℕ) :
    Continuous (fun t ↦ (scaleField (c t) (A t)).jetLp n) := by
  simp_rw [scaleField_jetLp]
  exact hc.smul (hA n)

namespace Flow

variable {S : ℝ} {hS : 0 ≤ S}

/-- **The damped flow.** For an Euler evolution `u` on `[0, S]`, a real `κ` and `T ≥ 0` with
`τ(T) ≤ S`: `w(t) = e^{-κt} u(τ(t))` on `[0, T]`, with the pressure force `e^{-2κt} ∇p(τ(t))` and
the source `-κ w`. It solves `∂ₜw + (w · ∇)w + ∇q = -κ w`; the linear term is a damping for
`κ ≥ 0`. -/
def damped (U : Evolution S hS) (κ T : ℝ) (hT : 0 ≤ T) (hτ : eulerTime κ T ≤ S) : Flow T hT where
  velocity t := scaleField (Real.exp (-(κ * t))) (U.velocity (clockMap κ S T hτ t))
  pressureForce t := scaleField (Real.exp (-(κ * t)) * Real.exp (-(κ * t)))
    (U.pressureForce (clockMap κ S T hτ t))
  source t := scaleField (-κ)
    (scaleField (Real.exp (-(κ * t))) (U.velocity (clockMap κ S T hτ t)))
  velocity_continuous n := continuous_jetLp_scaleField_path _ (by fun_prop) _
    (fun n ↦ (U.velocity_continuous n).comp (clockMap κ S T hτ).continuous) n
  pressure_continuous n := continuous_jetLp_scaleField_path _ (by fun_prop) _
    (fun n ↦ (U.pressure_continuous n).comp (clockMap κ S T hτ).continuous) n
  source_continuous n := scaleField_continuous (-κ) _
    (continuous_jetLp_scaleField_path _ (by fun_prop) _
      (fun n ↦ (U.velocity_continuous n).comp (clockMap κ S T hτ).continuous)) n
  solenoidal t := by
    rw [scaleField_toLp]
    exact solenoidalSpace.smul_mem _ (U.solenoidal _)
  gradient t := by
    rw [scaleField_toLp]
    exact gradientSpace.smul_mem _ (U.gradient _)
  time_law t ht x := by
    have hτt : eulerTime κ t ∈ Ioo (0 : ℝ) S :=
      ⟨Euler.eulerTime_pos κ ht.1, ((Euler.strictMono_eulerTime κ) ht.2).trans_le hτ⟩
    -- the chain rule for `u(τ(r))` with the Euler equation, then the product rule with `e^{-κr}`
    have hi := Euler.hasDerivAt_eulerTime κ t
    have hu := (U.time_law (eulerTime κ t) hτt x).scomp t hi
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-(κ * r))) (-κ * Real.exp (-(κ * t))) t := by
      cas
    have hd := he.smul hu
    -- near `t` the velocity of the damped flow at a point is this product
    have heq : (fun r ↦ (scaleField (Real.exp (-(κ * ((projIcc 0 T hT r : Icc (0 : ℝ) T) : ℝ))))
          (U.velocity (clockMap κ S T hτ (projIcc 0 T hT r)))).field x)
        =ᶠ[𝓝 t] (fun r ↦ Real.exp (-(κ * r)) •
          ((fun s ↦ (U.velocity (projIcc 0 S hS s)).field x) ∘ eulerTime κ) r) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le⟩
      have hrS : eulerTime κ r ∈ Icc (0 : ℝ) S :=
        ⟨Euler.eulerTime_nonneg κ hr.1.le,
          ((Euler.strictMono_eulerTime κ).monotone hr.2.le).trans hτ⟩
      simp only [scaleField_field, projIcc_of_mem hT hrT, Function.comp_apply,
        projIcc_of_mem hS hrS]
      rfl
    have hval : clockMap κ S T hτ ⟨t, ht.1.le, ht.2.le⟩ =
        ⟨eulerTime κ t, hτt.1.le, hτt.2.le⟩ := rfl
    -- the derivative of the product is the right side of the damped equation
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [hval, scaleField_fderiv, scaleField_field, smul_apply, map_smul, Function.comp_apply,
      projIcc_of_mem hS ⟨hτt.1.le, hτt.2.le⟩, smul_sub, smul_neg, smul_smul]

/-- The velocity of the damped flow. -/
theorem damped_velocity (U : Evolution S hS) (κ T : ℝ) (hT : 0 ≤ T) (hτ : eulerTime κ T ≤ S)
    (t : Icc (0 : ℝ) T) :
    (damped U κ T hT hτ).velocity t =
      scaleField (Real.exp (-(κ * t))) (U.velocity (clockMap κ S T hτ t)) := rfl

/-- The damped flow solves the Euler equations with the linear term `-κ w`, for every real `κ`:
its source is `-κ` times its velocity at every time.

Why it matters: the damped flow is a solution of the equation with the dissipation `κ 𝓛`,
`𝓛u = u`, so the comparison theorems for dissipative flows apply to it.
Proof idea: the source of `Flow.damped` is defined as `-κ w`. -/
theorem damped_isDissipative (U : Evolution S hS) (κ T : ℝ) (hT : 0 ≤ T)
    (hτ : eulerTime κ T ≤ S) : (damped U κ T hT hτ).IsDissipative Dissipation.id κ :=
  fun _ ↦ rfl

/-- The damped flow starts from the datum of the Euler evolution, for every real `κ`.

Why it matters: the change of time does not move the datum, so the damped flows of this module
are solutions from the datum of the Euler blowup and from the data near it.
Proof idea: the Euler time of `0` is `0`, and the factor `e^{-κ · 0}` is one. -/
theorem damped_initial (U : Evolution S hS) (κ T : ℝ) (hT : 0 ≤ T) (hτ : eulerTime κ T ≤ S) :
    (damped U κ T hT hτ).velocity ⟨0, le_rfl, hT⟩ = U.velocity ⟨0, le_rfl, hS⟩ := by
  have hc : clockMap κ S T hτ ⟨0, le_rfl, hT⟩ = ⟨0, le_rfl, hS⟩ :=
    Subtype.ext (Euler.eulerTime_zero_right κ)
  rw [damped_velocity, hc]
  apply field_ext
  funext x
  simp only [scaleField_field, mul_zero, neg_zero, Real.exp_zero, one_smul]

/-- The gradient of the damped flow is `e^{-κt}` times the gradient of the Euler evolution at
the Euler time. -/
theorem damped_fderiv (U : Evolution S hS) (κ T : ℝ) (hT : 0 ≤ T) (hτ : eulerTime κ T ≤ S)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    fderiv ℝ ((damped U κ T hT hτ).velocity t).field x =
      Real.exp (-(κ * t)) • fderiv ℝ (U.velocity (clockMap κ S T hτ t)).field x := by
  rw [damped_velocity, scaleField_fderiv]

/-- **The damped flow of an Euler evolution with a large gradient.** Let `E` be an Euler
evolution on `[0, SE]`, `0 < SE ≤ T`, `0 ≤ κ`, `κ T < 1`, whose velocity gradient at the final time
`SE` and a point `x` has norm above `K/(1 - κ T)`. Then there is a flow `W` on `[0, S]`,
`S = dampedTime κ SE`, from the datum of `E`, that solves the Euler equations with the damping
`κ` and whose velocity gradient at the final time `S` and the point `x` has norm above `K`. (`W`
is `Flow.damped E`; its gradient there is `1 - κ SE` times that of `E` at `SE`.)

Why it matters: it turns an Euler evolution with a large gradient at its final time into a
damped flow with a large gradient at its final time. The theorems of this module on the damped
equation come from it.
Proof idea: the gradient of the damped flow at the time `t` is `e^{-κt}` times that of `E` at the
Euler time, and at the damped time of `SE` this factor is `1 - κ SE ≥ 1 - κ T`. -/
theorem exists_damped_of_evolution {SE : ℝ} (hSE : 0 < SE) (E : Evolution SE hSE.le) {κ T : ℝ}
    (hκ : 0 ≤ κ) (hST : SE ≤ T) (hκT : κ * T < 1) (x : ℝ^3) {K : ℝ}
    (hK : K / (1 - κ * T) < ‖fderiv ℝ (E.velocity ⟨SE, hSE.le, le_rfl⟩).field x‖) :
    ∃ (hS : 0 < dampedTime κ SE) (W : Flow (dampedTime κ SE) hS.le),
      W.IsDissipative Dissipation.id κ ∧
        W.velocity ⟨0, le_rfl, hS.le⟩ = E.velocity ⟨0, le_rfl, hSE.le⟩ ∧
          K < ‖fderiv ℝ (W.velocity ⟨dampedTime κ SE, hS.le, le_rfl⟩).field x‖ := by
  have hc0 : 0 < 1 - κ * T := by linarith
  have hκS : κ * SE < 1 := (mul_le_mul_of_nonneg_left hST hκ).trans_lt hκT
  have hS : 0 < dampedTime κ SE := Euler.dampedTime_pos hκS hSE
  have hτS : eulerTime κ (dampedTime κ SE) = SE := Euler.eulerTime_dampedTime hκS
  -- the witness is the damped flow of `E` on `[0, dampedTime κ SE]`
  refine ⟨hS, damped E κ (dampedTime κ SE) hS.le hτS.le, damped_isDissipative E κ _ hS.le hτS.le,
    damped_initial E κ _ hS.le hτS.le, ?_⟩
  have hclock : clockMap κ SE (dampedTime κ SE) hτS.le ⟨dampedTime κ SE, hS.le, le_rfl⟩ =
      ⟨SE, hSE.le, le_rfl⟩ := Subtype.ext hτS
  -- at its final time the amplitude factor is `1 - κ SE`
  have hexp : Real.exp (-(κ * dampedTime κ SE)) = 1 - κ * SE := by
    have h := Euler.mul_eulerTime κ (dampedTime κ SE)
    rw [hτS] at h
    linarith
  rw [damped_fderiv, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hclock]
  change K < Real.exp (-(κ * dampedTime κ SE)) *
    ‖fderiv ℝ (E.velocity ⟨SE, hSE.le, le_rfl⟩).field x‖
  rw [hexp]
  have hfac : 1 - κ * T ≤ 1 - κ * SE := by
    have := mul_le_mul_of_nonneg_left hST hκ
    linarith
  have hK' := (div_lt_iff₀ hc0).mp hK
  have hnorm := norm_nonneg (fderiv ℝ (E.velocity ⟨SE, hSE.le, le_rfl⟩).field x)
  nlinarith [mul_le_mul_of_nonneg_right hfac hnorm]

end Flow

/-! ### The damped flow of a datum with a finite Euler lifespan -/

/-- For `0 ≤ κ`, `κ T < 1` and `S < T` the damped time of `S` is before the damped time of `T`. -/
theorem dampedTime_lt_dampedTime {κ S T : ℝ} (hκ : 0 ≤ κ) (hST : S < T) (hκT : κ * T < 1) :
    dampedTime κ S < dampedTime κ T := by
  have hκS : κ * S < 1 := (mul_le_mul_of_nonneg_left hST.le hκ).trans_lt hκT
  rw [← Euler.eulerTime_lt_iff hκT, Euler.eulerTime_dampedTime hκS]
  exact hST

open Flow in
/-- For a datum `A` with a finite Euler lifespan `T*` and `0 ≤ κ`, `κ T* < 1`: for every `K`
there are a time `0 < S < T_κ = dampedTime κ T*`, a flow `W` on `[0, S]` from `A` that solves the
Euler equations with the damping `κ`, and a point `x` such that the norm of the gradient of `W`
at the time `S` and the point `x` exceeds `K`. (The proof takes `W = Flow.damped` of the Euler
solution.)

Why it matters: the gradients of the damped flows from `A` exceed every bound before the time
`T_κ`, so a damping with `κ T* < 1` does not stop the growth of the Euler solution.
Proof idea: `exists_gradient_gt_endpoint` gives an Euler evolution from `A` on some `[0, SE]`,
`SE < T*`, whose gradient at the time `SE` exceeds `K/(1 - κ T*)`, and
`Flow.exists_damped_of_evolution` turns it into a damped flow. -/
theorem exists_damped_gradient_gt {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκL : κ * L.duration < 1) (K : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < dampedTime κ L.duration) (W : Flow S hS.le) (x : ℝ^3),
      W.IsDissipative Dissipation.id κ ∧ W.velocity ⟨0, le_rfl, hS.le⟩ = A ∧
        K < ‖fderiv ℝ (W.velocity ⟨S, hS.le, le_rfl⟩).field x‖ := by
  obtain ⟨SE, hSE, hSEL, x, hG⟩ := exists_gradient_gt_endpoint L (K / (1 - κ * L.duration))
  obtain ⟨hS, W, hW, hW0, hgrad⟩ :=
    exists_damped_of_evolution hSE (L.evolution SE hSE hSEL) hκ hSEL.le hκL x hG
  refine ⟨dampedTime κ SE, hS, dampedTime_lt_dampedTime hκ hSEL hκL, W, x, hW, ?_, hgrad⟩
  rw [hW0]
  exact L.evolution_initial SE hSE hSEL

/-- The premise of the reduction holds for the damping with a coefficient `0 ≤ κ`, `κ T* < 1`:
for every `ε > 0` and every `B` there is a flow of the damped equation on some `[0, S]`,
`0 ≤ S ≤ T_κ`, whose initial velocity is within `ε` of `A` in `H³` and whose gradient exceeds `B`
at some point. (The proof takes a damped flow from `A` itself.)

Why it matters: the premise `HasStages` of the reduction `not_exists_flow_of_stages` holds for
an equation with a positive coefficient, so the reduction has an instance beyond the Euler
equations.
Proof idea: `exists_damped_gradient_gt`; the datum of the damped flow is `A`, at distance
zero. -/
theorem hasStages_damped {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκL : κ * L.duration < 1) : HasStages Dissipation.id κ A (dampedTime κ L.duration) := by
  intro ε B hε
  obtain ⟨S, hS, hSL, W, x, hW, hWA, hG⟩ := exists_damped_gradient_gt L hκ hκL B
  refine ⟨S, hS.le, hSL.le, W, hW, ?_, ⟨S, hS.le, le_rfl⟩, x, hG⟩
  rw [hWA, tensorNorm_fieldSub_self]
  exact hε.le

/-- A datum with a finite Euler lifespan `T*` has no flow of the Euler equations with the
damping `κ`, `0 ≤ κ`, `κ T* < 1`, on the closed interval `[0, T_κ]`, `T_κ = dampedTime κ T*`.
An instance of the reduction `not_exists_flow_of_stages`; it includes positive coefficients.

Why it matters: a damping with `κ T* < 1` does not prevent the breakdown. In the class of
`Flow`, no solution of the damped equation from `A` exists up to the time `T_κ`.
Proof idea: `not_exists_flow_of_stages` with the stage solutions of `hasStages_damped`, which
are damped flows from `A` with gradients above every bound. -/
@[answers unforced : all]
theorem not_exists_damped_flow {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκL : κ * L.duration < 1) :
    ¬ ∃ U : Flow (dampedTime κ L.duration) (Euler.dampedTime_pos hκL L.duration_pos).le,
      U.IsDissipative Dissipation.id κ ∧
        U.velocity ⟨0, le_rfl, (Euler.dampedTime_pos hκL L.duration_pos).le⟩ = A :=
  not_exists_flow_of_stages hκ _ (hasStages_damped L hκ hκL)

open Flow in
/-- **Every finite gradient level of the damped blowup is reached from every nearby datum.** Let
`A` be a datum with a finite Euler lifespan `T*`, and `0 ≤ κ`, `κ T* < 1`. For every `G` there are
a time `0 < S < T_κ = dampedTime κ T*`, a point `x` and `ε₀ > 0` such that every smooth
divergence-free datum `B` of the class within `ε₀` of `A` in `H³` has a flow `W` on `[0, S]` that
solves the Euler equations with the damping `κ` from `B`, and the velocity gradient of `W` at the
time `S` and the point `x` has norm above `G`. (`W` is the damped flow of the Euler solution of
`B`.)

Why it matters: for the damped equation the existence of the solutions of the nearby data is
part of the conclusion. Each finite gradient level of the damped blowup is reached by the
damped flows of all data of the class in an `H³` ball around `A`, at one common time and point.
Nothing is said about these flows after the time `S`.
Proof idea: `exists_gradient_gt_of_close_datum` gives the Euler evolutions of the nearby data
on a common `[0, SE]` with a gradient above `G/(1 - κ T*)` at the time `SE` and a common point,
and `Flow.exists_damped_of_evolution` turns each of them into a damped flow. -/
@[answers perturbation : all]
theorem exists_damped_gradient_gt_of_close_datum {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκL : κ * L.duration < 1) (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < dampedTime κ L.duration) (x : ℝ^3) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ B : SmoothL2Field ℝ^3, B.toLp ∈ solenoidalSpace → tensorNorm 3 (fieldSub B A) ≤ ε₀ →
        ∃ W : Flow S hS.le, W.IsDissipative Dissipation.id κ ∧
          W.velocity ⟨0, le_rfl, hS.le⟩ = B ∧
            G < ‖fderiv ℝ (W.velocity ⟨S, hS.le, le_rfl⟩).field x‖ := by
  obtain ⟨SE, hSE, hSEL, x, ε₀, hε₀, hmain⟩ :=
    exists_gradient_gt_of_close_datum L (G / (1 - κ * L.duration))
  have hκS : κ * SE < 1 := (mul_le_mul_of_nonneg_left hSEL.le hκ).trans_lt hκL
  refine ⟨dampedTime κ SE, Euler.dampedTime_pos hκS hSE, dampedTime_lt_dampedTime hκ hSEL hκL,
    x, ε₀, hε₀, fun B hB hBA ↦ ?_⟩
  obtain ⟨V, hVB, hG⟩ := hmain B hB hBA
  obtain ⟨_, W, hW, hW0, hgrad⟩ := exists_damped_of_evolution hSE V hκ hSEL.le hκL x hG
  exact ⟨W, hW, hW0.trans hVB, hgrad⟩

/-! ### Dissipations close to the damping -/

open Flow in
/-- **Every finite gradient level of the damped blowup survives every dissipation that is close
to the damping on a damped flow.** Let `A` be a datum with a finite Euler lifespan `T*`, and
`0 ≤ κ`, `κ T* < 1`. For every `G` there are a time `0 < S < T_κ`, a flow `W` on `[0, S]` from `A`
that solves the Euler equations with the damping `κ`, a point `x` and `η, ε₀ > 0` such that: for
every dissipation operator `𝓛` and every `ν ≥ 0` whose residual `ν 𝓛w - κ w` on `W` has `√E₃ ≤ η`
at every time, every solution `V` on `[0, S]` of `∂ₜv + (v · ∇)v + ∇p = -ν 𝓛v` whose initial
velocity is within `ε₀` of `A` in `H³` has `‖∇v(S, x)‖ > G`. The gradient is read at the end of
the interval. The existence of `V` is not asserted; `W` itself is one for `𝓛 = 1`, `ν = κ`, and
its residual in its own equation vanishes (`Flow.IsDissipative.wordEnergy_residual`).

Why it matters: for a dissipation `ν 𝓛` the survival of a gradient level is reduced to one
estimate, the size of the residual `ν 𝓛w - κ w` on one damped flow.
`exists_gradient_gt_of_damping_add` and the theorems of `NavierStokes/Hypo/SmallOrder.lean`
prove that estimate for their operators.
Proof idea: `exists_damped_gradient_gt` gives the damped flow `W` with a gradient above `G` at
its final time, and `Flow.exists_gradient_gt_of_residual` is the residual stability around
`W`. -/
@[answers perturbation unforced : all]
theorem exists_gradient_gt_of_close_to_damping {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκL : κ * L.duration < 1) (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < dampedTime κ L.duration) (W : Flow S hS.le) (x : ℝ^3)
      (η ε₀ : ℝ), W.IsDissipative Dissipation.id κ ∧ W.velocity ⟨0, le_rfl, hS.le⟩ = A ∧
        0 < η ∧ 0 < ε₀ ∧
          ∀ (𝓛 : Dissipation) (ν : ℝ), 0 ≤ ν →
            (∀ s, Real.sqrt (wordEnergy 3 (W.residual 𝓛 ν s)) ≤ η) →
              ∀ V : Flow S hS.le, V.IsDissipative 𝓛 ν →
                tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hS.le⟩) A) ≤ ε₀ →
                  G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖ := by
  obtain ⟨S, hS, hSL, W, x, hW, hWA, hG⟩ := exists_damped_gradient_gt L hκ hκL G
  obtain ⟨η, ε₀, hη, hε₀, hmain⟩ := W.exists_gradient_gt_of_residual ⟨S, hS.le, le_rfl⟩ x hG
  exact ⟨S, hS, hSL, W, x, η, ε₀, hW, hWA, hη, hε₀,
    fun 𝓛 ν hν hres V hV hinit ↦ hmain 𝓛 ν hν hres V hV (by rw [hWA]; exact hinit)⟩

open Flow in
/-- **The damping plus a small multiple of any dissipation.** Let `A` be a datum with a finite
Euler lifespan `T*`, and `0 ≤ κ`, `κ T* < 1`. For every `G` there are a time `0 < S < T_κ`, a point
`x` and `ε₀ > 0`, and for every dissipation operator `𝓠` a threshold `δ₀ > 0`, such that for
`0 ≤ δ ≤ δ₀` every solution `V` on `[0, S]` of

`∂ₜv + (v · ∇)v + ∇p = -κ (v + δ 𝓠v)`

whose initial velocity is within `ε₀` of `A` in `H³` has `‖∇v(S, x)‖ > G`. For `𝓠 = -Δ` and `κ > 0`
these are the Navier–Stokes equations with the damping `κ` and the viscosity `κ δ`; for `κ = 0`
the equation is the Euler equation for every `δ`. The time, the point and `ε₀` do not depend on
`𝓠`. The existence of `V` is not asserted.

Why it matters: for these dissipations the hypothesis on the residual of
`exists_gradient_gt_of_close_to_damping` is proved. For `𝓠 = -Δ` it covers the Navier–Stokes
equations with a damping and a small viscosity.
Proof idea: the residual of the damped flow `W` in the equation with `κ (1 + δ 𝓠)` is `κ δ 𝓠w`.
The field `𝓠w` is bounded in the three-word energy along `W`
(`Dissipation.exists_sqrt_wordEnergy_le`), so a small `δ` makes the residual small. -/
@[answers perturbation unforced : all]
theorem exists_gradient_gt_of_damping_add {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκL : κ * L.duration < 1) (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < dampedTime κ L.duration) (x : ℝ^3) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ 𝓠 : Dissipation, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (hδ : 0 ≤ δ), δ ≤ δ₀ →
        ∀ V : Flow S hS.le, V.IsDissipative (Dissipation.id.add (𝓠.smul δ hδ)) κ →
          tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hS.le⟩) A) ≤ ε₀ →
            G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖ := by
  obtain ⟨S, hS, hSL, W, x, η, ε₀, hW, -, hη, hε₀, hmain⟩ :=
    exists_gradient_gt_of_close_to_damping L hκ hκL G
  refine ⟨S, hS, hSL, x, ε₀, hε₀, fun 𝓠 ↦ ?_⟩
  -- the size of `𝓠` on the damped flow
  obtain ⟨N, hN0, hN⟩ := 𝓠.exists_sqrt_wordEnergy_le W.velocity W.velocity_continuous
  have hden : 0 < κ * N + 1 := by positivity
  refine ⟨η / (κ * N + 1), by positivity,
    fun δ hδ hδ₀ V hV hinit ↦ hmain _ κ hκ (fun s ↦ ?_) V hV hinit⟩
  -- the residual of the damped flow is `κ δ 𝓠w`
  have hres : W.residual (Dissipation.id.add (𝓠.smul δ hδ)) κ s =
      scaleField (κ * δ) (𝓠.op (W.velocity s)) := by
    apply field_ext
    funext y
    rw [Flow.residual, hW s]
    change κ • ((W.velocity s).field y + δ • (𝓠.op (W.velocity s)).field y) +
      (-κ) • (W.velocity s).field y = (κ * δ) • (𝓠.op (W.velocity s)).field y
    module
  rw [hres, wordEnergy_scaleField, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hκ hδ)]
  calc κ * δ * Real.sqrt (wordEnergy 3 (𝓠.op (W.velocity s)))
      ≤ κ * (η / (κ * N + 1)) * N :=
        mul_le_mul (mul_le_mul_of_nonneg_left hδ₀ hκ) (hN s) (Real.sqrt_nonneg _)
          (mul_nonneg hκ (by positivity))
    _ = η * (κ * N / (κ * N + 1)) := by field_simp
    _ ≤ η * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hη.le
        rw [div_le_one hden]
        linarith
    _ = η := mul_one η

end NavierStokes.Hypo
