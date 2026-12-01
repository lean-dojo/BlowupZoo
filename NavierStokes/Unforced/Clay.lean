/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Core.Geometry.EuclideanNotation
import NavierStokes.Comparator.Bridge.Periodic
import NavierStokes.Comparator.Definitions
import NavierStokes.Unforced.Defs
import PDE.FDeriv.PartialDeriv

/-!
# The unforced breakdown statements imply the Clay alternatives (C) and (D) with zero force

After the exchange of `x` and `t`, a solution of the Clay statement of level 7 with zero force is a
solution in the sense of the unforced library. This gives
`NavierStokes.Unforced.breakdownR3_of_breakdownOnSpace`: if `Breakdown.BreakdownOnSpace` holds, then
for every `ν > 0` some initial velocity on `ℝ³` meets the Clay conditions and has no Clay solution
of bounded energy with zero force. `NavierStokes.Unforced.breakdownPeriodic_of_breakdownOnTorus` is
the periodic case, and `NavierStokes.Unforced.clay_of_breakdown` of `NavierStokes.Unforced.Outline`
puts the two together.

## Motivation

Is the conclusion of the unforced library the Clay statement of level 7 with the force removed?
Level 7 proves the alternatives (C) and (D) of Fefferman's statement of the Navier–Stokes
problem (*Existence and smoothness of the Navier–Stokes equation*, Clay Mathematics Institute),
in the formal statement of `NavierStokes/Comparator/Definitions.lean`, with a force that is not
zero. The unforced library of level 9, `NavierStokes/Unforced/` (the Lean package of Alpöge and
Buckmaster, *Finite-time blow-up for the Navier–Stokes equations*), has no force. It states its
conclusions `Breakdown.BreakdownOnSpace` and `Breakdown.BreakdownOnTorus` with definitions of its
own. This module answers the question in one direction: each of the two conclusions implies the
corresponding Clay alternative, in the formal statement of level 7, with the force equal to zero.
It bears on the question `unforced` of the site: "How far is this forced blowup from a blowup
without a force, and what must be given up to get one?"

## The idea

Both statements say: for every viscosity `ν > 0` there is a smooth, divergence-free initial
velocity from which no global smooth solution of a stated class starts: of uniformly bounded
energy on `ℝ³`, periodic on the torus. They write the solutions in two ways.

* The Clay statement of level 7: the fields are `v(x, t)` and `p(x, t)`, smooth on
  `ℝ³ × [0, ∞)`. The equation `∂ₜv + (v · ∇)v = ν Δv - ∇p + f` and `div v = 0` are asked for all
  `t ≥ 0`, with the one-sided time derivative at `t = 0`, the Laplacian and the gradient of
  Mathlib, and the divergence as the trace of the derivative. On `ℝ³` the velocity is
  square-integrable at each time and `∫ |v(x, t)|² dx < E`, with one constant `E` for all times.
  On the torus the velocity and the pressure are periodic.
* The unforced library: the fields are `u(t, x)` and `p(t, x)`, smooth on `[0, ∞) × ℝ³`. The
  equation `∂ₜu + (u · ∇)u = ν Δu - ∇p` and `div u = 0` are asked for `t > 0`, with the
  Laplacian `∑ᵢ D²u(eᵢ, eᵢ)`, the gradient and the divergence written as sums over the three
  coordinates. On `ℝ³` the integral of `|u(t, x)|²` in space, taken as the integral of a
  nonnegative function, is at most `C`, with one constant `C` for all times. On the torus the
  velocity is periodic and nothing is asked of the pressure.

A solution `(v, p)` of the first kind with `f = 0` is a solution of the second kind after the
exchange of the two variables (`isSmoothSolution`). The exchange keeps smoothness. At `t > 0`
the one-sided time derivative is the time derivative, and level 7 has the equation in
coordinates, with the Laplacian `∑ᵢ ∂ᵢ(∂ᵢv)`; the velocity is twice continuously differentiable
in space, so this sum is `∑ᵢ D²v(eᵢ, eᵢ)`. The trace of the derivative is the sum `∑ᵢ ∂ᵢvᵢ`. For
a square-integrable velocity the two integrals of `|v(x, t)|²` are equal. On the torus the
velocity stays periodic, and the periodicity of the pressure is not used.

Therefore an initial velocity without a solution of the second kind has no solution of the first
kind with zero force. It remains to check the Clay conditions on the data. On `ℝ³` the initial
velocity of the unforced library has compact support, so each of its derivatives is continuous
with compact support and is bounded by `C / (1 + |x|) ^ K` for every real `K`: a continuous
function with compact support times a continuous weight is bounded. On the torus the initial
velocity is periodic. The zero force is smooth and periodic, and all its derivatives vanish.

## Main results

The two headline theorems are implications between existence statements, for all viscosities
`ν > 0` (scope **construction**: the initial velocity of the conclusion is the one of the
hypothesis). Their hypotheses `Breakdown.BreakdownOnSpace` and `Breakdown.BreakdownOnTorus` are
the conclusions of the unforced library, which derives them only from a profile or from a
certificate that is not released.

* **construction** `NavierStokes.Unforced.breakdownR3_of_breakdownOnSpace`: if `BreakdownOnSpace`
  holds, then for every `ν > 0` there is a smooth divergence-free initial velocity on `ℝ³` with
  compact support, whose derivatives decay faster than every power, such that the equations with
  zero force have no global smooth solution of bounded energy in the sense of level 7.
* **construction** `NavierStokes.Unforced.breakdownPeriodic_of_breakdownOnTorus`: if
  `BreakdownOnTorus` holds, then for every `ν > 0` there is a smooth divergence-free periodic
  initial velocity such that the equations with zero force have no global smooth solution with
  periodic velocity and pressure in the sense of level 7.

The two conclusions are the propositions of `NavierStokes.Comparator.navier_stokes_breakdown_R3`
and `NavierStokes.Comparator.navier_stokes_breakdown_periodic` (alternatives (C) and (D), which
`NavierStokes/Comparator/Solution.lean` calls options (C) and (D)) with the force fixed to zero.
No theorem here concludes those two propositions themselves: level 7 proves them with no
hypothesis, so such a theorem would say nothing.

The steps, each for all cases of its statement (**all**: every solution of a class; **general
lemma**: a statement about fields that names no solution):

* **all** `NavierStokes.Unforced.isSmoothSolution`: every solution of the Clay statement with zero
  force, for every real viscosity and every initial velocity, is a solution in the sense of the
  unforced library after the exchange of the variables.
* **all** `NavierStokes.Unforced.exists_lintegral_sq_norm_le`: in every dimension and for every
  force, the energy bound of a whole-space Clay solution gives the energy bound in the form of the
  unforced library.
* **general lemma** `NavierStokes.Unforced.divergenceAt_eq`,
  `NavierStokes.Unforced.sumSecondPartialsAt_eq`: the divergence of the unforced library is the
  divergence of the Clay statement, for every field; its Laplacian is the coordinate Laplacian of
  level 7 at every point near which the field is twice continuously differentiable in space.
* **general lemma** `NavierStokes.Unforced.initialVelocityConditionDecay_of_compact`: in every
  dimension, a smooth divergence-free field with compact support meets the Clay condition (4).
* **general lemma** `NavierStokes.Unforced.forceConditionDecay_zero`,
  `NavierStokes.Unforced.forceConditionPeriodic_zero`: in every dimension, the zero force meets
  the Clay conditions on the force, (5) on the whole space and (8), (9) on the torus.
* **general lemma** `HasCompactSupport.exists_norm_le_div_rpow`,
  `HasCompactSupport.exists_norm_iteratedFDeriv_le_div_rpow`: two general lemmas that name no
  equation. A continuous function with compact support between seminormed groups, and every
  derivative of order `m ≤ n` of a `C^n` function with compact support between normed spaces, is
  bounded by `C / (1 + ‖x‖) ^ K` for every real `K`.

## Relations

* Uses, of the unforced library (`NavierStokes/Unforced/Defs.lean`): the conclusions
  `Breakdown.BreakdownOnSpace` and `Breakdown.BreakdownOnTorus` as hypotheses, and
  `Breakdown.IsSmoothSolution` with the operators of its equations, `Breakdown.advectionAt`,
  `Breakdown.sumSecondPartialsAt`, `Breakdown.gradientAt` and `Breakdown.divergenceAt`.
* Uses, of level 7: the definitions of `NavierStokes/Comparator/Definitions.lean`, and
  `NavierStokes.ComparatorBridge.comparator_equation` (the momentum equation of a Clay solution in
  coordinates), `NavierStokes.ComparatorBridge.fromComparator_smooth` and
  `NavierStokes.ComparatorBridge.divergence_eq` of `NavierStokes/Comparator/Bridge/Periodic.lean`.
* Uses, of PDEAtlas: `PDE.secondPartialDeriv_eq_iteratedFDeriv_apply` and
  `ContDiffOn.contDiff_prodMk_right`.
* Compares with `NavierStokes.Comparator.navier_stokes_breakdown_R3` and
  `NavierStokes.Comparator.navier_stokes_breakdown_periodic`. Level 7 proves these two
  propositions for every `ν > 0` with no other hypothesis; its witnesses are the zero initial
  velocity and a force that is not zero. Those propositions ask for an initial velocity and some
  force. `breakdownR3_of_breakdownOnSpace` and `breakdownPeriodic_of_breakdownOnTorus` conclude
  the same with the force fixed to zero, which level 7 does not prove, under the hypotheses
  `BreakdownOnSpace` and `BreakdownOnTorus`. The zero force meets the conditions that the
  propositions of level 7 put on the force (`forceConditionDecay_zero`,
  `forceConditionPeriodic_zero`).
* `initialVelocityConditionDecay_of_compact` is the statement of
  `Euler.initialVelocityConditionDecay_of_compact` of level 6, in every dimension, for the copy of
  the structure that level 7 uses. The Euler library is not imported.
* Used by the outline of the library, `NavierStokes/Unforced/Outline.lean`:
  `NavierStokes.Unforced.clay_of_breakdown` puts the two headline theorems together in the
  proposition `NavierStokes.Unforced.ClayBreakdown`, and
  `NavierStokes.Unforced.clay_of_certificate` and its variants combine them with the theorems of
  the unforced library that derive the hypotheses, such as `Breakdown.breakdown_on_space`,
  `Breakdown.breakdown_on_torus` and `Breakdown.certificate_orbit`.

## What stays open

No statement of breakdown here is unconditional. The unforced library derives `BreakdownOnSpace`
and `BreakdownOnTorus` from a profile (`Breakdown.PeriodicSimilarityProfileExists`) or from a
certificate, and the certificate is not released: the repository has no instance of either
hypothesis, so no theorem of this module says that a solution without force breaks down.

The converse direction is not proved: this module does not derive `BreakdownOnSpace` or
`BreakdownOnTorus` from the Clay alternatives with zero force. The two notions of solution are not
shown to be equivalent. The unforced library asks the equation only at positive times, writes the
energy bound without a separate condition of square-integrability, and on the torus excludes the
solutions with periodic velocity whatever the pressure, while the Clay statement also asks a
periodic pressure.
-/

open Set MeasureTheory
open scoped ContDiff Core

/-! ### Decay of functions with compact support

The two lemmas of this section are general: they name no equation and no structure of the Clay
statement. They are candidates for PDEAtlas. -/

/-- **A continuous function with compact support decays faster than every power.** For all
seminormed groups `E` and `F`, every continuous function `g : E → F` with compact support and
every real `K`, there is a constant `C` with `‖g x‖ ≤ C / (1 + ‖x‖) ^ K` for all `x`.

Why it matters: decay conditions with power weights, such as condition (4) of the Clay statement,
hold for data with compact support. The statement names no equation.

Proof idea: the function `(1 + ‖x‖) ^ K * ‖g x‖` is continuous with compact support, hence
bounded. -/
theorem HasCompactSupport.exists_norm_le_div_rpow {E F : Type*} [SeminormedAddGroup E]
    [SeminormedAddGroup F] {g : E → F} (hc : HasCompactSupport g) (hg : Continuous g) (K : ℝ) :
    ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C / (1 + ‖x‖) ^ K := by
  have hpos (x : E) : 0 < 1 + ‖x‖ := by positivity
  obtain ⟨C, hC⟩ := ((hc.comp_left norm_zero).mul_left
    (f := fun x ↦ (1 + ‖x‖) ^ K)).exists_bound_of_continuous
    (((continuous_const.add continuous_norm).rpow_const fun x ↦ .inl (hpos x).ne').mul hg.norm)
  refine ⟨C, fun x ↦ (le_div_iff₀ (Real.rpow_pos_of_pos (hpos x) K)).2 ?_⟩
  exact (mul_comm _ _).trans_le ((le_abs_self _).trans (hC x))

/-- **The derivatives of a function with compact support decay faster than every power.** For all
normed spaces `E` and `F` over a nontrivially normed field `𝕜`, every `C^n` function `f : E → F`
with compact support, every order `m ≤ n` and every real `K`, there is a constant `C` with
`‖D^m f(x)‖ ≤ C / (1 + ‖x‖) ^ K` for all `x`.

Why it matters: this is the decay that condition (4) of the Clay statement asks of an initial
velocity, for every function with compact support and with no reference to an equation.

Proof idea: `D^m f` is continuous with compact support, so
`HasCompactSupport.exists_norm_le_div_rpow` applies to it. -/
theorem HasCompactSupport.exists_norm_iteratedFDeriv_le_div_rpow {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E → F} {n : WithTop ℕ∞} (hc : HasCompactSupport f)
    (hf : ContDiff 𝕜 n f) {m : ℕ} (hm : m ≤ n) (K : ℝ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv 𝕜 m f x‖ ≤ C / (1 + ‖x‖) ^ K :=
  (hc.iteratedFDeriv m).exists_norm_le_div_rpow (hf.continuous_iteratedFDeriv hm) K

namespace NavierStokes.Unforced

open Breakdown (BreakdownOnSpace BreakdownOnTorus IsSmoothSolution divergenceAt
  sumSecondPartialsAt)
open NavierStokes.Comparator
open NavierStokes.ComparatorBridge (comparator_equation divergence_eq fromComparator
  fromComparator_smooth)
open NavierStokes.ProblemStatement (spatialLaplacian)

/-! ### The data of the Clay statement: the zero force and data with compact support -/

variable {n : ℕ}

/-- **The zero force meets the Clay condition (5).** In every dimension `n`, the force that
vanishes on `ℝⁿ × ℝ` satisfies `NavierStokes.Comparator.ForceConditionDecay`: it is smooth on
`ℝⁿ × [0, ∞)`, and for every order `m` and every real `K` its derivative of order `m` there is
bounded by `C / (1 + ‖x‖ + t) ^ K`, with `C = 0`.

Why it matters: the Clay alternative (C) asks for a force of this class, and a statement without
force is a statement about the zero force.

Proof idea: all derivatives of the zero function vanish. -/
theorem forceConditionDecay_zero : ForceConditionDecay fun (_ : ℝⁿ) (_ : ℝ) ↦ (0 : ℝⁿ) :=
  ⟨⟨contDiffOn_const⟩, fun _ _ ↦ ⟨0, fun _ _ _ ↦ by simp [Function.HasUncurry.uncurry]⟩⟩

/-- **The zero force meets the Clay conditions (8) and (9).** In every dimension `n`, the force
that vanishes on `ℝⁿ × ℝ` satisfies `NavierStokes.Comparator.ForceConditionPeriodic`: it is smooth
on `ℝⁿ × [0, ∞)` and periodic in space, and for every order `m` and every real `K` its derivative
of order `m` there is bounded by `C / (1 + t) ^ K`, with `C = 0`.

Why it matters: the Clay alternative (D) asks for a force of this class, and a statement without
force is a statement about the zero force.

Proof idea: all derivatives of the zero function vanish. -/
theorem forceConditionPeriodic_zero : ForceConditionPeriodic fun (_ : ℝⁿ) (_ : ℝ) ↦ (0 : ℝⁿ) :=
  ⟨⟨contDiffOn_const⟩, fun _ _ _ _ ↦ rfl,
    fun _ _ ↦ ⟨0, fun _ _ _ ↦ by simp [Function.HasUncurry.uncurry]⟩⟩

/-- **A smooth divergence-free field with compact support meets the Clay condition (4).** In
every dimension `n`, every smooth field `u₀ : ℝⁿ → ℝⁿ` with compact support and zero divergence
satisfies `NavierStokes.Comparator.InitialVelocityConditionDecay`: for every order `m` and every
real `K` the derivative of order `m` is bounded by `C / (1 + ‖x‖) ^ K`.

Why it matters: the initial velocity of `Breakdown.BreakdownOnSpace` has compact support, and the
Clay alternative (C) asks for this decay.

Proof idea: `HasCompactSupport.exists_norm_iteratedFDeriv_le_div_rpow` for the field `u₀`. -/
theorem initialVelocityConditionDecay_of_compact {u₀ : ℝⁿ → ℝⁿ} (hs : ContDiff ℝ ∞ u₀)
    (hc : HasCompactSupport u₀) (hd : ∀ x, divergence u₀ x = 0) :
    InitialVelocityConditionDecay u₀ :=
  ⟨⟨hd, hs⟩, fun _ K ↦ hc.exists_norm_iteratedFDeriv_le_div_rpow hs (mod_cast le_top) K⟩

/-! ### The operators of the unforced library -/

/-- **The two divergences agree.** For every field `w : ℝ³ → ℝ³` and every point `x`, with no
regularity assumed, the coordinate sum `Breakdown.divergenceAt w x` of the unforced library is
the trace `NavierStokes.Comparator.divergence w x` of the Clay statement.

Why it matters: a field is divergence-free in one statement exactly when it is in the other;
this is used for the initial velocity and for the solution.

Proof idea: `NavierStokes.ComparatorBridge.divergence_eq` of level 7, for a field that does not
depend on time. -/
theorem divergenceAt_eq (w : ℝ³ → ℝ³) (x : ℝ³) : divergenceAt w x = divergence w x :=
  divergence_eq (fun z ↦ w z.2) 0 x

/-- **The two coordinate Laplacians agree on `C²` fields.** Let `u` be a field on space-time,
with the time first, whose slice at the time `t` is twice continuously differentiable near `x`.
Then the Laplacian `Breakdown.sumSecondPartialsAt` of the slice at `x`, the sum of the second
derivatives `D²u(eᵢ, eᵢ)`, is the Laplacian `NavierStokes.ProblemStatement.spatialLaplacian u t x`
of level 7, the sum of the iterated partial derivatives `∂ᵢ(∂ᵢu)`.

Why it matters: level 7 writes the momentum equation of a Clay solution with the second sum
(`NavierStokes.ComparatorBridge.comparator_equation`), the unforced library with the first.

Proof idea: each summand is `PDE.secondPartialDeriv_eq_iteratedFDeriv_apply`. -/
theorem sumSecondPartialsAt_eq {u : ℝ × ℝ³ → ℝ³} {t : ℝ} {x : ℝ³}
    (hu : ContDiffAt ℝ 2 (fun y ↦ u (t, y)) x) :
    sumSecondPartialsAt (fun y ↦ u (t, y)) x = spatialLaplacian u t x :=
  Finset.sum_congr rfl fun i _ ↦ (PDE.secondPartialDeriv_eq_iteratedFDeriv_apply i i hu).symm

/-! ### From a Clay solution to a solution of the unforced library -/

/-- **A Clay solution with zero force is a solution in the sense of the unforced library.** For
every real viscosity `nu`, every initial velocity `u₀` and every pair `(v, p)` with
`NavierStokesExistenceAndSmoothness nu u₀ (fun _ _ ↦ 0) v p` (the momentum equation with zero
force and zero divergence for `t ≥ 0`, the initial condition, smoothness on `ℝ³ × [0, ∞)`), the
fields `(t, x) ↦ v x t` and `(t, x) ↦ p x t` satisfy `Breakdown.IsSmoothSolution nu u₀`. The
hypothesis is the part that the whole-space and the periodic Clay solutions share, so both are
covered.

Why it matters: this is the comparison of the two notions of solution. The headline theorems
use its contrapositive.

Proof idea: smoothness, the momentum equation in coordinates and the divergence are
`fromComparator_smooth`, `comparator_equation` and `divergence_eq` of level 7. The Laplacian of
`comparator_equation` is the one of the unforced library by `sumSecondPartialsAt_eq`, because the
velocity is smooth in space. The time derivative, the advection term and the pressure gradient
are the same expressions in the two libraries. -/
theorem isSmoothSolution {nu : ℝ} {u₀ : ℝ³ → ℝ³} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothness nu u₀ (fun _ _ ↦ 0) v p) :
    IsSmoothSolution nu u₀ (fun t x ↦ v x t) (fun t x ↦ p x t) where
  smooth_velocity := fromComparator_smooth h.velocity_smooth
  smooth_pressure := fromComparator_smooth h.pressure_smooth
  initial := h.initial_condition
  momentum t ht x := by
    have hv : ContDiff ℝ 2 fun y ↦ v y t :=
      ((fromComparator_smooth h.velocity_smooth).contDiff_prodMk_right (mem_Ici.2 ht.le)).of_le
        (by simp)
    have hm := comparator_equation h ht x
    rw [← sumSecondPartialsAt_eq (u := fromComparator v) hv.contDiffAt, sub_add_eq_add_sub,
      sub_eq_zero] at hm
    exact eq_sub_of_add_eq hm
  incompressible t ht x := (divergenceAt_eq _ x).trans (h.div_free x t ht.le)

/-- **The energy bound of a Clay solution in the form of the unforced library.** In every
dimension `n`, for every viscosity, initial velocity and force, every solution `(v, p)` of the
whole-space class `NavierStokesExistenceAndSmoothnessRn` has a constant `C` such that the
integral of `‖v(x, t)‖²` in space, taken as the integral of a nonnegative function, is at most `C`
for all `t ≥ 0`.

Why it matters: `Breakdown.BreakdownOnSpace` writes the energy bound with this integral and asks
no square-integrability; the Clay statement asks square-integrability and writes the bound with
the integral of real functions.

Proof idea: the velocity is square-integrable at each time, so the two integrals of `‖v(x, t)‖²`
are equal, and the bound `E` of the Clay statement is a constant `C`. -/
theorem exists_lintegral_sq_norm_le {nu : ℝ} {u₀ : ℝⁿ → ℝⁿ} {f v : ℝⁿ → ℝ → ℝⁿ}
    {p : ℝⁿ → ℝ → ℝ} (h : NavierStokesExistenceAndSmoothnessRn nu u₀ f v p) :
    ∃ C : ℝ, ∀ t ≥ 0, ∫⁻ x, ENNReal.ofReal (‖v x t‖ ^ 2) ≤ ENNReal.ofReal C :=
  h.globally_bounded_energy.imp fun _ hE t ht ↦
    (ofReal_integral_eq_lintegral_ofReal (h.integrable t ht).integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hE t ht).le)

/-! ### The Clay alternatives with zero force -/

/-- **`BreakdownOnSpace` implies the whole-space breakdown of the Clay statement with zero
force.** Assume `Breakdown.BreakdownOnSpace`, the conclusion of the unforced library on `ℝ³`. Then
for every viscosity `nu > 0` there is an initial velocity `u₀ : ℝ³ → ℝ³` with compact support that
is smooth and divergence-free, with all derivatives decaying faster than every power
(`InitialVelocityConditionDecay`), and such that no pair `(v, p)` is a global smooth solution of
bounded energy of the Navier–Stokes equations with zero force
(`NavierStokesExistenceAndSmoothnessRn nu u₀ (fun _ _ ↦ 0) v p`). This is an implication, for all
viscosities; the hypothesis is not proved here.

Why it matters: this is the Clay alternative (C), in the formal statement of level 7, with the
force removed: the force is zero, it is not chosen with the initial velocity.

Proof idea: the initial velocity is the one of `BreakdownOnSpace`
(`initialVelocityConditionDecay_of_compact`, `divergenceAt_eq`). A Clay solution would be a
solution of the unforced library by `isSmoothSolution`, with the energy bound of
`exists_lintegral_sq_norm_le`. -/
theorem breakdownR3_of_breakdownOnSpace (h : BreakdownOnSpace) (nu : ℝ) (hnu : nu > 0) :
    ∃ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ ∧ HasCompactSupport u₀ ∧
      ¬ ∃ v p, NavierStokesExistenceAndSmoothnessRn nu u₀ (fun _ _ ↦ 0) v p := by
  obtain ⟨u₀, hs, hc, hd, hno⟩ := h nu hnu
  refine ⟨u₀, initialVelocityConditionDecay_of_compact hs hc
    fun x ↦ (divergenceAt_eq u₀ x).symm.trans (hd x), hc, ?_⟩
  rintro ⟨v, p, hv⟩
  exact hno ⟨_, _, isSmoothSolution hv.toNavierStokesExistenceAndSmoothness,
    exists_lintegral_sq_norm_le hv⟩

/-- **`BreakdownOnTorus` implies the periodic breakdown of the Clay statement with zero force.**
Assume `Breakdown.BreakdownOnTorus`, the conclusion of the unforced library on the torus. Then for
every viscosity `nu > 0` there is an initial velocity `u₀ : ℝ³ → ℝ³` that is smooth,
divergence-free and periodic with period one in each coordinate
(`InitialVelocityConditionPeriodic`), and such that no pair `(v, p)` is a global smooth solution
with periodic velocity and pressure of the Navier–Stokes equations with zero force
(`NavierStokesExistenceAndSmoothnessPeriodic nu u₀ (fun _ _ ↦ 0) v p`). This is an implication,
for all viscosities; the hypothesis is not proved here.

Why it matters: this is the Clay alternative (D), in the formal statement of level 7, with the
force removed: the force is zero, it is not chosen with the initial velocity.

Proof idea: the initial velocity is the one of `BreakdownOnTorus` (`divergenceAt_eq`). A Clay
solution would be a solution of the unforced library with periodic velocity by
`isSmoothSolution`. The unforced statement excludes these whatever the pressure, so the periodic
pressure of the Clay solution is not used. -/
theorem breakdownPeriodic_of_breakdownOnTorus (h : BreakdownOnTorus) (nu : ℝ) (hnu : nu > 0) :
    ∃ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ ∧
      ¬ ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ (fun _ _ ↦ 0) v p := by
  obtain ⟨u₀, hs, hper, hd, hno⟩ := h nu hnu
  refine ⟨u₀, ⟨⟨fun x ↦ (divergenceAt_eq u₀ x).symm.trans (hd x), hs⟩, fun x i ↦ hper i x⟩, ?_⟩
  rintro ⟨v, p, hv⟩
  exact hno ⟨_, _, isSmoothSolution hv.toNavierStokesExistenceAndSmoothness,
    fun t ht i x ↦ hv.isOnePeriodic_velocity t ht x i⟩

end NavierStokes.Unforced
