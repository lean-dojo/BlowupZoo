/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsApprox
public import NavierStokes.Unforced.Frac.StProfile
public import NavierStokes.Unforced.Frac.StTorusForce

/-!
# The approximate solution of the fractional equation on the torus: definitions and statements

## Motivation

The torus chain perturbs an approximate solution: the self-similar solution of the profile,
placed in the periodicity cell at a small scale and cut off. What is this field for a
rotating fractional profile, and what has to be shown about it? This module defines the
field, its pressure and its residual, and states the properties as propositions. It serves
the analogue with fractional dissipation of the construction of the approximate solution on
the torus (question `unforced`).

## The idea

For a rotating profile `(U, P)` and a final time `T` the self-similar solution is
`u(t, x) = (T-t)^(-(1 - 1/(2α))) W((T-t)^(-1/(2α)) (x - c))`. Here `c` is the centre of the
cell and `W` is the profile turned by the angle `-a s`, with `s = -log((T-t)/T)`. The
approximate field is the divergence-free cutoff of `u` (`cutoffField` of the folder `Torus`):
it equals `u` within distance `1/16` of `c` and vanishes at distance `1/8`. It is made
periodic by a sum over the lattice. The residual is what the periodic field and pressure fail
to solve, `∂ₜa + (a·∇)a + (-Δ)^α a + ∇π`. The operator `(-Δ)^α` is not local, so, unlike in
the Navier-Stokes case, the residual does not vanish away from the shell of the cutoff. The
statements therefore bound it in three regions (core, shell, outer), with a pointwise bound
of `(-Δ)^α f` from local data and a bound for the effect of the periodization. The goal is
the bound `K (T-t)^(-(2 - 3/(2α)))` of the residual.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions: ten objects and
nine propositions.

* **definition** `Breakdown.Periodic.latticePeriodize`: `x ↦ ∑ⱼ f(x + j)` over `j ∈ ℤ³`.
* **definition** `Breakdown.Periodic.fracSelfSimilar`,
  `Breakdown.Periodic.fracSelfSimilarPressure`: the self-similar solution above and its
  pressure, with the factor `(T-t)^(-(2 - 1/α))`.
* **definition** `Breakdown.Periodic.fracApproxField`, `Breakdown.Periodic.fracApproxPressure`:
  the cut-off field, and the cutoff times the pressure minus its value at a fixed point.
* **definition** `Breakdown.Periodic.fracSpaceResidual`,
  `Breakdown.Periodic.fracApproxResidual`: the residual of the cut-off field and pressure on
  `ℝ³`, and the residual of their periodizations.
* **definition** `Breakdown.Periodic.FracSelfSimilarSolves`: for a profile with viscosity one
  and `T > 0`, the field and the pressure are smooth on `t < T`, and for `t < T` the field is
  divergence free and solves the fractional equation with viscosity one at every point.
* **definition** `Breakdown.Periodic.FracSelfSimilarDecay`: there is `C` such that for
  `0 < T ≤ 1`, `0 ≤ t < T` and `j ≤ 3`, `|∇ʲu| ≤ C ((T-t)^(1/(2α)) + |x-c|)^(-(2α-1+j))`, and
  `|∂ₜu|`, `|∇p| ≤ C ((T-t)^(1/(2α)) + |x-c|)^(-(4α-1))`.
* **definition** `Breakdown.Periodic.FracApproxFieldProperties`: the cut-off field and
  pressure are smooth on `t < T`; the field is divergence free; both vanish at distance at
  least `1/8` from `c`; the field equals `u` at distance at most `1/16`.
* **definition** `Breakdown.Periodic.FracPointwiseBound`: there is `C > 0` such that
  `|(-Δ)^α f(x)| ≤ C (B r^(3-2α) + A r^(-2α) + L)` for `f` three times continuously
  differentiable and `0 < r ≤ 1`, when `|∇³f| ≤ B` on the ball of radius `r` around `x`, the
  values of `f`, `∇f`, `∇²f` at `x` are at most `A`, and
  `∫ |z|^(-(3+2α)) |f(x+z)| dz ≤ L` over `|z| > r`.
* **definition** `Breakdown.Periodic.FracPeriodizationTail`: there is `C > 0` such that for
  smooth `f` that vanishes at distance more than `1/8` from `c`, and `x` in the cell,
  `|(-Δ)^α (latticePeriodize f)(x) - (-Δ)^α f(x)| ≤ C ∫ |f|`.
* **definition** `Breakdown.Periodic.FracApproxResidualBound`: for a profile with viscosity
  one there is `K` with `|fracApproxResidual| ≤ K (T-t)^(-(2 - 3/(2α)))` for `0 < T ≤ 1`,
  `0 ≤ t < T` and all `x`.
* **definition** `Breakdown.Periodic.FracApproxForcedSolution`: on every `[t₁, t₂]` with
  `t₂ < T` the periodic field and pressure solve the fractional equation with the residual as
  a force (`IsFracForcedPeriodicSolution`).
* and 5 further definitions: the same bound for the residual on `ℝ³`, its form on a region,
  and the three regions.
* **general lemma** `Breakdown.Periodic.field_contDiff`, `Breakdown.Periodic.isPeriodic_periodize`,
  `Breakdown.Periodic.periodize_add_unit`, in the last section of the file: basic facts that several
  modules use. Each has its own docstring.

## Relations

The centre, the cutoff and the self-similar time come from
`NavierStokes.Unforced.Torus.StatementsApprox`; the profile from
`NavierStokes.Unforced.Frac.StProfile`; forced periodic solutions from
`NavierStokes.Unforced.Frac.StTorusForce`. The propositions are proved in
`NavierStokes.Unforced.Frac.TorusSelfSimilar`, `NavierStokes.Unforced.Frac.TorusSelfSimilarDecay`,
`NavierStokes.Unforced.Frac.TorusApproxField`, `NavierStokes.Unforced.Frac.TorusPointwiseBound`,
`NavierStokes.Unforced.Frac.TorusPeriodizationTail`, `NavierStokes.Unforced.Frac.TorusResidual`
(with the modules for the three regions) and `NavierStokes.Unforced.Frac.TorusApproxForced`.
`NavierStokes.Unforced.Frac.StTorusStepApprox` defines the pieces of the approximate solution
from `Breakdown.Periodic.fracApproxField`.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here. Every proposition is about
a given rotating profile with viscosity one; that a rotating profile exists is the hypothesis of the
fractional chain. -/

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

def latticePeriodize {E : Type*} [NormedAddCommGroup E] (f : Space → E) (x : Space) : E :=
  ∑' j : Lattice, f (x + freq j)

def fracSelfSimilar (α a : ℝ) (U : Space → Space) (T t : ℝ) (x : Space) : Space :=
  (T - t) ^ (-(1 - 1 / (2 * α))) •
    rotatingSlice a U (similarityTime T t) ((T - t) ^ (-(1 / (2 * α))) • (x - center))

def fracSelfSimilarPressure (α a : ℝ) (P : Space → ℝ) (T t : ℝ) (x : Space) : ℝ :=
  (T - t) ^ (-(2 - 1 / α)) *
    P (axialRotation (a * similarityTime T t) ((T - t) ^ (-(1 / (2 * α))) • (x - center)))

def fracApproxField (α a : ℝ) (U : Space → Space) (T t : ℝ) (x : Space) : Space :=
  cutoffField centralCut center (fracSelfSimilar α a U T t) x

def fracApproxPressure (α a : ℝ) (P : Space → ℝ) (T t : ℝ) (x : Space) : ℝ :=
  centralCut x * (fracSelfSimilarPressure α a P T t x - fracSelfSimilarPressure α a P T t pressureAnchor)

def fracSpaceResidual (α a : ℝ) (U : Space → Space) (P : Space → ℝ) (T t : ℝ) (x : Space) : Space :=
  deriv (fun τ => fracApproxField α a U T τ x) t + advectionAt (fracApproxField α a U T t) x
    + fractionalPowerAt α (fracApproxField α a U T t) x + gradientAt (fracApproxPressure α a P T t) x

def fracApproxResidual (α a : ℝ) (U : Space → Space) (P : Space → ℝ) (T t : ℝ) (x : Space) : Space :=
  deriv (fun τ => latticePeriodize (fracApproxField α a U T τ) x) t
    + advectionAt (latticePeriodize (fracApproxField α a U T t)) x
    + fractionalPowerAt α (latticePeriodize (fracApproxField α a U T t)) x
    + gradientAt (latticePeriodize (fracApproxPressure α a P T t)) x

def FracSelfSimilarSolves (α : ℝ) : Prop :=
  ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ), IsRotatingProfile α a 1 U P → ∀ T : ℝ, 0 < T →
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => fracSelfSimilar α a U T z.1 z.2) (Iio T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => fracSelfSimilarPressure α a P T z.1 z.2) (Iio T ×ˢ univ) ∧
    ∀ t < T, ∀ x, divergenceAt (fracSelfSimilar α a U T t) x = 0 ∧
      deriv (fun τ => fracSelfSimilar α a U T τ x) t + advectionAt (fracSelfSimilar α a U T t) x
        + fractionalPowerAt α (fracSelfSimilar α a U T t) x
        + gradientAt (fracSelfSimilarPressure α a P T t) x = 0

def FracSelfSimilarDecay (α : ℝ) : Prop :=
  ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ), IsRotatingProfile α a 1 U P → ∃ C : ℝ,
    ∀ T t : ℝ, 0 < T → T ≤ 1 → 0 ≤ t → t < T → ∀ x : Space,
      (∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (fracSelfSimilar α a U T t) x‖ ≤
        C * ((T - t) ^ (1 / (2 * α)) + ‖x - center‖) ^ (-(2 * α - 1 + j))) ∧
      ‖deriv (fun τ => fracSelfSimilar α a U T τ x) t‖ ≤
        C * ((T - t) ^ (1 / (2 * α)) + ‖x - center‖) ^ (-(4 * α - 1)) ∧
      ‖gradientAt (fracSelfSimilarPressure α a P T t) x‖ ≤
        C * ((T - t) ^ (1 / (2 * α)) + ‖x - center‖) ^ (-(4 * α - 1))

def FracApproxFieldProperties (α : ℝ) : Prop :=
  ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ), IsRotatingProfile α a 1 U P → ∀ T : ℝ, 0 < T →
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => fracApproxField α a U T z.1 z.2) (Iio T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => fracApproxPressure α a P T z.1 z.2) (Iio T ×ˢ univ) ∧
    ∀ t < T, ∀ x, divergenceAt (fracApproxField α a U T t) x = 0 ∧
      (centralRadius / 2 ≤ dist x center →
        fracApproxField α a U T t x = 0 ∧ fracApproxPressure α a P T t x = 0) ∧
      (dist x center ≤ centralRadius / 4 → fracApproxField α a U T t x = fracSelfSimilar α a U T t x)

def FracPointwiseBound (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (f : Space → Space), ContDiff ℝ 3 f → ∀ (x : Space) (r A B L : ℝ), 0 < r → r ≤ 1 →
    Integrable (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) • secondOrderRemainder f x z) →
    (∀ y ∈ Metric.closedBall x r, ‖iteratedFDeriv ℝ 3 f y‖ ≤ B) →
    ‖f x‖ ≤ A → ‖fderiv ℝ f x‖ ≤ A → ‖iteratedFDeriv ℝ 2 f x‖ ≤ A →
    IntegrableOn (fun z : Space => ‖z‖ ^ (-(3 + 2 * α)) * ‖f (x + z)‖) {z | r < ‖z‖} →
    ∫ z in {z | r < ‖z‖}, ‖z‖ ^ (-(3 + 2 * α)) * ‖f (x + z)‖ ≤ L →
    ‖fractionalPowerAt α f x‖ ≤ C * (B * r ^ (3 - 2 * α) + A * r ^ (-(2 * α)) + L)

def FracPeriodizationTail (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : Space → Space, ContDiff ℝ ∞ f →
    (∀ x, f x ≠ 0 → dist x center ≤ centralRadius / 2) → ∀ x ∈ cell,
      ‖fractionalPowerAt α (latticePeriodize f) x - fractionalPowerAt α f x‖ ≤ C * ∫ y, ‖f y‖

def FracSpaceResidualBound (α : ℝ) : Prop :=
  ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ), IsRotatingProfile α a 1 U P → ∃ K : ℝ,
    ∀ T t : ℝ, 0 < T → T ≤ 1 → 0 ≤ t → t < T → ∀ x : Space,
      ‖fracSpaceResidual α a U P T t x‖ ≤ K * (T - t) ^ (-(2 - 3 / (2 * α)))

def FracResidualRegionBound (α : ℝ) (region : Space → Prop) : Prop :=
  ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ), IsRotatingProfile α a 1 U P → ∃ K : ℝ,
    ∀ T t : ℝ, 0 < T → T ≤ 1 → 0 ≤ t → t < T → ∀ x : Space, region x →
      ‖fracSpaceResidual α a U P T t x‖ ≤ K * (T - t) ^ (-(2 - 3 / (2 * α)))

def coreRegion (x : Space) : Prop := dist x center ≤ centralRadius / 4

def shellRegion (x : Space) : Prop := centralRadius / 4 ≤ dist x center ∧ dist x center ≤ centralRadius / 2

def outerRegion (x : Space) : Prop := centralRadius / 2 ≤ dist x center

def FracApproxResidualBound (α : ℝ) : Prop :=
  ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ), IsRotatingProfile α a 1 U P → ∃ K : ℝ,
    ∀ T t : ℝ, 0 < T → T ≤ 1 → 0 ≤ t → t < T → ∀ x : Space,
      ‖fracApproxResidual α a U P T t x‖ ≤ K * (T - t) ^ (-(2 - 3 / (2 * α)))

def FracApproxForcedSolution (α : ℝ) : Prop :=
  ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ), IsRotatingProfile α a 1 U P →
    ∀ T t₁ t₂ : ℝ, 0 < T → t₁ < t₂ → t₂ < T →
      IsFracForcedPeriodicSolution α (fun t => latticePeriodize (fracApproxField α a U T t))
        (fun t => latticePeriodize (fracApproxPressure α a P T t)) (fracApproxResidual α a U P T) t₁ t₂

end Breakdown.Periodic

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Periodic

open MeasureTheory Set Real Filter Topology in
open scoped ContDiff in
/-- Assume `FracApproxFieldProperties α` and `IsRotatingProfile α a 1 U P`. If `0 < T` and `t < T`,
then the field `fracApproxField α a U T t` is smooth on `ℝ³`. The map of time and space is
smooth on `Iio T ×ˢ univ`, and the slice at time `t` is its composition with `y ↦ (t, y)`. -/
theorem field_contDiff {α : ℝ} {a : ℝ} {T : ℝ} {t : ℝ} {U : Space → Space} {P : Space → ℝ} (hA : FracApproxFieldProperties α) (hU : IsRotatingProfile α a 1 U P)
    (hT : 0 < T) (ht : t < T) : ContDiff ℝ ∞ (fracApproxField α a U T t) := by
  have h := (hA a U P hU T hT).1
  rw [contDiff_iff_contDiffAt]
  intro x
  have hm : ((t, x) : ℝ × Breakdown.Space) ∈ Iio T ×ˢ (univ : Set Breakdown.Space) := ⟨ht, trivial⟩
  have h1 := h.contDiffAt ((isOpen_Iio.prod isOpen_univ).mem_nhds hm)
  have h2 : ContDiffAt ℝ ∞ (fun y : Breakdown.Space => ((t, y) : ℝ × Breakdown.Space)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  exact h1.comp x h2

end Breakdown.Periodic

namespace Breakdown.Periodic

open MeasureTheory Set Real Filter Topology Metric in
open scoped ContDiff in
/-- The lattice periodization of `f : ℝ³ → E` does not change under a shift by a unit vector:
`latticePeriodize f (x + unitVector i) = latticePeriodize f x`. -/
theorem periodize_add_unit {E : Type*} [NormedAddCommGroup E] (f : Space → E) (i : Fin 3)
    (x : Space) : latticePeriodize f (x + unitVector i) = latticePeriodize f x := by
  unfold latticePeriodize
  have h := (Equiv.addRight (Pi.single i 1 : Lattice)).tsum_eq (fun j => f (x + freq j))
  rw [← h]
  congr 1
  funext j
  simp only [Equiv.coe_addRight, freq_add_single]
  exact congrArg f (by abel)

open MeasureTheory Set Real Filter Topology Metric in
open scoped ContDiff in
/-- The lattice periodization of every `f : ℝ³ → E` is periodic (`IsPeriodic`), by
`periodize_add_unit`. -/
theorem isPeriodic_periodize {E : Type*} [NormedAddCommGroup E] (f : Space → E) :
    IsPeriodic (latticePeriodize f) := fun i x => periodize_add_unit f i x

end Breakdown.Periodic
