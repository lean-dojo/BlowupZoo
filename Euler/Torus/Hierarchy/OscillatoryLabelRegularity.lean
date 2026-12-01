/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/OscillatoryLabelRegularity.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.ReferenceComparison
public import Euler.Torus.Flow.HigherFlowBounds
public import Euler.Torus.Hierarchy.LinearODEParameterDependence
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Variation of constants and Gronwall's inequality with the weight of the seed

A bound `|y(v)|/g(v) ≤ K |y(u)|/g(u)`, `u ≤ v`, for the solutions of `∂ₜy = A y` against a weight
`g > 0` passes to the system with a source and to a perturbed coefficient. By
`TorusEuler.weighted_linearODE_forced_norm_le`, a solution of `∂ₜx = A x + f` on `[a, b]` then
satisfies `|x(t)|/g(t) ≤ K (|x(a)|/g(a) + ∫ₐᵗ |f|/g)`. `TorusEuler.weighted_near_label_forward`
gives `|x(t)|/g(t) ≤ e K |x(a)|/g(a)` for `∂ₜx = A₁ x` when `|A₁ - A| ≤ 1/K` and `b - a ≤ 1`.
`Euler.Torus.Hierarchy.OscillatoryDerivativeEstimates` and
`Euler.Torus.Hierarchy.SeedDerivativeBudgets` use the two.

## Motivation

If the solutions of a linear system grow no faster than a weight `γ` at the origin, what follows
at a nearby label, and for the system with a source? This module holds the estimates of the
proof of Lemma 5.3 of the paper (Section 5.4) in the coordinates of a fixed plane: the estimate
with a source that leads to (5.23), and the passage from the origin to a label of the envelope.
The bounds (5.19) to (5.22) for the seed and for the oscillatory corrections rest on them.

## The idea

The hypothesis is a bound for the solutions `y` of `∂ₜy = A y`, measured against a positive
weight: `|y(t)|/γ(t) ≤ K |y(t')|/γ(t')` for `t' ≤ t`. This is the first condition of (5.5), where
`γ` is the size of the seed at the origin. Dividing by the weight turns it into a bound without
weight for the system with the generator `A - (γ'/γ) Id`, which `x/γ` solves when `x` solves the
original one. Variation of constants then bounds a solution with a source `f` by its initial
value and the time integral of `|f|/γ`. A perturbation `R` of the coefficient is treated as the
source `R x`, and Gronwall's inequality gives the factor `exp(K ∫ |R|)`. The weights cancel
because the hypothesis is a ratio of values of `γ`. If `|R| ≤ 1/K` on an interval of length at
most one, the factor is at most `e`.

## Main results

* **lemma** `TorusEuler.weighted_linearODE_forced_norm_le`: let `A` and `f` be continuous on
  `[a, b]`, let `g > 0` have a continuous derivative, and let the solutions of `∂ₜy = A y` satisfy
  `|y(v)|/g(v) ≤ K |y(u)|/g(u)` for `u ≤ v` in `[a, b]`. Then a solution of `∂ₜx = A x + f`
  satisfies `|x(t)|/g(t) ≤ K (|x(a)|/g(a) + ∫ₐᵗ |f|/g)`.
* **lemma** `TorusEuler.weighted_linearODE_perturbation_bounds`: under the same hypothesis, with
  `K ≥ 0`, a solution of `∂ₜx = (A + R) x` with `|R| ≤ ρ` satisfies
  `|x(t)|/g(t) ≤ K (|x(a)|/g(a)) exp(K D)` with `D = ∫ₐᵗ ρ`, and for a solution `y` of
  `∂ₜy = A y`,
  `|x(t) - y(t)|/g(t) ≤ K |x(a) - y(a)|/g(a) + K² (|x(a)|/g(a)) exp(K D) D`.
* **lemma** `TorusEuler.weighted_near_label_forward`: if `K > 0`, `b - a ≤ 1` and
  `|A₁ - A| ≤ 1/K` on `[a, b]`, then a solution of `∂ₜx = A₁ x` satisfies
  `|x(t)|/g(t) ≤ e K |x(a)|/g(a)`.

## Relations

The module adds the weight to two estimates of `Euler.Torus.Amplification.ReferenceComparison`:
`TorusEuler.linearODE_forced_norm_le` and `TorusEuler.linearODE_perturbation_bounds`.
`weighted_near_label_forward` is the first bound of `weighted_linearODE_perturbation_bounds`
with the perturbation `A₁ - A`.

`Euler.Torus.Hierarchy.OscillatoryDerivativeEstimates` uses `weighted_linearODE_forced_norm_le`
for every derivative of the transverse equation in label and phase.
`Euler.Torus.Hierarchy.SeedDerivativeBudgets` uses `weighted_near_label_forward` to pass the
forward bound from the origin to the labels of the envelope, and
`Euler.Torus.Amplification.LocalizedAmplitudeComparison` uses
`weighted_linearODE_perturbation_bounds` to compare the seed at a label with the seed at the
origin, which gives (5.19).

## What stays open

The forward bound at the origin is a hypothesis: it is the first condition of (5.5), which the
folders `Amplification` and `Launch` prove for the waves of the construction. That the
coefficient at a label of the envelope differs from the coefficient at the origin by at most
`1/K` needs the bound for the label derivative of the coefficient and the small radius of the
envelope, which are proved in `Euler.Torus.Hierarchy.SeedDerivativeBudgets`. The lemmas are for
one system at a time and say nothing about derivatives in the label.
-/

@[expose] public section

open Set MeasureTheory
open scoped NNReal

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def weightedGenerator (A : E →L[ℝ] E) (g dg : ℝ) : E →L[ℝ] E :=
  A - (dg / g) • ContinuousLinearMap.id ℝ E

private theorem continuousOn_weightedGenerator {A : ℝ → E →L[ℝ] E} {g dg : ℝ → ℝ}
    {I : Set ℝ} (hA : ContinuousOn A I) (hg : ContinuousOn g I) (hdg : ContinuousOn dg I)
    (hg₀ : ∀ t ∈ I, 0 < g t) :
    ContinuousOn (fun t => weightedGenerator (A t) (g t) (dg t)) I :=
  hA.sub ((hdg.div hg fun t ht => (hg₀ t ht).ne').smul continuousOn_const)

private theorem hasDerivWithinAt_weighted {A : E →L[ℝ] E} {g : ℝ → ℝ} {dg : ℝ}
    {x : ℝ → E} {f : E} {I : Set ℝ} {t : ℝ} (hg₀ : 0 < g t)
    (hg : HasDerivWithinAt g dg I t) (hx : HasDerivWithinAt x (A (x t) + f) I t) :
    HasDerivWithinAt (fun u => (g u)⁻¹ • x u)
      (weightedGenerator A (g t) dg ((g t)⁻¹ • x t) + (g t)⁻¹ • f) I t := by
  refine ((hg.inv hg₀.ne').smul hx).congr_deriv ?_
  change (g t)⁻¹ • (A (x t) + f) + (-dg / g t ^ 2) • x t =
    (A - (dg / g t) • ContinuousLinearMap.id ℝ E) ((g t)⁻¹ • x t) + (g t)⁻¹ • f
  have heq : -dg / g t ^ 2 = -(dg / g t * (g t)⁻¹) := by field_simp
  calc
    _ = (g t)⁻¹ • A (x t) + (g t)⁻¹ • f - (dg / g t * (g t)⁻¹) • x t := by
      rw [smul_add, heq, neg_smul, sub_eq_add_neg]
    _ = _ := by
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_smul]
      abel

private theorem hasDerivWithinAt_unweighted {A : E →L[ℝ] E} {g : ℝ → ℝ} {dg : ℝ}
    {y : ℝ → E} {I : Set ℝ} {t : ℝ} (hg₀ : 0 < g t)
    (hg : HasDerivWithinAt g dg I t)
    (hy : HasDerivWithinAt y (weightedGenerator A (g t) dg (y t)) I t) :
    HasDerivWithinAt (fun u => g u • y u) (A (g t • y t)) I t := by
  refine (hg.smul hy).congr_deriv ?_
  change g t • ((A - (dg / g t) • ContinuousLinearMap.id ℝ E) (y t)) + dg • y t =
    A (g t • y t)
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_sub, smul_smul, map_smul]
  rw [show g t * (dg / g t) = dg by field_simp]
  abel

private theorem norm_inv_weight_smul (x : E) {g : ℝ} (hg : 0 < g) :
    ‖g⁻¹ • x‖ = ‖x‖ / g := by
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hg.le), div_eq_mul_inv, mul_comm]

private theorem weightedGenerator_stable {A : ℝ → E →L[ℝ] E} {g dg : ℝ → ℝ} {a b K : ℝ}
    (hg₀ : ∀ t ∈ Icc a b, 0 < g t) (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (dg t) (Icc a b) t)
    (hStable : ∀ x : ℝ → E,
      (∀ t ∈ Icc a b, HasDerivWithinAt x (A t (x t)) (Icc a b) t) →
      ∀ u ∈ Icc a b, ∀ t ∈ Icc u b, ‖x t‖ / g t ≤ K * (‖x u‖ / g u)) :
    ∀ y : ℝ → E, (∀ t ∈ Icc a b,
      HasDerivWithinAt y (weightedGenerator (A t) (g t) (dg t) (y t)) (Icc a b) t) →
      ∀ u ∈ Icc a b, ∀ t ∈ Icc u b, ‖y t‖ ≤ K * ‖y u‖ := by
  intro y hy u hu t ht
  have ht' : t ∈ Icc a b := ⟨hu.1.trans ht.1, ht.2⟩
  have h := hStable (fun v => g v • y v)
    (fun v hv => hasDerivWithinAt_unweighted (hg₀ v hv) (hg v hv) (hy v hv)) u hu t ht
  simpa only [norm_smul_of_nonneg (hg₀ u hu).le, norm_smul_of_nonneg (hg₀ t ht').le,
    mul_comm (g u), mul_comm (g t), mul_div_cancel_right₀ _ (hg₀ u hu).ne',
    mul_div_cancel_right₀ _ (hg₀ t ht').ne'] using h

variable [CompleteSpace E]

/-- The weighted forward estimate for a forced linear ODE in fixed
coordinates, with the exact time integral of the normalized forcing. Statement: let `A` and `f`
be continuous on `[a, b]`, let `g > 0` have the continuous derivative `dg` on `[a, b]`, and let
every solution `y` of `∂ₜy = A y` on `[a, b]` satisfy `‖y v‖ / g v ≤ K * (‖y u‖ / g u)` for
`u ≤ v`. Then a solution `x` of `∂ₜx = A x + f` satisfies
`‖x t‖ / g t ≤ K * (‖x a‖ / g a + ∫ u in a..t, ‖f u‖ / g u)` for `t ∈ [a, b]`. This is the
variation of constants that gives (5.23), and the estimate of order zero in the bounds for all
derivatives of the transverse equation. The proof divides by the weight, which gives a system
with the generator `A - (dg / g) Id` and a bound without weight, and applies
`linearODE_forced_norm_le`. -/
theorem weighted_linearODE_forced_norm_le {A : ℝ → E →L[ℝ] E} {g dg : ℝ → ℝ}
    {x f : ℝ → E} {a b t K : ℝ}
    (hA : ContinuousOn A (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hg₀ : ∀ u ∈ Icc a b, 0 < g u)
    (hg : ∀ u ∈ Icc a b, HasDerivWithinAt g (dg u) (Icc a b) u)
    (hdg : ContinuousOn dg (Icc a b))
    (hStable : ∀ y : ℝ → E,
      (∀ u ∈ Icc a b, HasDerivWithinAt y (A u (y u)) (Icc a b) u) →
      ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, ‖y v‖ / g v ≤ K * (‖y u‖ / g u))
    (hx : ∀ u ∈ Icc a b, HasDerivWithinAt x (A u (x u) + f u) (Icc a b) u)
    (ht : t ∈ Icc a b) :
    ‖x t‖ / g t ≤ K * (‖x a‖ / g a + ∫ u in a..t, ‖f u‖ / g u) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hgc := HasDerivWithinAt.continuousOn hg
  have hW := continuousOn_weightedGenerator hA hgc hdg hg₀
  have hF : ContinuousOn (fun u => (g u)⁻¹ • f u) (Icc a b) :=
    (hgc.inv₀ fun u hu => (hg₀ u hu).ne').smul hf
  have h := linearODE_forced_norm_le hW hF (weightedGenerator_stable hg₀ hg hStable)
    (fun u hu => hasDerivWithinAt_weighted (hg₀ u hu) (hg u hu) (hx u hu)) ht
  rw [norm_inv_weight_smul _ (hg₀ t ht), norm_inv_weight_smul _ (hg₀ a ha)] at h
  have heq : (∫ u in a..t, K * ‖(g u)⁻¹ • f u‖) = ∫ u in a..t, K * (‖f u‖ / g u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    change K * ‖(g u)⁻¹ • f u‖ = K * (‖f u‖ / g u)
    rw [norm_inv_weight_smul _ (hg₀ u ⟨hu.1, hu.2.trans ht.2⟩)]
  rw [heq, intervalIntegral.integral_const_mul, ← mul_add] at h
  exact h

/-- A perturbation of the center coefficient preserves the weighted forward
estimate with the exponential of its integrated size. The second conclusion
also compares solutions at the label and center. Statement: let `A`, `R` and `ρ` be continuous
on `[a, b]` with `‖R u‖ ≤ ρ u`, let `g > 0` have a continuous derivative, and let the solutions
of `∂ₜz = A z` satisfy the weighted forward bound with a constant `K ≥ 0`. Let `x` solve
`∂ₜx = (A + R) x` and `y` solve `∂ₜy = A y`, and put `D = ∫ u in a..t, ρ u`. Then
`‖x t‖ / g t ≤ K * (‖x a‖ / g a) * exp (K * D)` and
`‖x t - y t‖ / g t ≤ K * (‖x a - y a‖ / g a) + K ^ 2 * (‖x a‖ / g a) * exp (K * D) * D`.
With `A` the coefficient at the origin and `A + R` the coefficient at a label, the first bound
gives the forward bound at the label and the second the distance of the seed at the label from
the seed at the origin, as in the proof of (5.19). The proof divides by the weight and applies
`linearODE_perturbation_bounds`, which is Gronwall's inequality. -/
theorem weighted_linearODE_perturbation_bounds
    {A R : ℝ → E →L[ℝ] E} {g dg ρ : ℝ → ℝ} {x y : ℝ → E} {a b t K : ℝ}
    (hK : 0 ≤ K) (hA : ContinuousOn A (Icc a b)) (hR : ContinuousOn R (Icc a b))
    (hρ : ContinuousOn ρ (Icc a b)) (hRρ : ∀ u ∈ Icc a b, ‖R u‖ ≤ ρ u)
    (hg₀ : ∀ u ∈ Icc a b, 0 < g u)
    (hg : ∀ u ∈ Icc a b, HasDerivWithinAt g (dg u) (Icc a b) u)
    (hdg : ContinuousOn dg (Icc a b))
    (hStable : ∀ z : ℝ → E,
      (∀ u ∈ Icc a b, HasDerivWithinAt z (A u (z u)) (Icc a b) u) →
      ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, ‖z v‖ / g v ≤ K * (‖z u‖ / g u))
    (hx : ∀ u ∈ Icc a b, HasDerivWithinAt x (A u (x u) + R u (x u)) (Icc a b) u)
    (hy : ∀ u ∈ Icc a b, HasDerivWithinAt y (A u (y u)) (Icc a b) u)
    (ht : t ∈ Icc a b) :
    let D := ∫ u in a..t, ρ u
    ‖x t‖ / g t ≤ K * (‖x a‖ / g a) * Real.exp (K * D) ∧
      ‖x t - y t‖ / g t ≤ K * (‖x a - y a‖ / g a) +
        K ^ 2 * (‖x a‖ / g a) * Real.exp (K * D) * D := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  let B (u : ℝ) := weightedGenerator (A u) (g u) (dg u)
  have hB : ContinuousOn B (Icc a b) :=
    continuousOn_weightedGenerator hA (HasDerivWithinAt.continuousOn hg) hdg hg₀
  have hx' (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt (fun v => (g v)⁻¹ • x v)
      (B u ((g u)⁻¹ • x u) + R u ((g u)⁻¹ • x u)) (Icc a b) u := by
    simpa only [map_smul] using hasDerivWithinAt_weighted (hg₀ u hu) (hg u hu) (hx u hu)
  have hy' (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt (fun v => (g v)⁻¹ • y v)
      (B u ((g u)⁻¹ • y u)) (Icc a b) u := by
    have h : HasDerivWithinAt y (A u (y u) + 0) (Icc a b) u := by simpa using hy u hu
    simpa only [smul_zero, add_zero] using hasDerivWithinAt_weighted (hg₀ u hu) (hg u hu) h
  have h := linearODE_perturbation_bounds hK hB hR hρ hRρ
    (weightedGenerator_stable hg₀ hg hStable) hx' hy' ht
  simpa only [← smul_sub, norm_inv_weight_smul _ (hg₀ t ht), norm_inv_weight_smul _ (hg₀ a ha)] using h

/-- In the fixed transverse coordinates, the origin propagator gives the
label propagator used in (5.23) when the coefficient change is at most the
reciprocal of the origin bound and the time interval has length at most one. Statement: let
`K > 0` and `b - a ≤ 1`, let `A` and `A₁` be continuous on `[a, b]` with `‖A₁ u - A u‖ ≤ K⁻¹`, let
`g > 0` have a continuous derivative, and let the solutions of `∂ₜz = A z` satisfy the weighted
forward bound with the constant `K`. Then every solution `x` of `∂ₜx = A₁ x` satisfies
`‖x t‖ / g t ≤ exp 1 * K * (‖x a‖ / g a)` for `t ∈ [a, b]`. In the paper `K` is the cube of the
number that bounds the parent, `A` is the coefficient `M⊥` at the origin and `A₁` the
coefficient at a label of the envelope, and the result is the factor `e K` of (5.23). The proof
is the first bound of `weighted_linearODE_perturbation_bounds` with `ρ = K⁻¹`. -/
theorem weighted_near_label_forward {A A₁ : ℝ → E →L[ℝ] E} {g dg : ℝ → ℝ}
    {x : ℝ → E} {a b t K : ℝ}
    (hK : 0 < K) (hT : b - a ≤ 1) (hA : ContinuousOn A (Icc a b))
    (hA₁ : ContinuousOn A₁ (Icc a b))
    (hchange : ∀ u ∈ Icc a b, ‖A₁ u - A u‖ ≤ K⁻¹)
    (hg₀ : ∀ u ∈ Icc a b, 0 < g u)
    (hg : ∀ u ∈ Icc a b, HasDerivWithinAt g (dg u) (Icc a b) u)
    (hdg : ContinuousOn dg (Icc a b))
    (hCenter : ∀ z : ℝ → E,
      (∀ u ∈ Icc a b, HasDerivWithinAt z (A u (z u)) (Icc a b) u) →
      ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, ‖z v‖ / g v ≤ K * (‖z u‖ / g u))
    (hx : ∀ u ∈ Icc a b, HasDerivWithinAt x (A₁ u (x u)) (Icc a b) u)
    (ht : t ∈ Icc a b) :
    ‖x t‖ / g t ≤ Real.exp 1 * K * (‖x a‖ / g a) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hx' (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt x (A u (x u) + (A₁ u - A u) (x u)) (Icc a b) u := by
    simpa only [sub_apply, add_sub_cancel] using hx u hu
  have hy (u : ℝ) (_ : u ∈ Icc a b) :
      HasDerivWithinAt (fun _ => (0 : E)) (A u 0) (Icc a b) u := by
    simpa only [map_zero] using hasDerivWithinAt_const u (Icc a b) (0 : E)
  have h := (weighted_linearODE_perturbation_bounds hK.le hA (hA₁.sub hA)
    continuousOn_const hchange hg₀ hg hdg hCenter hx' hy ht).1
  have hD : K * ∫ _ in a..t, K⁻¹ ≤ 1 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a), ← mul_assoc,
      mul_inv_cancel₀ hK.ne', one_mul]
    linarith [ht.2]
  calc
    _ ≤ K * (‖x a‖ / g a) * Real.exp (K * ∫ _ in a..t, K⁻¹) := h
    _ ≤ K * (‖x a‖ / g a) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hD)
        (mul_nonneg hK.le (div_nonneg (norm_nonneg _) (hg₀ a ha).le))
    _ = _ := by ring

end TorusEuler
