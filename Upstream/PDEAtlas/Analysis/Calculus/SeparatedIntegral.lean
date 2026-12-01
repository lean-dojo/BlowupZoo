/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Calculus
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Derivatives of an integral of a finite sum of products in separate variables

## Motivation

A radial quadrature rule needs bounds of the derivatives of high order of
`f (r) = ∫ₐᵇ K (r, θ) dθ`, where a proof has a bound of the derivatives in `r` of `K (r, θ)` at
every `θ`. To use it, the derivative has to pass under the integral. For which `K` is this
free of any analysis, and what does it give for a trigonometric table along a curve?

## The idea

If `K (r, θ) = ∑ᵢ uᵢ (r) eᵢ (θ)` is a finite sum of products of a smooth function of `r` and a
continuous function of `θ`, the integral is `∑ᵢ uᵢ (r) ∫ₐᵇ eᵢ`, a finite combination of the
smooth functions `uᵢ`. So `f` is smooth, its `n`-th derivative is `∑ᵢ uᵢ⁽ⁿ⁾ (r) ∫ₐᵇ eᵢ`, and
this is the integral of `∑ᵢ uᵢ⁽ⁿ⁾ (r) eᵢ (θ)`, the `n`-th derivative in `r` of `K (r, θ)`. The
exchange is linearity of a finite sum. A bound `g (θ)` of the derivative at every `θ` then
gives the bound `∫ₐᵇ g` of the derivative of `f`.

A table `P` (`TrigPoly2`) is such a sum in its two variables. Along a smooth curve
`β = β (r)`, with a smooth factor `c (r)` and a continuous weight `χ (θ)`, the function
`c (r) P (β (r), θ) χ (θ)` is separated, with the radial factors
`c (r) · a · cos (k β (r))`, `c (r) · a · sin (k β (r))`. So a bound `B` at every `θ` of the
`n`-th derivative of `r ↦ c (r) P (β (r), θ)` bounds the `n`-th derivative of
`r ↦ ∫ₐᵇ c (r) P (β (r), θ) χ (θ) dθ` by `B ∫ₐᵇ |χ|`.

## Main results

* `integral_of_separated`, `contDiff_integral_of_separated`, `iteratedDeriv_of_separated`,
  `iteratedDeriv_integral_of_separated`, `abs_iteratedDeriv_integral_le_of_separated` (scope:
  all finite families of smooth `uᵢ` and continuous `eᵢ`, all intervals, all orders): the
  integral, its smoothness, the derivative under the integral, and the bound.
* `contDiff_trigMode` (both modes), `TrigPoly2.eval_eq_sum_prod`,
  `TrigPoly2.mul_eval_comp_mul_eq_sum` (all tables): a table as one sum over its index set.
* `TrigPoly2.contDiff_integral_mul_eval_comp_mul`,
  `TrigPoly2.abs_iteratedDeriv_integral_mul_eval_comp_mul_le` (all tables, all smooth factors
  and curves, all continuous weights, all intervals `a ≤ b`, all orders).

## Relations

`PDE.Analysis.Evolution.integral_smul_eq_sum_smul` and `contDiffAt_integral_smul`
(`PDE/Analysis/Evolution/FiniteRankResponse/Separated.lean`) are the same argument for a
response integral `∫₀ᵗ a (s) G (t - s, y) ds` with spatial factors of finite smoothness, with
bounds in `ℝ≥0∞`; the statements here are for interval integrals of real functions and
iterated derivatives on the line. `iteratedDeriv_iteratedDeriv_sum_mul`
(`SeparatedDerivativeBounds.lean`, staged) is the mixed derivative of a separated sum.
`contDiff_trigMode` is public here; PDEAtlas has it as a private lemma of
`TrigPoly2Calculus.lean`. The first user is the radial function of a pair of fields known
through tables in BlowupZoo (`NavierStokes/Nonuniqueness/Exact/OddBall/RadialBound.lean`),
with `β (r) = arctan (r / 22)` and the per-angle bounds of `FrequencyBudget.lean`.

## What stays open

The factors `eᵢ` are continuous; integrable factors would do for the first four statements.
A product of two separated sums is separated, which is not stated: for two tables the product
table `TrigPoly2.mul` serves.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset MeasureTheory
open scoped ContDiff

/-! ### Finite sums of products in separate variables -/

section Separated

variable {ι : Type*} {s : Finset ι} {u e : ι → ℝ → ℝ} {K : ℝ → ℝ → ℝ}

/-- **The integral of a separated sum.** If `K r θ = ∑ᵢ uᵢ (r) eᵢ (θ)` with continuous `eᵢ`,
then `∫ₐᵇ K r θ dθ = ∑ᵢ uᵢ (r) ∫ₐᵇ eᵢ`, for every interval and every `r`. -/
theorem integral_of_separated (he : ∀ i ∈ s, Continuous (e i))
    (hK : ∀ r θ, K r θ = ∑ i ∈ s, u i r * e i θ) (a b r : ℝ) :
    ∫ θ in a..b, K r θ = ∑ i ∈ s, u i r * ∫ θ in a..b, e i θ := by
  have h1 : ∫ θ in a..b, K r θ = ∫ θ in a..b, ∑ i ∈ s, u i r * e i θ :=
    intervalIntegral.integral_congr fun θ _ ↦ hK r θ
  have h2 : ∀ i ∈ s, IntervalIntegrable (fun θ ↦ u i r * e i θ) volume a b := fun i hi ↦
    ((he i hi).const_mul (u i r)).intervalIntegrable a b
  rw [h1, intervalIntegral.integral_finsetSum h2]
  exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _

/-- **The integral of a separated sum is smooth.** If `K r θ = ∑ᵢ uᵢ (r) eᵢ (θ)` with smooth
`uᵢ` and continuous `eᵢ`, then `r ↦ ∫ₐᵇ K r θ dθ` is smooth on the line. -/
theorem contDiff_integral_of_separated (hu : ∀ i ∈ s, ContDiff ℝ ∞ (u i))
    (he : ∀ i ∈ s, Continuous (e i)) (hK : ∀ r θ, K r θ = ∑ i ∈ s, u i r * e i θ) (a b : ℝ) :
    ContDiff ℝ ∞ fun r ↦ ∫ θ in a..b, K r θ := by
  have h : (fun r ↦ ∫ θ in a..b, K r θ) = fun r ↦ ∑ i ∈ s, u i r * ∫ θ in a..b, e i θ :=
    funext fun r ↦ integral_of_separated he hK a b r
  rw [h]
  exact ContDiff.sum fun i hi ↦ (hu i hi).mul contDiff_const

/-- **The derivatives of a separated sum in its first variable.** If
`K r θ = ∑ᵢ uᵢ (r) eᵢ (θ)` with smooth `uᵢ`, the `n`-th derivative in `r` at `x` is
`∑ᵢ uᵢ⁽ⁿ⁾ (x) eᵢ (θ)`, for every `θ`. -/
theorem iteratedDeriv_of_separated (hu : ∀ i ∈ s, ContDiff ℝ ∞ (u i))
    (hK : ∀ r θ, K r θ = ∑ i ∈ s, u i r * e i θ) (n : ℕ) (x θ : ℝ) :
    iteratedDeriv n (fun r ↦ K r θ) x = ∑ i ∈ s, iteratedDeriv n (u i) x * e i θ := by
  have h : (fun r ↦ K r θ) = fun r ↦ ∑ i ∈ s, u i r * e i θ := funext fun r ↦ hK r θ
  have hc : ∀ i ∈ s, ContDiffAt ℝ n (fun r ↦ u i r * e i θ) x := fun i hi ↦
    ((hu i hi).contDiffAt.of_le (by exact_mod_cast le_top)).mul contDiffAt_const
  rw [h, iteratedDeriv_fun_sum hc]
  exact Finset.sum_congr rfl fun i _ ↦ iteratedDeriv_mul_const_field (u i) (e i θ)

/-- **The derivative of the integral of a separated sum is the integral of the derivative.** If
`K r θ = ∑ᵢ uᵢ (r) eᵢ (θ)` with smooth `uᵢ` and continuous `eᵢ`, then for every order `n` and
every `x` the `n`-th derivative of `r ↦ ∫ₐᵇ K r θ dθ` at `x` is the integral over `[a, b]` of
the `n`-th derivative in `r` of `K r θ` at `x`. Both are `∑ᵢ uᵢ⁽ⁿ⁾ (x) ∫ₐᵇ eᵢ`. -/
theorem iteratedDeriv_integral_of_separated (hu : ∀ i ∈ s, ContDiff ℝ ∞ (u i))
    (he : ∀ i ∈ s, Continuous (e i)) (hK : ∀ r θ, K r θ = ∑ i ∈ s, u i r * e i θ) (a b : ℝ)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun r ↦ ∫ θ in a..b, K r θ) x =
      ∫ θ in a..b, iteratedDeriv n (fun r ↦ K r θ) x := by
  have h : (fun r ↦ ∫ θ in a..b, K r θ) = fun r ↦ ∑ i ∈ s, u i r * ∫ θ in a..b, e i θ :=
    funext fun r ↦ integral_of_separated he hK a b r
  have hc : ∀ i ∈ s, ContDiffAt ℝ n (fun r ↦ u i r * ∫ θ in a..b, e i θ) x := fun i hi ↦
    ((hu i hi).contDiffAt.of_le (by exact_mod_cast le_top)).mul contDiffAt_const
  have hL : iteratedDeriv n (fun r ↦ ∫ θ in a..b, K r θ) x =
      ∑ i ∈ s, iteratedDeriv n (u i) x * ∫ θ in a..b, e i θ := by
    rw [h, iteratedDeriv_fun_sum hc]
    exact Finset.sum_congr rfl fun i _ ↦ iteratedDeriv_mul_const_field (u i) _
  have hR : ∫ θ in a..b, iteratedDeriv n (fun r ↦ K r θ) x =
      ∑ i ∈ s, iteratedDeriv n (u i) x * ∫ θ in a..b, e i θ :=
    integral_of_separated (u := fun i _ ↦ iteratedDeriv n (u i) x)
      (K := fun _ θ ↦ iteratedDeriv n (fun r ↦ K r θ) x) he
      (fun _ θ ↦ iteratedDeriv_of_separated hu hK n x θ) a b 0
  exact hL.trans hR.symm

/-- **A bound of the derivatives of the integral of a separated sum from a bound at every
point of the interval.** Let `K r θ = ∑ᵢ uᵢ (r) eᵢ (θ)` with smooth `uᵢ` and continuous `eᵢ`,
and `a ≤ b`. If the `n`-th derivative in `r` of `K r θ` at `x` is at most `g θ` in absolute
value for every `θ ∈ [a, b]`, with `g` continuous, then the `n`-th derivative of
`r ↦ ∫ₐᵇ K r θ dθ` at `x` is at most `∫ₐᵇ g` in absolute value. -/
theorem abs_iteratedDeriv_integral_le_of_separated (hu : ∀ i ∈ s, ContDiff ℝ ∞ (u i))
    (he : ∀ i ∈ s, Continuous (e i)) (hK : ∀ r θ, K r θ = ∑ i ∈ s, u i r * e i θ) {a b : ℝ}
    (hab : a ≤ b) {n : ℕ} {x : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hle : ∀ θ ∈ Set.Icc a b, |iteratedDeriv n (fun r ↦ K r θ) x| ≤ g θ) :
    |iteratedDeriv n (fun r ↦ ∫ θ in a..b, K r θ) x| ≤ ∫ θ in a..b, g θ := by
  have hD : (fun θ ↦ iteratedDeriv n (fun r ↦ K r θ) x) =
      fun θ ↦ ∑ i ∈ s, iteratedDeriv n (u i) x * e i θ :=
    funext fun θ ↦ iteratedDeriv_of_separated hu hK n x θ
  have hc : Continuous fun θ ↦ iteratedDeriv n (fun r ↦ K r θ) x := by
    rw [hD]
    exact continuous_finsetSum _ fun i hi ↦ (he i hi).const_mul _
  rw [iteratedDeriv_integral_of_separated hu he hK a b n x]
  exact (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab (hc.abs.intervalIntegrable a b)
      (hg.intervalIntegrable a b) hle)

end Separated

/-! ### A table along a curve -/

/-- Each of the two modes `trigMode i`, the cosine and the sine, is smooth. -/
theorem contDiff_trigMode {n : WithTop ℕ∞} (i : Fin 2) : ContDiff ℝ n (trigMode i) := by
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

namespace TrigPoly2

variable {Mβ Mθ : ℕ} {R : Type} [Field R] [Algebra R ℝ]

/-- **The value of a table as one sum over its index set**: the four sums of `eval` as a sum
over the tuples `(i, j, k, l)` of the two kinds and the two frequencies. -/
theorem eval_eq_sum_prod (P : TrigPoly2 Mβ Mθ R) (β θ : ℝ) :
    P.eval β θ = ∑ q : Fin 2 × Fin 2 × Fin (Mβ + 1) × Fin (Mθ + 1),
      algebraMap R ℝ (P.coeff q.1 q.2.1 q.2.2.1 q.2.2.2) * trigMode q.1 ((q.2.2.1 : ℕ) * β) *
        trigMode q.2.1 ((q.2.2.2 : ℕ) * θ) := by
  simp only [eval, Fintype.sum_prod_type]

/-- **A table along a curve, with a factor and a weight, is a separated sum.** For all
functions `c`, `β`, `χ` and all `r`, `θ`, the number `c (r) P (β (r), θ) χ (θ)` is the sum over
the terms `q = (i, j, k, l)` of the table of the radial factor
`c (r) · a_q · trigMode i (k β (r))` times the angular factor `trigMode j (l θ) · χ (θ)`. -/
theorem mul_eval_comp_mul_eq_sum (P : TrigPoly2 Mβ Mθ R) (c β χ : ℝ → ℝ) (r θ : ℝ) :
    c r * P.eval (β r) θ * χ θ =
      ∑ q : Fin 2 × Fin 2 × Fin (Mβ + 1) × Fin (Mθ + 1),
        c r * (algebraMap R ℝ (P.coeff q.1 q.2.1 q.2.2.1 q.2.2.2) *
          trigMode q.1 ((q.2.2.1 : ℕ) * β r)) * (trigMode q.2.1 ((q.2.2.2 : ℕ) * θ) * χ θ) := by
  rw [eval_eq_sum_prod, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- The radial factors of `mul_eval_comp_mul_eq_sum` are smooth, for a smooth factor `c` and a
smooth curve `β`. -/
theorem contDiff_mul_coeff_mul_trigMode_comp (P : TrigPoly2 Mβ Mθ R) {c β : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hβ : ContDiff ℝ ∞ β)
    (q : Fin 2 × Fin 2 × Fin (Mβ + 1) × Fin (Mθ + 1)) :
    ContDiff ℝ ∞ fun r ↦ c r * (algebraMap R ℝ (P.coeff q.1 q.2.1 q.2.2.1 q.2.2.2) *
      trigMode q.1 ((q.2.2.1 : ℕ) * β r)) :=
  hc.mul (contDiff_const.mul ((contDiff_trigMode q.1).comp (contDiff_const.mul hβ)))

/-- The angular factors of `mul_eval_comp_mul_eq_sum` are continuous, for a continuous weight
`χ`. -/
theorem continuous_trigMode_mul {χ : ℝ → ℝ} (hχ : Continuous χ)
    (q : Fin 2 × Fin 2 × Fin (Mβ + 1) × Fin (Mθ + 1)) :
    Continuous fun θ ↦ trigMode q.2.1 ((q.2.2.2 : ℕ) * θ) * χ θ :=
  ((continuous_trigMode q.2.1).comp (continuous_const.mul continuous_id)).mul hχ

/-- **The integral in `θ` of a table along a curve is smooth in the parameter.** For a table
`P`, a smooth factor `c`, a smooth curve `β` and a continuous weight `χ`, the function
`r ↦ ∫ₐᵇ c (r) P (β (r), θ) χ (θ) dθ` is smooth on the line, for every interval. -/
theorem contDiff_integral_mul_eval_comp_mul (P : TrigPoly2 Mβ Mθ R) {c β χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hβ : ContDiff ℝ ∞ β) (hχ : Continuous χ) (a b : ℝ) :
    ContDiff ℝ ∞ fun r ↦ ∫ θ in a..b, c r * P.eval (β r) θ * χ θ :=
  contDiff_integral_of_separated (ι := Fin 2 × Fin 2 × Fin (Mβ + 1) × Fin (Mθ + 1))
    (s := Finset.univ)
    (u := fun (q : Fin 2 × Fin 2 × Fin (Mβ + 1) × Fin (Mθ + 1)) r ↦
      c r * (algebraMap R ℝ (P.coeff q.1 q.2.1 q.2.2.1 q.2.2.2) *
        trigMode q.1 ((q.2.2.1 : ℕ) * β r)))
    (e := fun (q : Fin 2 × Fin 2 × Fin (Mβ + 1) × Fin (Mθ + 1)) θ ↦
      trigMode q.2.1 ((q.2.2.2 : ℕ) * θ) * χ θ)
    (K := fun r θ ↦ c r * P.eval (β r) θ * χ θ)
    (fun q _ ↦ P.contDiff_mul_coeff_mul_trigMode_comp hc hβ q)
    (fun q _ ↦ continuous_trigMode_mul hχ q)
    (fun r θ ↦ P.mul_eval_comp_mul_eq_sum c β χ r θ) a b

/-- **The derivatives of the integral in `θ` of a table along a curve, from a bound at every
angle.** Let `P` be a table, `c` a smooth factor, `β` a smooth curve, `χ` a continuous weight
and `a ≤ b`. If the `n`-th derivative of `r ↦ c (r) P (β (r), θ)` at `x` is at most `B` in
absolute value for every `θ ∈ [a, b]`, then the `n`-th derivative of
`r ↦ ∫ₐᵇ c (r) P (β (r), θ) χ (θ) dθ` at `x` is at most `B ∫ₐᵇ |χ|` in absolute value. The
derivative passes under the integral because the integrand is a finite separated sum. -/
theorem abs_iteratedDeriv_integral_mul_eval_comp_mul_le (P : TrigPoly2 Mβ Mθ R)
    {c β χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hβ : ContDiff ℝ ∞ β) (hχ : Continuous χ) {a b : ℝ}
    (hab : a ≤ b) {n : ℕ} {x B : ℝ}
    (hB : ∀ θ ∈ Set.Icc a b, |iteratedDeriv n (fun r ↦ c r * P.eval (β r) θ) x| ≤ B) :
    |iteratedDeriv n (fun r ↦ ∫ θ in a..b, c r * P.eval (β r) θ * χ θ) x| ≤
      B * ∫ θ in a..b, |χ θ| := by
  have hle : ∀ θ ∈ Set.Icc a b,
      |iteratedDeriv n (fun r ↦ c r * P.eval (β r) θ * χ θ) x| ≤ B * |χ θ| := fun θ hθ ↦ by
    rw [iteratedDeriv_mul_const_field (fun r ↦ c r * P.eval (β r) θ) (χ θ), abs_mul]
    exact mul_le_mul_of_nonneg_right (hB θ hθ) (abs_nonneg _)
  have h := abs_iteratedDeriv_integral_le_of_separated
    (ι := Fin 2 × Fin 2 × Fin (Mβ + 1) × Fin (Mθ + 1)) (s := Finset.univ)
    (u := fun (q : Fin 2 × Fin 2 × Fin (Mβ + 1) × Fin (Mθ + 1)) r ↦
      c r * (algebraMap R ℝ (P.coeff q.1 q.2.1 q.2.2.1 q.2.2.2) *
        trigMode q.1 ((q.2.2.1 : ℕ) * β r)))
    (e := fun (q : Fin 2 × Fin 2 × Fin (Mβ + 1) × Fin (Mθ + 1)) θ ↦
      trigMode q.2.1 ((q.2.2.2 : ℕ) * θ) * χ θ)
    (K := fun r θ ↦ c r * P.eval (β r) θ * χ θ)
    (fun q _ ↦ P.contDiff_mul_coeff_mul_trigMode_comp hc hβ q)
    (fun q _ ↦ continuous_trigMode_mul hχ q)
    (fun r θ ↦ P.mul_eval_comp_mul_eq_sum c β χ r θ) hab (g := fun θ ↦ B * |χ θ|)
    (continuous_const.mul hχ.abs) hle
  exact h.trans (le_of_eq (intervalIntegral.integral_const_mul B fun θ ↦ |χ θ|))

end TrigPoly2

end PDE.Analysis
