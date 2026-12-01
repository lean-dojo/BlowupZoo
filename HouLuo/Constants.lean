/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Constants.Web
public import HouLuo.ArctanComparison
public import HouLuo.Blowup
public import PDE.Solution.Singularity.FiniteTime.Comparison.QuadraticSystem
import CAS.ExactTactic
import Constants.Propagate
import HouLuo.HalfPeriod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The constants of the Hou–Luo blowup in the web of constants

## Motivation

`HouLuo.lifespan_lt` bounds the lifespan of a solution from the data of Section 4 of Choi, Hou,
Kiselev, Luo, Šverák and Yao by `π L / √(2 I₀)`. The `π` is the constant of the scalar comparison
`QuadraticSystem.right_endpoint_lt_arctan_of_deriv_ge`. The `2` is the coefficient of the second
differential inequality `J' ≥ (2 / L²) I²`, and it comes from a Cauchy–Schwarz step. A better
value of either gives a shorter lifespan, for all data at once and for the sine data of
`HouLuo.sine_lifespan_lt_one`. This module registers these numbers in the web of constants of
`Constants.Web`, with theorems that link them for every value of their inputs, so that
`propagate_constants` proves in Lean what follows from the best values.

## The idea

Five constants, each with its meaning in Lean:

* `houluo.scalar`, upper bounds: the `C` with which real functions with `I' ≥ J`, `J' ≥ c I²`,
  `I (t₀) > 0` and `J (t₀) ≥ 0` on `[t₀, T]` have `T < t₀ + C / √(c I (t₀))`
  (`HouLuo.ScalarComparison`);
* `houluo.schwarz`, lower bounds: the `m` with
  `(m π / L²) I² ≤ ∫₀^{L/2} (g - g (0)) g' cot (π x / L) dx` for every `g` of class `C¹`, where `I`
  is `HouLuo.moment L g`;
* `houluo.coeff`, lower bounds: the `κ` with `J' ≥ (κ / L²) I²` along every solution from
  admissible data, where `I` and `J` are `HouLuo.moment` and `HouLuo.mixedMoment`
  (`HouLuo.SecondInequality`);
* `houluo.lifespan`, upper bounds: the `C` with which every solution on `[0, T]` from the data of
  Section 4 has `T < C L / √(2 I₀)` (`HouLuo.LifespanBound`);
* `houluo.sine`, upper bounds: the bounds of `T` for the solutions of period `1` on `[0, T]` from
  the vorticity `sin 2πx` and the temperature `1 - cos 2πx`.

Three derivations link them, each for every value of its inputs: `κ = 2 m` (`coeff_of_schwarz`),
the lifespan constant `C √(2 / κ)` from the scalar constant `C` (`lifespan_of_scalar`), and the
bound `C √(π / 2)` of the sine data from the lifespan constant `C` (`sine_of_lifespan`). The
condition `houluo.blowup` is the blowup theorem: for every value of the scalar constant and every
value `κ > 0` of the coefficient, no solution from the data of Section 4 is global
(`noGlobalSolution_of_scalar`). Its margin is `κ`.

The paper proves `m = 1` (`HouLuo.pi_div_sq_mul_moment_sq_le`): it drops `cos² ≤ 1` and applies
the Cauchy–Schwarz inequality to `(g - g (0)) cot (π x / L)` and `1`. The level also proves
`m = 2` (`HouLuo.two_mul_pi_div_sq_mul_moment_sq_le`): the inequality for
`(g - g (0)) / sin (π x / L)` and `cos (π x / L)`, whose square has the integral `L / 4` on the
half period, half the length `L / 2`.

## Main results

The proved values: `houluo.scalar` at `π` (`HouLuo.scalarComparison_pi`, LeanPDE's
`QuadraticSystem.right_endpoint_lt_arctan_of_deriv_ge`) and at `√(8 √3)` (`scalar_sqrt`, from
LeanPDE's `QuadraticSystem.right_endpoint_lt_of_deriv_ge`); `houluo.schwarz` at `1`
(`schwarz_one`) and at `2` (`HouLuo.two_mul_pi_div_sq_mul_moment_sq_le`); `houluo.coeff` at `2`
(`HouLuo.secondInequality_two`); `houluo.lifespan` at `π` (`HouLuo.lifespan_lt`); `houluo.sine` at
`3.94` (`HouLuo.sine_lifespan_lt_one`).

`propagate_constants` at the end of the module proves, in the namespace `HouLuo.certified`, the
values that follow from these: `houluo.coeff` at `4`; `houluo.lifespan` at `222144147 / 10⁸`, which
is `π / √2` rounded up, so that every solution on `[0, T]` from the data of Section 4 has
`T < 2.22144147 L / √(2 I₀)`, about `π L / (2 √I₀)`; `houluo.sine` at `696041 / 250000 = 2.784164`
instead of `3.94`; and the condition `houluo.blowup`, with margin `4`.

## Relations

The derivations and the condition are the general theorems of the level with the constants as
variables: `HouLuo.IsAdmissible.two_mul_div_sq_mul_moment_sq_le` (`coeff_of_schwarz`),
`HouLuo.lifespan_lt_of` (`lifespan_of_scalar`), `HouLuo.sine_lifespan_lt_of` (`sine_of_lifespan`)
and `HouLuo.blowup_of` (`noGlobalSolution_of_scalar`). `HouLuo.lifespan_lt`, `HouLuo.blowup` and
`HouLuo.sine_lifespan_lt` are these at `C = π`, `κ = 2`. No module of the library imports this
one; the record of the web reads it.

## What stays open

The level keeps the paper's bounds: `HouLuo.lifespan_lt` states `π L / √(2 I₀)` and
`HouLuo.sine_lifespan_lt_one` states `3.94`; the sharper ones are the theorems of
`HouLuo.certified`.

The best constant of the scalar comparison is `C₀ = √(3/2) ∫₁^∞ (x³ - 1)^(-1/2) dx ≈ 2.9745`, a
computation on paper in the proof in words of the level, registered as an estimate; `π` exceeds it
by less than six percent. The coefficient `κ` is the kernel bound `K ≥ 2` of Lemma 4.1 (b) of the
paper times `m`; the kernel bound is not a variable of the theorems of `HouLuo.Representation`,
so it is not registered. On paper the constant `2` of `two_mul_pi_div_sq_mul_moment_sq_le` is the
best one, with equality for `g (x) = sin (2 π x / L)`; this is not proved here.
-/

@[expose] public noncomputable section

open Set Real MeasureTheory Filter
open scoped Topology
open PDE.Solution.Singularity.FiniteTime.QuadraticSystem (right_endpoint_lt_of_deriv_ge)

namespace HouLuo

/-! ## The constants -/

register_constant houluo.scalar "the constant C of the scalar comparison: for c > 0, functions \
  with I' ≥ J, J' ≥ c I², I(t₀) > 0 and J(t₀) ≥ 0 on [t₀, T] have T < t₀ + C / √(c I(t₀))" upper
  mono (fun _ _ hv hvw I J c t₀ T hc hI hJ h1 h2 h3 h4 h5 h6 ↦
    (hv I J c t₀ T hc hI hJ h1 h2 h3 h4 h5 h6).trans_le
      (add_le_add le_rfl (div_le_div_of_nonneg_right hvw (sqrt_nonneg _))))
  := ScalarComparison

register_constant houluo.schwarz "the constant m of the Cauchy–Schwarz step: \
  (m π / L²) I² ≤ ∫₀^{L/2} (θ - θ(0)) θ' cot(πx/L) dx for every temperature θ of class C¹" lower
  mono (fun _ _ hv hwv L g hL hg ↦ le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwv pi_pos.le) (sq_nonneg L))
    (sq_nonneg _)) (hv L g hL hg))
  := fun m ↦ ∀ (L : ℝ) (g : ℝ → ℝ), 0 < L → ContDiff ℝ 1 g →
    m * π / L ^ 2 * moment L g ^ 2 ≤
      ∫ x in (0 : ℝ)..(L / 2), (g x - g 0) * deriv g x * cot (π * x / L)

register_constant houluo.coeff "the coefficient κ of the second inequality: along a solution from \
  admissible data, J' ≥ (κ / L²) I² for 0 < t < T" lower
  mono (fun _ _ hv hwv L T ω θ h hL h₀ t ht ↦ le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hwv (sq_nonneg L)) (sq_nonneg _)) (hv L T ω θ h hL h₀ t ht))
  := SecondInequality

register_constant houluo.lifespan "the constant C of the lifespan: a solution on [0, T] from data \
  of Section 4 of the paper, with I₀ > 0, has T < C L / √(2 I₀)" upper
  mono (fun _ _ hv hvw L T ω θ hL h h1 h2 h3 h4 hI ↦ (hv L T ω θ hL h h1 h2 h3 h4 hI).trans_le
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvw hL.le) (sqrt_nonneg _)))
  := LifespanBound

register_constant houluo.sine "the lifespan of the solutions of period 1 from the vorticity \
  sin 2πx and the temperature 1 - cos 2πx" upper
  mono (fun _ _ hv hvw T ω θ h hω hθ ↦ (hv T ω θ h hω hθ).trans_le hvw)
  := fun v ↦ ∀ (T : ℝ) (ω θ : ℝ → ℝ → ℝ), IsSolution 1 T ω θ →
    (∀ x, ω x 0 = sin (2 * π * x)) → (∀ x, θ x 0 = 1 - cos (2 * π * x)) → T < v

/-- The conclusion of `HouLuo.blowup` for every period `L > 0` and all data of Section 4 of the
paper: no pair `(ω, θ)` from `ω₀`, `θ₀` is a solution on `[0, T]` for every `T > 0`. -/
def NoGlobalSolution : Prop :=
  ∀ (L : ℝ) (ω₀ θ₀ : ℝ → ℝ), 0 < L → ω₀.Odd → (deriv θ₀).Odd →
    (∀ x ∈ Icc 0 (L / 2), 0 ≤ ω₀ x) → (∀ x ∈ Icc 0 (L / 2), 0 ≤ deriv θ₀ x) →
    0 < moment L θ₀ → ¬ ∃ ω θ : ℝ → ℝ → ℝ,
      (∀ T > 0, IsSolution L T ω θ) ∧ (∀ x, ω x 0 = ω₀ x) ∧ (∀ x, θ x 0 = θ₀ x)

register_condition houluo.blowup "the blowup closes: the coefficient κ of J' ≥ (κ / L²) I² is \
  positive, so no solution from data of Section 4 of the paper is global"
  := NoGlobalSolution

constant_source houluo.scalar "Choi, Hou, Kiselev, Luo, Šverák and Yao, the sketch after (4.9), \
  which states no time; its bound t₀ + 3 (α t₀)^(-1/3) (3 c₀ / 2)^(-2/3), with α = I(0)² and the \
  best t₀, is 4 √(2/3) / √(c₀ I(0))" estimated := 4 * √(2 / 3)
constant_source houluo.scalar "the proof in words of level 4.5, the remark on the constant: \
  C₀ = √(3/2) ∫₁^∞ (x³ - 1)^(-1/2) dx, the best constant, a computation on paper"
  estimated := 2.9745
constant_source houluo.schwarz "Choi, Hou, Kiselev, Luo, Šverák and Yao, the bound of \
  T₂ = (μ/π) ∫₀^{L/2} θ² csc²(μx) dx before (4.9): T₂ ≥ (2/L²) I(t)², which is m = 1"
  printed := 1
constant_source houluo.coeff "Choi, Hou, Kiselev, Luo, Šverák and Yao, before (4.9): \
  dJ/dt ≥ (2/L²) I², the constant c₀ = 2/L² of (4.9)" printed := 2
constant_source houluo.lifespan "Choi, Hou, Kiselev, Luo, Šverák and Yao, Theorem 2.1, which \
  states no time"

/-! ## The proved values -/

attribute [bounds houluo.scalar] scalarComparison_pi
attribute [bounds houluo.schwarz] two_mul_pi_div_sq_mul_moment_sq_le
attribute [bounds houluo.coeff] secondInequality_two
attribute [bounds houluo.lifespan] lifespan_lt
attribute [bounds houluo.sine] sine_lifespan_lt_one

/-- LeanPDE's comparison lemma `QuadraticSystem.right_endpoint_lt_of_deriv_ge`, which bounds the
time by `t₀ + √(8 √3 / (c I (t₀)))`, gives the scalar constant `√(8 √3)`. -/
@[bounds houluo.scalar] theorem scalar_sqrt : houluo.scalar.holds (√(8 * √3)) :=
  fun I J c t₀ T hc hI hJ h1 h2 h3 h4 h5 h6 ↦ by
    have h := right_endpoint_lt_of_deriv_ge hc hI hJ h1 h2 h3 h4 h5 h6
    rwa [sqrt_div' _ (by positivity : (0 : ℝ) ≤ c * I t₀)] at h

/-- The Cauchy–Schwarz step of the level, `HouLuo.pi_div_sq_mul_moment_sq_le`, gives the constant
`m = 1`. -/
@[bounds houluo.schwarz] theorem schwarz_one : houluo.schwarz.holds 1 := fun L g hL hg ↦ by
  simpa only [one_mul] using pi_div_sq_mul_moment_sq_le hL hg

/-! ## The derivations -/

/-- **The coefficient from the Cauchy–Schwarz constant.** For every value `m` of
`houluo.schwarz`, `κ = 2 m` is a value of `houluo.coeff`: along a solution from admissible data,
`J' ≥ (2 m / L²) I²` for `0 < t < T`. -/
@[derives houluo.coeff] theorem coeff_of_schwarz (m : ℝ) (hm : houluo.schwarz.holds m) :
    houluo.coeff.holds (2 * m) := fun L T ω θ h hL h₀ t ht ↦ by
  have ht' := Ioo_subset_Icc_self ht
  have hg := (h.contDiff_temperature ht').of_le one_le_two
  rw [(h.hasDerivAt_mixedMoment hL h₀ ht).deriv]
  exact (h.isAdmissible hL h₀ ht').two_mul_div_sq_mul_moment_sq_le (hm L _ hL hg) hL
    (h.contDiff_vorticity ht') (h.periodic_vorticity t ht') hg

/-- **The lifespan from the scalar constant and the coefficient.** For every value `C` of
`houluo.scalar` and every value `κ > 0` of `houluo.coeff`, `C √(2 / κ)` is a value of
`houluo.lifespan`: a solution on `[0, T]` from data of Section 4 of the paper has
`T < C √(2 / κ) L / √(2 I₀)`. This is `HouLuo.lifespan_lt_of`. -/
@[derives houluo.lifespan] theorem lifespan_of_scalar (C κ : ℝ) (hC : houluo.scalar.holds C)
    (hκ : houluo.coeff.holds κ) (hpos : 0 < κ) : houluo.lifespan.holds (C * √(2 / κ)) :=
  fun _ _ _ _ hL h hω hθ hω₀ hθ₀ hI ↦ lifespan_lt_of hC hκ hpos hL h hω hθ hω₀ hθ₀ hI

/-- **The lifespan of the sine data from the lifespan constant.** For every value `C` of
`houluo.lifespan`, `C √(π / 2)` is a value of `houluo.sine`: the data `sin 2πx`, `1 - cos 2πx` of
period `1` have `I₀ = 1 / π`: `HouLuo.sine_lifespan_lt_of`. -/
@[derives houluo.sine] theorem sine_of_lifespan (C : ℝ) (hC : houluo.lifespan.holds C) :
    houluo.sine.holds (C * √(π / 2)) := by
  intro T ω θ h hω hθ
  have key := sine_lifespan_lt_of hC one_pos zero_le_one one_pos h
    (fun x ↦ by rw [hω, one_mul, div_one]) (fun x ↦ by rw [hθ, one_mul, div_one])
  rwa [mul_one, show 2 * (1 * 1 / π) = (π / 2)⁻¹ by rw [inv_div]; ring, sqrt_inv,
    div_inv_eq_mul] at key

/-! ## The condition -/

/-- **The blowup from the scalar constant and the coefficient.** For every value `C` of
`houluo.scalar` and every value `κ > 0` of `houluo.coeff`, no solution from data of Section 4 of
the paper is global: `HouLuo.blowup_of`. The closing inequality is `0 < κ`. -/
@[closes houluo.blowup] theorem noGlobalSolution_of_scalar (C κ : ℝ) (hC : houluo.scalar.holds C)
    (hκ : houluo.coeff.holds κ) (hpos : 0 < κ) : NoGlobalSolution :=
  fun _ _ _ hL hω hθ hω₀ hθ₀ hI ↦ blowup_of hC hκ hpos hL hω hθ hω₀ hθ₀ hI

end HouLuo

propagate_constants HouLuo.certified
