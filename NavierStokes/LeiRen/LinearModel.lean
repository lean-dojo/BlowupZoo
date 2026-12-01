/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.LeiRen.Bessel
import NavierStokes.LeiRen.AxisData
import NavierStokes.Profiles.Natural.Entrance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Questions.NavierStokes

/-!
# The linear model of the inner core, with explicit constants

## Motivation

How large is the exit margin of the inner core, in numbers, and for which parameters? Near the
axis the leading profile is the stress-free core: a solution `(f, U)` of the natural profile
system (`NavierStokes.NaturalProfile.IsNaturalSolution`) with axis data `U(0, η) = 4η + j` and
`f(0, η) = F₀(η)`. The default library constructs it by a contraction about the comparison
profile `F₀ B(Λ X χ / 2)` of the paper that it formalizes (second entry of the References), for
every `Λ` beyond an existential threshold and every normalization `C` beyond its normalization
threshold, and proves the exit margin `coneSize f U (4/Λ, η) > 9/4`
(`NavierStokes.NaturalEntrance.exists_entranceProfile`, `EntranceProfile.cone_margin`). Lei and
Ren freeze the coefficients of the system at the axis. The resulting linear model has the
explicit solution

`f^m(X, η) = F₀(η) B((X/2)(Λ χ(η) + β(η)))`, `U^m(X, η) = 4η + j - Z∗(η) X / (2 L(η))`,

with `B = AxisSeries.bessel 1`, `β = (3 - h + jη)/L` and `χ` the cutoff with `σ = j/500`. For
`Λ ≠ 0` it is the comparison profile of the default library with `χ` replaced by `χ + β/Λ`
(`swirl_eq_profile`). For `0 < h ≤ 1/100`, `0 < j ≤ 1/20`, `Λ ≥ 500` and `F₀(η) ≥ 0`, on the
core rectangle `0 ≤ ΛX ≤ 41/10`, `|η| ≤ 1`, the model lies below that comparison profile by at
most `(33/10) F₀ / Λ` (`reference_sub_swirl_mem`). This module proves the properties of the
model with every constant explicit, above all the exit margin `3`.

The module belongs to question `perturbation` (Hou's first question, thought experiment
`perturb`): the margin of the cone size over the threshold `2` of the cone is the room that a
change of the core profile has at the exit, and `NavierStokes.LeiRen.ExitTransfer` turns it
into an explicit tolerance. It is no statement about a perturbed flow. The identity
`amplitude_eq_realAmplitude` between two normalizations belongs to question `zoom` (Hou's fifth
question): it translates the normalization constant of Lei and Ren, whose size
`NavierStokes.LeiRen.Scales` bounds from below, into that of the default library.

## The idea

The model is explicit, so every claim is an inequality for the series and for elementary
functions of the axial variable. On the core rectangle the argument of the series stays in an
interval on which the series lies between `1/4` and `1` and its derivative between `-1/2` and
`-1/8`. The cone size is the sum of an angular term, the logarithmic slope of the swirl, and an
axial term, the square of the slope of the axial velocity over the product of the swirl and its
slope. At the exit radius one of the two terms exceeds `3`. Where the cutoff is close to one,
the argument of the series is close to `2`, and the logarithmic slope of the series there
exceeds `3`. Where the cutoff is not close to one, the point lies near the zero of `H∗`. There
the slope of the axial velocity is bounded below by a multiple of `j`, and the swirl is small
because its amplitude is at most `Λ⁻²`, so the axial term exceeds `3` once `Λ ≥ j⁻²`. The
amplitude of Lei and Ren satisfies this smallness, because its exponent is nonnegative.

That the explicit formulas solve the frozen equations is checked first. In the radial variable the
swirl solves the Bessel equation `X ∂_X² f^m + 2 ∂_X f^m = -((Λχ + β)/2) f^m`
(`radialDifferential_swirl`), the axial profile is affine in the radius
(`radialDifferential_axial`), and `β L = -(W∗ + h (1 - 2ηU∗))` (`beta_mul_L`). With the
transport identity of the amplitude these give the two profile equations with coefficients
frozen at the axis (`frozen_angular`, `frozen_axial`).

For the bounds, `arg_mem` keeps the argument `(X/2)(Λχ + β)` in `[0, 21/10]` for
`0 ≤ ΛX ≤ 41/10`, `|η| ≤ 1` and `Λ ≥ 500`. Where `χ ≥ 99/100` the angular coordinate `p₁` alone
exceeds `3` (`three_lt_p1`). Where `χ ≤ 99/100` the point lies in `(-j/4, -j/5)` with
`H∗ < j/50` (`AxisData.abs_H_lt_of_chi_le`, `AxisData.mem_Ioo_of_abs_H_lt`), and there the axial
term `p₂²/p₁` exceeds `3` (`three_lt_axial`, with `AxisData.Z_gt`).

## Main results

* **definition** `NavierStokes.LeiRen.LinearModel.swirl`,
  `NavierStokes.LeiRen.LinearModel.axial`: the two profiles `f^m` and `U^m` of the model, with
  the coefficient `NavierStokes.LeiRen.LinearModel.beta` (`β`) and the radial decay rate
  `NavierStokes.LeiRen.LinearModel.rate` (`Λχ + β`).
* **definition** `NavierStokes.LeiRen.LinearModel.amplitude`: `F₀(η) = C⁻¹ exp(-Λ G(η))` with
  the exponent `NavierStokes.LeiRen.LinearModel.exponent`,
  `G(η) = ∫_{η₀}^{η} L H∗ / (H∗² + σ²)`, for an arbitrary base point `η₀`. It is the amplitude
  of Lei and Ren when `η₀` is the zero of `H∗`.
* **family** `NavierStokes.LeiRen.LinearModel.frozen_angular`,
  `NavierStokes.LeiRen.LinearModel.frozen_axial`: the object is the linear model. It satisfies
  the natural profile equations with coefficients frozen at the axis, with `∂_η f / f` replaced
  by `F₀'/F₀` and the terms with a factor `X` dropped (`frozen_angular`, `frozen_axial`), for
  every real `X` where `L(η) ≠ 0`; the angular identity also assumes `F₀(η) ≠ 0` and the
  transport identity of the amplitude at this `η`. The axis values are `F₀` and `4η + j`
  (`NavierStokes.LeiRen.LinearModel.swirl_axis`, `NavierStokes.LeiRen.LinearModel.axial_axis`).
* **family** `NavierStokes.LeiRen.LinearModel.swirl_eq_profile`: for `Λ ≠ 0` the swirl of the
  model is the comparison profile of the default library with `χ` replaced by `χ + β/Λ`, in the
  scaled radius `Y = ΛX`.
* **family** `NavierStokes.LeiRen.LinearModel.swirl_mem`,
  `NavierStokes.LeiRen.LinearModel.neg_partialY_swirl_mem`: for `0 < h ≤ 1/100`, `0 < j ≤ 1/20`,
  `Λ ≥ 500`, `0 ≤ ΛX ≤ 41/10`, `|η| ≤ 1` and `F₀(η) > 0`: `F₀/4 < f^m ≤ F₀` and
  `F₀ (Λχ + β)/16 < -∂_X f^m ≤ F₀ (Λχ + β)/4`. In particular `∂_X f^m < 0` on this rectangle,
  also at the zero of `H∗`.
* **family** `NavierStokes.LeiRen.LinearModel.reference_sub_swirl_mem`: for the same `h`, `j`,
  `Λ`, `X`, `η` and `F₀(η) ≥ 0`, the comparison profile `F₀ B(ΛXχ/2)` of the default library
  minus the swirl of the model lies in `[0, (33/10) F₀ / Λ]`. This bounds the difference of two
  explicit profiles; it does not identify nonlinear solutions.
* **family** `NavierStokes.LeiRen.LinearModel.three_lt_p1`,
  `NavierStokes.LeiRen.LinearModel.three_lt_axial`: the two regional exit bounds at `X = 4/Λ`,
  for `0 < h ≤ 1/100`, `0 < j ≤ 1/20` and `Λ ≥ 500`. Where `|η| ≤ 1`, `F₀(η) ≠ 0` and
  `χ(η) ≥ 99/100`, the angular coordinate `p₁` exceeds `3`. At a point `η ∈ (-j/4, -j/5)` with
  `H∗(η) < j/50`, `P(η) ≤ -1`, `P'(η) ≤ 0`, `0 < F₀(η) ≤ Λ⁻²` and `Λ ≥ j⁻²`, the axial term
  `p₂²/p₁` exceeds `3`.
* **family** `NavierStokes.LeiRen.LinearModel.three_lt_coneSize_of_amplitude`: the exit bound.
  Let `0 < h ≤ 1/100`, `0 < j ≤ 1/20`, `Λ ≥ 500`, `j² Λ ≥ 1`, and fix `η ∈ [-1, 1]` with
  `0 < F₀(η)` and `F₀(η) Λ² ≤ 1`. If `η ∈ (-j/4, -j/5)`, let also `P(η) ≤ -1` and `P'(η) ≤ 0`
  for the axis pressure `P` (`P'` is `deriv P`). Then `coneSize f^m U^m (4/Λ, η) > 3`. The
  statement is pointwise in `η`, for every parameter in the range. It is about the model, not
  about the nonlinear core.
* **family** `NavierStokes.LeiRen.LinearModel.three_lt_coneSize`,
  `NavierStokes.LeiRen.LinearModel.three_lt_coneSize_of_pressureBounds`: the exit bound with
  every hypothesis on the amplitude and the pressure discharged. This covers the pressure data
  of the default library (`three_lt_coneSize`) and the pressure bounds of Lei and Ren
  (`three_lt_coneSize_of_pressureBounds`), for all `|η| ≤ 1`. For `0 < h ≤ 1/100`,
  `0 < j ≤ 1/20`, `Λ ≥ 500`, `Λ ≥ j⁻²`, `C ≥ Λ²`, the zero `η₀ ∈ (-j/4, -j/5)` of `H∗` and the
  amplitude `C⁻¹ exp(-ΛG)`, the cone size of the model at the exit radius `X = 4/Λ` exceeds `3`,
  for every axis pressure with `PressureData` and for every axis pressure with the two pressure
  bounds of Lei and Ren (`AxisData.PressureBounds`).
* **one example** `NavierStokes.LeiRen.LinearModel.exists_model`: the hypotheses are
  satisfiable. For every `0 < h ≤ 1/100`, `0 < j ≤ 1/20` and `P∗ ≥ 1` the zero `η₀` of `H∗`
  exists, and with `Λ = max(500, j⁻²)`, `C = Λ²` and the reference pressure
  `-5 P∗² / (2 (1 + η²)²)` the cone size of the model at the exit exceeds `3` for all `|η| ≤ 1`.
  This is one model for each `h`, `j` and `P∗`.
* **family** `NavierStokes.LeiRen.LinearModel.exponent_nonneg`,
  `NavierStokes.LeiRen.LinearModel.amplitude_pos`,
  `NavierStokes.LeiRen.LinearModel.amplitude_mul_le`,
  `NavierStokes.LeiRen.LinearModel.transport_amplitude`: the amplitude. Under the parameter
  hypotheses, let `η₀ ∈ (-j/4, -j/5)` be the zero of `H∗` and
  `G(η) = ∫_{η₀}^{η} L H∗ / (H∗² + σ²)`. For `|η| ≤ 1`, `Λ > 0` and `C ≥ Λ²` the exponent `G` is
  nonnegative and `F₀ = C⁻¹ exp(-Λ G)` has `0 < F₀(η) ≤ Λ⁻²`; for `j ≠ 0` it has the transport
  identity `H∗ F₀' = -Λ L χ F₀` (`exponent_nonneg`, `amplitude_pos`, `amplitude_mul_le`,
  `transport_amplitude`). The transport identity is the hypothesis of `frozen_angular`, so this
  amplitude is an instance of it.
* **family** `NavierStokes.LeiRen.LinearModel.amplitude_eq_realAmplitude`: it is the amplitude
  of the default library at another normalization. For `j ≠ 0` and all real `h`, `η₀`, `Λ`, `C`,
  `η`, the amplitude `C⁻¹ exp(-Λ G)` with base point `η₀` is the amplitude
  `NaturalAxisCoefficients.realAmplitude` of the default library, whose phase is based at `0`,
  at the normalization `C exp(Λ G(0))`.
* **general lemma** `NavierStokes.LeiRen.LinearModel.sq_p2_div_p1`: for every profile pair at
  positive radius with `f ≠ 0` and `∂_X f ≠ 0`, the axial term of the cone size is
  `p₂²/p₁ = (∂_X U)² / (-f ∂_X f)`. So `coneSize f U` is the quantity
  `-2X ∂_X f / f + (∂_X U)² / (-f ∂_X f)` of Lei and Ren.

## Relations

* The bounds for the series are `NavierStokes.LeiRen.Bessel.quarter_lt`,
  `NavierStokes.LeiRen.Bessel.le_one`, `NavierStokes.LeiRen.Bessel.bessel_two_mem`,
  `NavierStokes.LeiRen.Bessel.sub_mem` and `NavierStokes.LeiRen.Bessel.three_lt_log_slope`. The
  axis data come from `NavierStokes.LeiRen.AxisData.Z_gt`,
  `NavierStokes.LeiRen.AxisData.abs_H_lt_of_chi_le` and
  `NavierStokes.LeiRen.AxisData.mem_Ioo_of_abs_H_lt`, and the zero of `H∗` from
  `NavierStokes.NaturalAxisRange.exists_unique_root` of the default library.
* Inside the module, `three_lt_coneSize_of_amplitude` follows from `three_lt_p1` and
  `three_lt_axial`. `three_lt_coneSize` and `three_lt_coneSize_of_pressureBounds` are its
  corollaries for the amplitude `C⁻¹ exp(-ΛG)` (`amplitude_pos`, `amplitude_mul_le`): the first
  for the pressure data of the default library, whose sign conditions hold at the negative
  points of `[-1, 1]` (`NavierStokes.LeiRen.AxisData.pressureData_sign`), the second for the
  pressure bounds of Lei and Ren (`NavierStokes.LeiRen.AxisData.PressureBounds.sign`).
  `exists_model` is the second corollary for the reference pressure
  (`NavierStokes.LeiRen.AxisData.pressureBounds_reference`).
* The model against the default library: `swirl_eq_profile` writes the swirl of the model as
  the comparison profile `NavierStokes.AxisSeries.profile` with a shifted cutoff, and
  `reference_sub_swirl_mem` bounds the difference of the two. The frozen equations are stated
  with the coefficients of the axis data and the radial differential expressions of the default
  library. The default library has the margin `9/4` for its nonlinear core, and
  `NavierStokes.LeiRen.CoreMargin.coneSize_gt` has `29/10` for a family of entrance profiles.
* Inside the module, `frozen_angular` follows from `radialDifferential_swirl`, `beta_mul_L` and
  the transport identity, which `transport_amplitude` proves for the amplitude
  `C⁻¹ exp(-ΛG)` from `hasDerivAt_amplitude`. `frozen_axial` follows from
  `radialDifferential_axial`.
* Used later: `NavierStokes.LeiRen.ExitTransfer.coneSize_gt` uses `three_lt_p1`,
  `three_lt_axial`, `swirl_mem`, `neg_partialY_swirl_mem`, `rate_mem` and `sq_p2_div_p1`.
  `NavierStokes.LeiRen.ColumnarVortex.model_criterion_neg` uses
  `three_lt_coneSize_of_amplitude`, and `NavierStokes.LeiRen.ColumnarVortex.criterion_neg_iff`
  uses `sq_p2_div_p1`. `NavierStokes.LeiRen.Scales.Choices.model_hypotheses` gives the scalar
  hypotheses of the exit bound for the recorded choices of Lei and Ren, and
  `NavierStokes.LeiRen.Relations.three_lt_coneSize_of_choices` is
  `three_lt_coneSize_of_pressureBounds` at these choices.

## What stays open

* These are statements about the linear model, for all parameters in the stated ranges. They do
  not construct the nonlinear core about this model. Lei and Ren's Proposition 6.1 constructs it
  above a threshold for `Λ` that depends on the fixed analytic data; no numerical bound for that
  threshold is given there or here. The transfer of the margin from the model to a nearby
  profile is conditional on the closeness of the profile (`NavierStokes.LeiRen.ExitTransfer`).
* The frozen equations are identities for the explicit model. No derivation of the model from
  an arbitrary natural solution is stated.
* The constants `1/4`, `1/16`, `33/10` and the margin `3` are not claimed to be the best ones.

## Implementation notes

The derivative of the series `AxisSeries.bessel` is the lemma `hasDerivAt_bessel` of the default
library.

## References

* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part I*,
  arXiv:2609.35406v3, Section 6.1: the linear model (6.14), its solution (6.15), (6.21), the
  axis data (6.16) to (6.19), and the lemma on the exit bound for the linear model with the
  parameters (6.22). In their notation `δ = 2h`, `R = X`, `Z = η`, `L = d`, `L_δ = L`,
  `H₀ = H∗`, `g = Z∗`, and `κ = coneSize` at positive radius where `f ≠ 0` and `∂_X f ≠ 0`
  (`sq_p2_div_p1`). Their `δ` is not the cutoff threshold called `δ` in the entrance theorems of
  the default library. Their phase `G` is based at the zero `η₀` of `H∗`, the phase of the
  default library at `0`: the amplitude `C⁻¹ exp(-ΛG)` is `realAmplitude` with the normalization
  `C exp(Λ G(0))`.
* OpenAI, *Finite time blowup for Navier–Stokes*, Section B.1 and Propositions B.2, B.3.
-/

noncomputable section

namespace NavierStokes.LeiRen.LinearModel

open Set NavierStokes.AxisSeries NavierStokes.NaturalAxisData NavierStokes.NaturalAxisRange
open NavierStokes.NaturalAxisBridge NavierStokes.NaturalEntrance

/-! ### The coefficients -/

/-- The coefficient `β(η) = (3 - h + jη) / L(η)` of the linear model. -/
def beta (h j η : ℝ) : ℝ := (3 - h + j * η) / L h η

/-- The radial decay rate `Λ χ(η) + β(η)` of the linear model, with the cutoff `χ` of width
`σ = j/500`. -/
def rate (h j Λ η : ℝ) : ℝ := Λ * chi h j (j / 500) η + beta h j η

/-- Under `Parameters h j` (only `0 < h ≤ 1/100` is used), on `[-1, 1]`: `49/50 ≤ L ≤ 1`. The
upper half is `NaturalEntrance.L_le_one` of the default library. -/
theorem L_mem {h j η : ℝ} (p : Parameters h j) (hη : η ∈ Icc (-1 : ℝ) 1) :
    49 / 50 ≤ L h η ∧ L h η ≤ 1 := by
  have hh := p.h_pos
  have hhle := p.h_le
  have hsq : η ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
  have hprod : 0 ≤ h * (1 - η ^ 2) := mul_nonneg hh.le (by linarith)
  have hprod2 : 0 ≤ h * η ^ 2 := mul_nonneg hh.le (sq_nonneg η)
  unfold L
  constructor <;> nlinarith

/-- The identity behind `β`: for `L(η) ≠ 0`, `β L = -(W∗ + h (1 - 2ηU∗))`, the coefficient of
the angular equation at the axis without its transport term. -/
theorem beta_mul_L {h j η : ℝ} (hL : L h η ≠ 0) :
    beta h j η * L h η = -(W h j η + h * (1 - 2 * η * U j η)) := by
  unfold beta
  rw [div_mul_cancel₀ _ hL]
  unfold W U d D
  ring

/-- Under `Parameters h j` (`0 < h ≤ 1/100`, `0 < j ≤ 1/20`), on `[-1, 1]`:
`29/10 < β < 16/5`. -/
theorem beta_mem {h j η : ℝ} (p : Parameters h j) (hη : η ∈ Icc (-1 : ℝ) 1) :
    29 / 10 < beta h j η ∧ beta h j η < 16 / 5 := by
  obtain ⟨hL0, hL1⟩ := L_mem p hη
  have hLpos : 0 < L h η := by linarith
  have hj := p.j_pos
  have hjle := p.j_le
  have hh := p.h_pos
  have hhle := p.h_le
  have h1 : 0 ≤ j * (η + 1) := mul_nonneg hj.le (by linarith [hη.1])
  have h2 : 0 ≤ j * (1 - η) := mul_nonneg hj.le (by linarith [hη.2])
  unfold beta
  constructor
  · rw [lt_div_iff₀ hLpos]
    nlinarith
  · rw [div_lt_iff₀ hLpos]
    nlinarith

/-- Under `Parameters h j`, on `[-1, 1]`, for `Λ ≥ 0`: `29/10 < Λχ + β < Λ + 16/5`. -/
theorem rate_mem {h j Λ η : ℝ} (p : Parameters h j) (hΛ : 0 ≤ Λ) (hη : η ∈ Icc (-1 : ℝ) 1) :
    29 / 10 < rate h j Λ η ∧ rate h j Λ η < Λ + 16 / 5 := by
  obtain ⟨hb0, hb1⟩ := beta_mem p hη
  obtain ⟨hc0, hc1⟩ := chi_bounds h j (show 0 < j / 500 by linarith [p.j_pos]) η
  have h1 : 0 ≤ Λ * chi h j (j / 500) η := mul_nonneg hΛ hc0
  have h2 : 0 ≤ Λ * (1 - chi h j (j / 500) η) := mul_nonneg hΛ (by linarith)
  unfold rate
  constructor <;> nlinarith

/-- Under `Parameters h j`, the argument of the series stays in `[0, 21/10]` on the core
rectangle `0 ≤ ΛX ≤ 41/10`, `|η| ≤ 1`, for `Λ ≥ 500`. -/
theorem arg_mem {h j Λ X η : ℝ} (p : Parameters h j) (hΛ : 500 ≤ Λ) (hX0 : 0 ≤ X)
    (hX : Λ * X ≤ 41 / 10) (hη : η ∈ Icc (-1 : ℝ) 1) :
    0 ≤ X / 2 * rate h j Λ η ∧ X / 2 * rate h j Λ η ≤ 21 / 10 := by
  obtain ⟨hr0, hr1⟩ := rate_mem (Λ := Λ) p (by linarith) hη
  have hXs : X ≤ 41 / 5000 := by nlinarith
  constructor
  · exact mul_nonneg (by linarith) (by linarith)
  · have h1 : X / 2 * rate h j Λ η ≤ X / 2 * (Λ + 16 / 5) :=
      mul_le_mul_of_nonneg_left hr1.le (by linarith)
    have h2 : X / 2 * (Λ + 16 / 5) = Λ * X / 2 + 8 * X / 5 := by ring
    linarith

/-! ### The model and its derivatives -/

/-- The angular profile of the linear model: `f^m(X, η) = F₀(η) B((X/2)(Λχ(η) + β(η)))`. -/
def swirl (F0 : ℝ → ℝ) (h j Λ : ℝ) (p : ℝ × ℝ) : ℝ :=
  F0 p.2 * bessel 1 (p.1 / 2 * rate h j Λ p.2)

/-- The axial profile of the linear model: `U^m(X, η) = 4η + j - Z∗(η) X / (2 L(η))`. -/
def axial (h j : ℝ) (P : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  U j p.2 - Z h j P p.2 / (2 * L h p.2) * p.1

/-- The model takes the axis value `F₀`. -/
theorem swirl_axis (F0 : ℝ → ℝ) (h j Λ η : ℝ) : swirl F0 h j Λ (0, η) = F0 η := by
  simp [swirl, Bessel.bessel_apply_zero]

/-- The axial model takes the axis value `4η + j`. -/
theorem axial_axis (h j : ℝ) (P : ℝ → ℝ) (η : ℝ) : axial h j P (0, η) = U j η := by
  simp [axial]

/-- For `Λ ≠ 0`, the model is the comparison profile of the default library with `χ` replaced by
`χ + β/Λ`, in the scaled radius `Y = ΛX`. -/
theorem swirl_eq_profile (F0 : ℝ → ℝ) (h j : ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) (X η : ℝ) :
    swirl F0 h j Λ (X, η) =
      F0 η * profile (chi h j (j / 500) η + beta h j η / Λ) (Λ * X) := by
  have harg : X / 2 * rate h j Λ η =
      (chi h j (j / 500) η + beta h j η / Λ) / 2 * (Λ * X) := by
    unfold rate
    field_simp
  simp only [swirl, profile, harg]

/-- The derivative of the linear inner function `Y ↦ (Y/2) r`. -/
private theorem hasDerivAt_arg (r X : ℝ) : HasDerivAt (fun Y : ℝ ↦ Y / 2 * r) (r / 2) X := by
  convert ((hasDerivAt_id' X).div_const 2).mul_const r using 1
  ring

/-- The radial derivative of the model: `∂_X f^m = -F₀ (r/2) bessel 2 ((X/2) r)` with
`r = Λχ + β`. -/
theorem hasDerivAt_swirl (F0 : ℝ → ℝ) (h j Λ X η : ℝ) :
    HasDerivAt (fun Y : ℝ ↦ swirl F0 h j Λ (Y, η))
      (-(F0 η * (rate h j Λ η / 2) * bessel 2 (X / 2 * rate h j Λ η))) X := by
  have h1 : HasDerivAt (fun Y : ℝ ↦ bessel 1 (Y / 2 * rate h j Λ η))
      (-bessel 2 (X / 2 * rate h j Λ η) * (rate h j Λ η / 2)) X :=
    HasDerivAt.comp (h₂ := bessel 1) (h := fun Y : ℝ ↦ Y / 2 * rate h j Λ η) X
      (hasDerivAt_bessel 1 (X / 2 * rate h j Λ η)) (hasDerivAt_arg (rate h j Λ η) X)
  have h2 : HasDerivAt (fun Y : ℝ ↦ swirl F0 h j Λ (Y, η))
      (F0 η * (-bessel 2 (X / 2 * rate h j Λ η) * (rate h j Λ η / 2))) X :=
    h1.const_mul (F0 η)
  convert h2 using 1
  ring

/-- The radial derivative of the model as the partial derivative of the default library. -/
theorem partialY_swirl (F0 : ℝ → ℝ) (h j Λ : ℝ) (p : ℝ × ℝ) :
    partialY (swirl F0 h j Λ) p =
      -(F0 p.2 * (rate h j Λ p.2 / 2) * bessel 2 (p.1 / 2 * rate h j Λ p.2)) :=
  (hasDerivAt_swirl F0 h j Λ p.1 p.2).deriv

/-- The second radial derivative of the model: `F₀ (r/2)² bessel 3 ((X/2) r)`. -/
theorem iteratedDeriv_two_swirl (F0 : ℝ → ℝ) (h j Λ X η : ℝ) :
    iteratedDeriv 2 (fun Y : ℝ ↦ swirl F0 h j Λ (Y, η)) X =
      F0 η * (rate h j Λ η / 2) ^ 2 * bessel 3 (X / 2 * rate h j Λ η) := by
  have hfirst : deriv (fun Y : ℝ ↦ swirl F0 h j Λ (Y, η)) =
      fun Y : ℝ ↦ -(F0 η * (rate h j Λ η / 2) * bessel 2 (Y / 2 * rate h j Λ η)) :=
    funext fun Y ↦ (hasDerivAt_swirl F0 h j Λ Y η).deriv
  have h1 : HasDerivAt (fun Y : ℝ ↦ bessel 2 (Y / 2 * rate h j Λ η))
      (-bessel 3 (X / 2 * rate h j Λ η) * (rate h j Λ η / 2)) X :=
    HasDerivAt.comp (h₂ := bessel 2) (h := fun Y : ℝ ↦ Y / 2 * rate h j Λ η) X
      (hasDerivAt_bessel 2 (X / 2 * rate h j Λ η)) (hasDerivAt_arg (rate h j Λ η) X)
  have h2 : HasDerivAt
      (fun Y : ℝ ↦ -(F0 η * (rate h j Λ η / 2) * bessel 2 (Y / 2 * rate h j Λ η)))
      (-(F0 η * (rate h j Λ η / 2) *
        (-bessel 3 (X / 2 * rate h j Λ η) * (rate h j Λ η / 2)))) X :=
    (h1.const_mul (F0 η * (rate h j Λ η / 2))).fun_neg
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hfirst, h2.deriv]
  ring

/-- The model solves the Bessel equation in the radial variable:
`X ∂_X² f^m + 2 ∂_X f^m = -((Λχ + β)/2) f^m`. -/
theorem radialDifferential_swirl (F0 : ℝ → ℝ) (h j Λ : ℝ) (p : ℝ × ℝ) :
    radialDifferential 2 (swirl F0 h j Λ) p = -(rate h j Λ p.2 / 2) * swirl F0 h j Λ p := by
  unfold radialDifferential
  rw [iteratedDeriv_two_swirl, partialY_swirl]
  simp only [swirl, Bessel.bessel_one_eq (p.1 / 2 * rate h j Λ p.2)]
  push_cast
  ring

/-- The radial derivative of the axial model is the constant `-Z∗/(2L)`. -/
theorem hasDerivAt_axial (h j : ℝ) (P : ℝ → ℝ) (X η : ℝ) :
    HasDerivAt (fun Y : ℝ ↦ axial h j P (Y, η)) (-(Z h j P η / (2 * L h η))) X := by
  have h1 : HasDerivAt (fun Y : ℝ ↦ axial h j P (Y, η))
      (-(Z h j P η / (2 * L h η) * 1)) X :=
    ((hasDerivAt_id' X).const_mul (Z h j P η / (2 * L h η))).const_sub (U j η)
  simpa using h1

/-- The radial derivative of the axial model as the partial derivative of the default library. -/
theorem partialY_axial (h j : ℝ) (P : ℝ → ℝ) (p : ℝ × ℝ) :
    partialY (axial h j P) p = -(Z h j P p.2 / (2 * L h p.2)) :=
  (hasDerivAt_axial h j P p.1 p.2).deriv

/-- The axial model is affine in the radius: its radial differential expression of order one is
`-Z∗/(2L)`. -/
theorem radialDifferential_axial (h j : ℝ) (P : ℝ → ℝ) (p : ℝ × ℝ) :
    radialDifferential 1 (axial h j P) p = -(Z h j P p.2 / (2 * L h p.2)) := by
  have hfirst : deriv (fun Y : ℝ ↦ axial h j P (Y, p.2)) =
      fun _ : ℝ ↦ -(Z h j P p.2 / (2 * L h p.2)) :=
    funext fun Y ↦ (hasDerivAt_axial h j P Y p.2).deriv
  unfold radialDifferential
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hfirst,
    partialY_axial]
  simp

/-! ### The frozen equations -/

/-- The linear model solves the angular equation of the natural profile system with its
coefficients frozen at the axis: for an amplitude with `H∗ F₀' = -Λ L χ F₀` and `F₀(η) ≠ 0`,

`2 L (X ∂_X² + 2 ∂_X) f^m = (W∗ + h (1 - 2ηU∗) + H∗ F₀'/F₀) f^m`.

This is the displayed identity for the model, for `L(η) ≠ 0`. Its right side is the right side
of `IsNaturalSolution.angular_equation` with `V`, `U` and `∂_η V` frozen to `U∗`, `U∗` and `4`,
with `∂_η f / f` replaced by `F₀'/F₀`, and with the terms that carry a factor `X` dropped. No
derivation from an arbitrary natural solution is stated. -/
theorem frozen_angular {F0 : ℝ → ℝ} {h j Λ η : ℝ} (hL : L h η ≠ 0) (hF : F0 η ≠ 0)
    (hT : H h j η * deriv F0 η = -(Λ * L h η * chi h j (j / 500) η) * F0 η) (X : ℝ) :
    2 * L h η * radialDifferential 2 (swirl F0 h j Λ) (X, η) =
      (W h j η + h * (1 - 2 * η * U j η) + H h j η * (deriv F0 η / F0 η)) *
        swirl F0 h j Λ (X, η) := by
  have hcoef : W h j η + h * (1 - 2 * η * U j η) + H h j η * (deriv F0 η / F0 η) =
      -(L h η * rate h j Λ η) := by
    have hb := beta_mul_L (h := h) (j := j) hL
    have htr : H h j η * (deriv F0 η / F0 η) = -(Λ * L h η * chi h j (j / 500) η) := by
      rw [← mul_div_assoc, hT, mul_div_assoc, div_self hF, mul_one]
    unfold rate
    linarith
  rw [radialDifferential_swirl, hcoef]
  ring

/-- For `L(η) ≠ 0`, the axial model satisfies the axial equation of the natural profile system
with its right side frozen at the axis:
`2 L (X ∂_X² + ∂_X) U^m = A (1 - 2ηU∗) U∗ + 4 H∗ + d P' - 4 A η P`. The second radial derivative
of the affine model vanishes, so this is also the first-order axial equation of the model. -/
theorem frozen_axial {h j η : ℝ} (P : ℝ → ℝ) (hL : L h η ≠ 0) (X : ℝ) :
    2 * L h η * radialDifferential 1 (axial h j P) (X, η) =
      A h * (1 - 2 * η * U j η) * U j η + H h j η * 4 + d η * deriv P η -
        4 * A h * η * P η := by
  rw [radialDifferential_axial]
  have h1 : 2 * L h η * -(Z h j P η / (2 * L h η)) = -Z h j P η := by
    field_simp
  rw [h1]
  unfold Z
  ring

/-! ### Bounds on the core rectangle -/

/-- Under `Parameters h j`, on the core rectangle `0 ≤ ΛX ≤ 41/10`, `|η| ≤ 1`, with `Λ ≥ 500`
and `F₀(η) > 0`: `F₀/4 < f^m ≤ F₀`.

Why it matters: the swirl of the model is positive on the whole core rectangle and comparable
to its axis value, which the exit bounds and the transfer to nearby profiles use.
Proof idea: the argument of the series lies in `[0, 21/10]` (`arg_mem`), where
`1/4 < B ≤ 1` (`Bessel.quarter_lt`, `Bessel.le_one`). -/
theorem swirl_mem {F0 : ℝ → ℝ} {h j Λ X η : ℝ} (p : Parameters h j) (hΛ : 500 ≤ Λ)
    (hX0 : 0 ≤ X) (hX : Λ * X ≤ 41 / 10) (hη : η ∈ Icc (-1 : ℝ) 1) (hF : 0 < F0 η) :
    F0 η / 4 < swirl F0 h j Λ (X, η) ∧ swirl F0 h j Λ (X, η) ≤ F0 η := by
  obtain ⟨hq0, hq1⟩ := arg_mem p hΛ hX0 hX hη
  have hB0 := Bessel.quarter_lt _ hq0 hq1
  have hB1 := Bessel.le_one _ hq0 (by linarith)
  change F0 η / 4 < F0 η * bessel 1 (X / 2 * rate h j Λ η) ∧
    F0 η * bessel 1 (X / 2 * rate h j Λ η) ≤ F0 η
  constructor <;> nlinarith

/-- Under `Parameters h j`, on the core rectangle `0 ≤ ΛX ≤ 41/10`, `|η| ≤ 1`, with `Λ ≥ 500`
and `F₀(η) > 0`: `F₀ (Λχ + β)/16 < -∂_X f^m ≤ F₀ (Λχ + β)/4`. In particular `∂_X f^m < 0` at
every point of the rectangle, also at the zero of `H∗`, where `χ = 0`.

Why it matters: the swirl of the model decreases in the radius on the whole core rectangle, so
the cone coordinates are defined there, and the upper bound enters the axial exit bound.
Proof idea: `∂_X f^m = -F₀ ((Λχ + β)/2) bessel 2`, and `1/8 < bessel 2 ≤ 1/2` at arguments in
`[0, 21/10]` (`Bessel.bessel_two_mem`). -/
theorem neg_partialY_swirl_mem {F0 : ℝ → ℝ} {h j Λ X η : ℝ} (p : Parameters h j)
    (hΛ : 500 ≤ Λ) (hX0 : 0 ≤ X) (hX : Λ * X ≤ 41 / 10) (hη : η ∈ Icc (-1 : ℝ) 1)
    (hF : 0 < F0 η) :
    F0 η * rate h j Λ η / 16 < -partialY (swirl F0 h j Λ) (X, η) ∧
      -partialY (swirl F0 h j Λ) (X, η) ≤ F0 η * rate h j Λ η / 4 := by
  obtain ⟨hq0, hq1⟩ := arg_mem p hΛ hX0 hX hη
  obtain ⟨hD0, hD1⟩ := Bessel.bessel_two_mem _ hq0 hq1
  obtain ⟨hr0, -⟩ := rate_mem p (show (0 : ℝ) ≤ Λ by linarith) hη
  have hFr : 0 < F0 η * rate h j Λ η := mul_pos hF (by linarith)
  rw [partialY_swirl]
  change F0 η * rate h j Λ η / 16 <
      -(-(F0 η * (rate h j Λ η / 2) * bessel 2 (X / 2 * rate h j Λ η))) ∧
    -(-(F0 η * (rate h j Λ η / 2) * bessel 2 (X / 2 * rate h j Λ η))) ≤
      F0 η * rate h j Λ η / 4
  constructor <;> nlinarith

/-- The linear model compared with the comparison profile of the default library. Under
`Parameters h j`, on the core rectangle `0 ≤ ΛX ≤ 41/10`, `|η| ≤ 1`, with `Λ ≥ 500` and
`F₀(η) ≥ 0`: `0 ≤ F₀ B(ΛXχ/2) - f^m ≤ (33/10) F₀ / Λ`.

Why it matters: the model and the comparison profile about which the default library builds its
core differ by a relative amount of order `1/Λ` on the core rectangle. This compares two
explicit profiles; it does not identify the nonlinear solutions built about them.
Proof idea: the two arguments of the series differ by `X β / 2 ≤ (41/10)(16/5)/(2Λ)`, and on
`[0, 21/10]` the series is nonincreasing with slope at most `1/2` (`Bessel.sub_mem`). -/
@[answers perturbation : family]
theorem reference_sub_swirl_mem {F0 : ℝ → ℝ} {h j Λ X η : ℝ} (p : Parameters h j)
    (hΛ : 500 ≤ Λ) (hX0 : 0 ≤ X) (hX : Λ * X ≤ 41 / 10) (hη : η ∈ Icc (-1 : ℝ) 1)
    (hF : 0 ≤ F0 η) :
    0 ≤ F0 η * profile (chi h j (j / 500) η) (Λ * X) - swirl F0 h j Λ (X, η) ∧
      F0 η * profile (chi h j (j / 500) η) (Λ * X) - swirl F0 h j Λ (X, η) ≤
        F0 η * (33 / 10) / Λ := by
  have hΛpos : 0 < Λ := by linarith
  obtain ⟨-, hq1⟩ := arg_mem p hΛ hX0 hX hη
  obtain ⟨hb0, hb1⟩ := beta_mem p hη
  obtain ⟨hc0, -⟩ := chi_bounds h j (show 0 < j / 500 by linarith [p.j_pos]) η
  -- The argument of the model is the argument of the comparison profile plus `X β / 2`.
  have harg : chi h j (j / 500) η / 2 * (Λ * X) + X / 2 * beta h j η = X / 2 * rate h j Λ η := by
    unfold rate
    ring
  have ha : 0 ≤ chi h j (j / 500) η / 2 * (Λ * X) :=
    mul_nonneg (by linarith) (mul_nonneg hΛpos.le hX0)
  have hab : chi h j (j / 500) η / 2 * (Λ * X) ≤ X / 2 * rate h j Λ η := by
    have hβ : 0 ≤ X / 2 * beta h j η := mul_nonneg (by linarith) (by linarith)
    linarith
  -- The series changes by at most half the difference of the two arguments.
  obtain ⟨hs0, hs1⟩ := Bessel.sub_mem ha hab hq1
  have hXΛ : X ≤ 41 / 10 / Λ := by
    rw [le_div_iff₀ hΛpos]
    linarith
  -- Half the difference of the arguments is `X β / 4 ≤ (33/10) / Λ`.
  have hdiff : (X / 2 * rate h j Λ η - chi h j (j / 500) η / 2 * (Λ * X)) / 2 ≤
      33 / 10 / Λ := by
    have h1 : (X / 2 * rate h j Λ η - chi h j (j / 500) η / 2 * (Λ * X)) / 2 =
        X * beta h j η / 4 := by
      rw [← harg]
      ring
    have h2 : X * beta h j η ≤ 41 / 10 / Λ * (16 / 5) :=
      mul_le_mul hXΛ hb1.le (by linarith) (by positivity)
    have h3 : (41 : ℝ) / 10 / Λ * (16 / 5) / 4 ≤ 33 / 10 / Λ := by
      rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) hΛpos]
      nlinarith
    linarith
  change 0 ≤ F0 η * bessel 1 (chi h j (j / 500) η / 2 * (Λ * X)) -
      F0 η * bessel 1 (X / 2 * rate h j Λ η) ∧
    F0 η * bessel 1 (chi h j (j / 500) η / 2 * (Λ * X)) -
      F0 η * bessel 1 (X / 2 * rate h j Λ η) ≤ F0 η * (33 / 10) / Λ
  have hrw : F0 η * (33 / 10) / Λ = F0 η * (33 / 10 / Λ) := by ring
  rw [hrw, ← mul_sub]
  exact ⟨mul_nonneg hF hs0, mul_le_mul_of_nonneg_left (hs1.trans hdiff) hF⟩

/-! ### The cone coordinates of the model -/

/-- If `F₀(η) ≠ 0`, the first cone coordinate of the model is the logarithmic slope of the
series at its argument: `p₁ = -2 q B'(q) / B(q)` with `q = (X/2)(Λχ + β)`. -/
theorem p1_swirl {F0 : ℝ → ℝ} {h j Λ : ℝ} {p : ℝ × ℝ} (hF : F0 p.2 ≠ 0) :
    p1 (swirl F0 h j Λ) p =
      -2 * (p.1 / 2 * rate h j Λ p.2) * deriv (bessel 1) (p.1 / 2 * rate h j Λ p.2) /
        bessel 1 (p.1 / 2 * rate h j Λ p.2) := by
  unfold p1
  rw [partialY_swirl, Bessel.deriv_eq]
  unfold swirl
  rw [show -2 * p.1 * -(F0 p.2 * (rate h j Λ p.2 / 2) * bessel 2 (p.1 / 2 * rate h j Λ p.2)) =
      F0 p.2 * (-2 * (p.1 / 2 * rate h j Λ p.2) * -bessel 2 (p.1 / 2 * rate h j Λ p.2)) by ring,
    mul_div_mul_left _ _ hF]

/-- For a profile pair at positive radius with `f ≠ 0` and `∂_X f ≠ 0`, the axial term of the
cone size is `p₂²/p₁ = (∂_X U)² / (-f ∂_X f)`. So `coneSize f U` is the quantity
`-2X ∂_X f / f + (∂_X U)² / (-f ∂_X f)` of Lei and Ren.

Why it matters: it identifies the cone size of the default library with the quantity `κ` of
Lei and Ren, and it is the form in which the axial term is estimated.
Proof idea: unfold the two cone coordinates; the factors `√(2X)` and `X` cancel. -/
theorem sq_p2_div_p1 {f U : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hX : 0 < p.1) (hf : f p ≠ 0)
    (hfX : partialY f p ≠ 0) :
    p2 f U p ^ 2 / p1 f p = partialY U p ^ 2 / (-(f p * partialY f p)) := by
  have hs : Real.sqrt (2 * p.1) ^ 2 = 2 * p.1 := Real.sq_sqrt (by linarith)
  have hX' : p.1 ≠ 0 := hX.ne'
  have h2 : p2 f U p ^ 2 = 2 * p.1 * partialY U p ^ 2 / f p ^ 2 := by
    unfold p2 ns angularVelocity
    rw [div_pow, mul_pow (Real.sqrt (2 * p.1)) (f p), hs]
    field_simp
  rw [h2]
  unfold p1
  field_simp

/-- The angular exit bound: under `Parameters h j`, for `Λ ≥ 500`, `|η| ≤ 1` and `F₀(η) ≠ 0`,
where `χ(η) ≥ 99/100` the first cone coordinate of the model at the exit radius `X = 4/Λ`
exceeds `3`.

Why it matters: away from the zero of `H∗` the angular term alone gives the exit margin `3`.
Proof idea: the first cone coordinate is the logarithmic slope `-2 q B'(q) / B(q)` of the series
at `q = 2χ + 2β/Λ` (`p1_swirl`), which lies in `[19/10, 21/10]`, and the slope exceeds `3` there
(`Bessel.three_lt_log_slope`). -/
theorem three_lt_p1 {F0 : ℝ → ℝ} {h j Λ η : ℝ} (p : Parameters h j) (hΛ : 500 ≤ Λ)
    (hη : η ∈ Icc (-1 : ℝ) 1) (hF : F0 η ≠ 0) (hchi : 99 / 100 ≤ chi h j (j / 500) η) :
    3 < p1 (swirl F0 h j Λ) (4 / Λ, η) := by
  have hΛpos : 0 < Λ := by linarith
  obtain ⟨hb0, hb1⟩ := beta_mem p hη
  obtain ⟨-, hc1⟩ := chi_bounds h j (show 0 < j / 500 by linarith [p.j_pos]) η
  have hq : 4 / Λ / 2 * rate h j Λ η = 2 * chi h j (j / 500) η + 2 * beta h j η / Λ := by
    unfold rate
    field_simp
    ring
  have hbΛ0 : 0 ≤ 2 * beta h j η / Λ := div_nonneg (by linarith) hΛpos.le
  have hbΛ1 : 2 * beta h j η / Λ ≤ 1 / 50 := by
    rw [div_le_iff₀ hΛpos]
    linarith
  have hslope := Bessel.three_lt_log_slope (4 / Λ / 2 * rate h j Λ η)
    (by rw [hq]; linarith) (by rw [hq]; linarith)
  rw [p1_swirl hF]
  exact hslope

/-- Under `Parameters h j`, for `Λ ≥ 500`, `0 < X`, `ΛX ≤ 41/10`, `|η| ≤ 1` and `F₀(η) > 0`,
the first cone coordinate of the model is positive. -/
theorem p1_pos {F0 : ℝ → ℝ} {h j Λ X η : ℝ} (p : Parameters h j) (hΛ : 500 ≤ Λ)
    (hX0 : 0 < X) (hX : Λ * X ≤ 41 / 10) (hη : η ∈ Icc (-1 : ℝ) 1) (hF : 0 < F0 η) :
    0 < p1 (swirl F0 h j Λ) (X, η) := by
  obtain ⟨hf0, -⟩ := swirl_mem p hΛ hX0.le hX hη hF
  obtain ⟨hd0, -⟩ := neg_partialY_swirl_mem p hΛ hX0.le hX hη hF
  obtain ⟨hr0, -⟩ := rate_mem p (show (0 : ℝ) ≤ Λ by linarith) hη
  have hfpos : 0 < swirl F0 h j Λ (X, η) := by linarith
  have hdpos : 0 < -partialY (swirl F0 h j Λ) (X, η) :=
    lt_trans (div_pos (mul_pos hF (by linarith)) (by norm_num)) hd0
  unfold p1
  apply div_pos _ hfpos
  change 0 < -2 * X * partialY (swirl F0 h j Λ) (X, η)
  nlinarith

/-- The axial exit bound: under `Parameters h j`, at a point `η ∈ (-j/4, -j/5)` with
`H∗(η) < j/50`, for an axis pressure with `P(η) ≤ -1`, `P'(η) ≤ 0` and an amplitude with
`0 < F₀(η) ≤ Λ⁻²`, the axial term of the cone size of the model at the exit radius `X = 4/Λ`
exceeds `3`, for `Λ ≥ 500` and `Λ ≥ j⁻²`. Here `P'(η)` is `deriv P η`. Differentiability of `P`
at `η` is not assumed; where `P` is not differentiable, `deriv P η = 0`.

Why it matters: near the zero of `H∗` the cutoff is small and the angular term need not reach
`3`; there the axial term gives the exit margin `3`.
Proof idea: the axial term is `(Z∗/(2L))² / (f^m (-∂_X f^m))` (`sq_p2_div_p1`). The numerator is
at least `j²/100` (`AxisData.Z_gt`), and the denominator is at most `(Λ + 16/5)/(4 Λ⁴)` because
`F₀ ≤ Λ⁻²`; with `Λ ≥ 500` and `j² Λ ≥ 1` the quotient exceeds `3`. -/
theorem three_lt_axial {F0 : ℝ → ℝ} {h j Λ η : ℝ} {P : ℝ → ℝ} (p : Parameters h j)
    (hΛ : 500 ≤ Λ) (hΛj : 1 ≤ j ^ 2 * Λ) (hη : η ∈ Ioo (-j / 4) (-j / 5))
    (hH : H h j η < j / 50) (hP : P η ≤ -1) (hP' : deriv P η ≤ 0)
    (hF0 : 0 < F0 η) (hF1 : F0 η * Λ ^ 2 ≤ 1) :
    3 < p2 (swirl F0 h j Λ) (axial h j P) (4 / Λ, η) ^ 2 / p1 (swirl F0 h j Λ) (4 / Λ, η) := by
  have hj := p.j_pos
  have hjle := p.j_le
  have hΛpos : 0 < Λ := by linarith
  have hI : η ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hη.1, hη.2]
  have hX0 : 0 < 4 / Λ := by positivity
  have hX : Λ * (4 / Λ) ≤ 41 / 10 := by
    rw [mul_div_cancel₀ _ hΛpos.ne']
    norm_num
  obtain ⟨hf0, hf1⟩ := swirl_mem p hΛ hX0.le hX hI hF0
  obtain ⟨hd0, hd1⟩ := neg_partialY_swirl_mem p hΛ hX0.le hX hI hF0
  obtain ⟨hr0, hr1⟩ := rate_mem p (show (0 : ℝ) ≤ Λ by linarith) hI
  obtain ⟨hL0, hL1⟩ := L_mem p hI
  have hZ := AxisData.Z_gt p hη hH hP hP'
  set f := swirl F0 h j Λ (4 / Λ, η) with hfdef
  set g := -partialY (swirl F0 h j Λ) (4 / Λ, η) with hgdef
  have hfpos : 0 < f := by linarith [div_pos hF0 (show (0 : ℝ) < 4 by norm_num)]
  have hgpos : 0 < g := lt_trans (div_pos (mul_pos hF0 (by linarith)) (by norm_num)) hd0
  have hfne : swirl F0 h j Λ (4 / Λ, η) ≠ 0 := hfpos.ne'
  have hgne : partialY (swirl F0 h j Λ) (4 / Λ, η) ≠ 0 := by
    intro h0
    rw [hgdef, h0, neg_zero] at hgpos
    exact lt_irrefl 0 hgpos
  rw [sq_p2_div_p1 hX0 hfne hgne, partialY_axial]
  change 3 < (-(Z h j P η / (2 * L h η))) ^ 2 / -(f * partialY (swirl F0 h j Λ) (4 / Λ, η))
  have hden : -(f * partialY (swirl F0 h j Λ) (4 / Λ, η)) = f * g := by
    rw [hgdef]
    ring
  rw [hden, lt_div_iff₀ (mul_pos hfpos hgpos)]
  -- the axial slope: `(Z/(2L))² ≥ j²/100`
  have hslope : j ^ 2 / 100 ≤ (-(Z h j P η / (2 * L h η))) ^ 2 := by
    have hZL : j / 10 ≤ Z h j P η / (2 * L h η) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    nlinarith
  -- the amplitude: `f g Λ⁴ ≤ (Λ + 16/5)/4`
  have hFΛ : 0 < F0 η * Λ ^ 2 := by positivity
  have hfg : f * g ≤ F0 η * (F0 η * rate h j Λ η / 4) :=
    mul_le_mul hf1 hd1 hgpos.le hF0.le
  have hfgΛ : f * g * Λ ^ 4 ≤ (Λ + 16 / 5) / 4 := by
    have h1 : F0 η * (F0 η * rate h j Λ η / 4) * Λ ^ 4 =
        (F0 η * Λ ^ 2) ^ 2 * (rate h j Λ η / 4) := by ring
    have h2 : (F0 η * Λ ^ 2) ^ 2 ≤ 1 := by nlinarith
    have h3 : (F0 η * Λ ^ 2) ^ 2 * (rate h j Λ η / 4) ≤ 1 * (rate h j Λ η / 4) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    have h4 : f * g * Λ ^ 4 ≤ F0 η * (F0 η * rate h j Λ η / 4) * Λ ^ 4 :=
      mul_le_mul_of_nonneg_right hfg (by positivity)
    linarith
  -- compare after multiplication by `Λ⁴`
  have hΛ4 : 0 < Λ ^ 4 := by positivity
  have hmain : 3 * (f * g) * Λ ^ 4 < j ^ 2 / 100 * Λ ^ 4 := by
    have h5 : Λ ^ 3 ≤ j ^ 2 * Λ * Λ ^ 3 := by
      nlinarith [pow_pos hΛpos 3]
    have h6 : (250000 : ℝ) * Λ ≤ Λ ^ 3 := by nlinarith [mul_pos hΛpos hΛpos]
    have h7 : j ^ 2 / 100 * Λ ^ 4 = j ^ 2 * Λ * Λ ^ 3 / 100 := by ring
    nlinarith
  have hlt : 3 * (f * g) < j ^ 2 / 100 := lt_of_mul_lt_mul_right hmain hΛ4.le
  linarith

/-- **The exit bound for the linear model.** Let `0 < h ≤ 1/100`, `0 < j ≤ 1/20`, `Λ ≥ 500`,
`Λ ≥ j⁻²`, and fix `η ∈ [-1, 1]`. Assume `0 < F₀(η) ≤ Λ⁻²` and, if `η ∈ (-j/4, -j/5)`, also
`P(η) ≤ -1` and `P'(η) ≤ 0`. Here `P'(η)` is `deriv P η`. Differentiability of `P` at `η` is
not assumed; where `P` is not differentiable, `deriv P η = 0`. Then the cone size of the linear
model at the exit point `(4/Λ, η)` exceeds `3`. (The statement is pointwise in `η`; it holds for
all `|η| ≤ 1` when the hypotheses hold for all such `η`.)

Why it matters: the exit margin of the model is `3`, where the default library proves `9/4`
for its nonlinear core and the threshold of the cone is `2`. The bound is for the linear model,
for every parameter in the range; it is not a bound for a nonlinear core.
Proof idea: where `χ(η) ≥ 99/100` the angular term exceeds `3` (`three_lt_p1`) and the axial
term is nonnegative. Elsewhere `η` lies in `(-j/4, -j/5)` with `|H∗(η)| < j/50`, and the axial
term exceeds `3` (`three_lt_axial`) while the angular term is positive (`p1_pos`). -/
@[answers perturbation : family]
theorem three_lt_coneSize_of_amplitude {F0 : ℝ → ℝ} {h j Λ η : ℝ} {P : ℝ → ℝ}
    (p : Parameters h j) (hΛ : 500 ≤ Λ) (hΛj : 1 ≤ j ^ 2 * Λ) (hη : η ∈ Icc (-1 : ℝ) 1)
    (hF0 : 0 < F0 η) (hF1 : F0 η * Λ ^ 2 ≤ 1)
    (hP : η ∈ Ioo (-j / 4) (-j / 5) → P η ≤ -1 ∧ deriv P η ≤ 0) :
    3 < coneSize (swirl F0 h j Λ) (axial h j P) (4 / Λ, η) := by
  have hΛpos : 0 < Λ := by linarith
  have hX0 : 0 < 4 / Λ := by positivity
  have hX : Λ * (4 / Λ) ≤ 41 / 10 := by
    rw [mul_div_cancel₀ _ hΛpos.ne']
    norm_num
  have hp1 := p1_pos p hΛ hX0 hX hη hF0
  unfold coneSize
  by_cases hchi : 99 / 100 ≤ chi h j (j / 500) η
  · have h1 := three_lt_p1 p hΛ hη hF0.ne' hchi
    have h2 : 0 ≤ p2 (swirl F0 h j Λ) (axial h j P) (4 / Λ, η) ^ 2 /
        p1 (swirl F0 h j Λ) (4 / Λ, η) := div_nonneg (sq_nonneg _) hp1.le
    linarith
  · have hσ : 0 < j / 500 := by linarith [p.j_pos]
    have hH : |H h j η| < j / 50 := by
      have h1 := AxisData.abs_H_lt_of_chi_le h j hσ (le_of_not_ge hchi)
      linarith
    have hmem := AxisData.mem_Ioo_of_abs_H_lt p hη hH
    obtain ⟨hPη, hP'η⟩ := hP hmem
    have h1 := three_lt_axial p hΛ hΛj hmem (lt_of_le_of_lt (le_abs_self _) hH) hPη hP'η
      hF0 hF1
    linarith

/-! ### The amplitude -/

/-- The integrand `L H∗ / (H∗² + σ²)` of the exponent, `σ = j/500`. It is minus the
`realGradient` of the default library at this `σ`. -/
def phaseSlope (h j w : ℝ) : ℝ := L h w * H h j w / ((H h j w) ^ 2 + (j / 500) ^ 2)

/-- The exponent `G(η) = ∫_{η₀}^{η} L H∗ / (H∗² + σ²)` of the amplitude, for an arbitrary base
point `η₀`. It is the exponent of Lei and Ren when `η₀` is the zero of `H∗`. -/
def exponent (h j η₀ η : ℝ) : ℝ := ∫ w in η₀..η, phaseSlope h j w

/-- The amplitude `F₀(η) = C⁻¹ exp(-Λ G(η))`, for an arbitrary base point `η₀` of the exponent.
It is the amplitude of Lei and Ren when `η₀` is the zero of `H∗`. -/
def amplitude (h j η₀ Λ C η : ℝ) : ℝ := C⁻¹ * Real.exp (-(Λ * exponent h j η₀ η))

/-- The integrand of the exponent is continuous for `j ≠ 0`. -/
theorem continuous_phaseSlope (h : ℝ) {j : ℝ} (hj : j ≠ 0) : Continuous (phaseSlope h j) := by
  have hH : Continuous (H h j) := (H_contDiff h j).continuous
  have hL : Continuous (L h) := by unfold L; fun_prop
  unfold phaseSlope
  exact (hL.mul hH).div ((hH.pow 2).add continuous_const) fun w ↦ by positivity

/-- The sign of `H∗` on `[-1, 1]`: under `Parameters h j`, with `η₀ ∈ (-j/4, -j/5)` a zero of
`H∗`, `(x - η₀) H∗(x) ≥ 0` for `|x| ≤ 1`. -/
theorem H_sign {h j η₀ x : ℝ} (p : Parameters h j) (hη₀ : η₀ ∈ Ioo (-j / 4) (-j / 5))
    (hroot : H h j η₀ = 0) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ (x - η₀) * H h j x := by
  have hj := p.j_pos
  have hjle := p.j_le
  have hI : η₀ ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hη₀.1, hη₀.2]
  have hd0 : 0 < d η₀ := by unfold d; nlinarith [hη₀.1, hη₀.2]
  have hdx : 0 ≤ d x := d_nonneg hx
  have hD : 0 < D h := D_pos p
  have hxη : 0 < 1 + x * η₀ := by nlinarith [hx.1, hx.2, hη₀.1, hη₀.2]
  have hK : 0 < D h * (1 + x * η₀) + 4 * d x * d η₀ :=
    add_pos_of_pos_of_nonneg (mul_pos hD hxη) (by positivity)
  have hid : H h j x * d η₀ - H h j η₀ * d x =
      (x - η₀) * (D h * (1 + x * η₀) + 4 * d x * d η₀) := by
    unfold H U d D
    ring
  rw [hroot, zero_mul, sub_zero] at hid
  have hprod : 0 ≤ (x - η₀) * H h j x * d η₀ := by
    rw [mul_assoc, hid]
    nlinarith [mul_nonneg (sq_nonneg (x - η₀)) hK.le]
  exact nonneg_of_mul_nonneg_left hprod hd0

/-- Under `Parameters h j`, with `η₀ ∈ (-j/4, -j/5)` a zero of `H∗`:
`(x - η₀) phaseSlope(x) ≥ 0` for `|x| ≤ 1`. -/
theorem phaseSlope_sign {h j η₀ x : ℝ} (p : Parameters h j) (hη₀ : η₀ ∈ Ioo (-j / 4) (-j / 5))
    (hroot : H h j η₀ = 0) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ (x - η₀) * phaseSlope h j x := by
  have hsign := H_sign p hη₀ hroot hx
  have hL := (L_mem p hx).1
  have hden : 0 < (H h j x) ^ 2 + (j / 500) ^ 2 := by
    have := p.j_pos
    positivity
  have heq : (x - η₀) * phaseSlope h j x =
      L h x * ((x - η₀) * H h j x) / ((H h j x) ^ 2 + (j / 500) ^ 2) := by
    unfold phaseSlope
    ring
  rw [heq]
  exact div_nonneg (mul_nonneg (by linarith) hsign) hden.le

/-- Under `Parameters h j`, with the base point `η₀ ∈ (-j/4, -j/5)` a zero of `H∗`, the exponent
is nonnegative on `[-1, 1]`. Proof idea: its integrand is nonpositive to the left of `η₀` and
nonnegative to the right.

Why it matters: for `Λ ≥ 0` and `C > 0` the amplitude `C⁻¹ exp(-Λ G)` is then at most `1/C` on
`[-1, 1]`, which gives the smallness that the exit bound asks of the amplitude. -/
theorem exponent_nonneg {h j η₀ η : ℝ} (p : Parameters h j) (hη₀ : η₀ ∈ Ioo (-j / 4) (-j / 5))
    (hroot : H h j η₀ = 0) (hη : η ∈ Icc (-1 : ℝ) 1) : 0 ≤ exponent h j η₀ η := by
  have hj := p.j_pos
  have hjle := p.j_le
  have hI : η₀ ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hη₀.1, hη₀.2]
  unfold exponent
  rcases le_total η₀ η with hle | hle
  · apply intervalIntegral.integral_nonneg hle
    intro w hw
    have hwI : w ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hI.1, hw.1], by linarith [hη.2, hw.2]⟩
    rcases eq_or_lt_of_le hw.1 with heq | hlt
    · rw [← heq]
      simp [phaseSlope, hroot]
    · exact nonneg_of_mul_nonneg_right (phaseSlope_sign p hη₀ hroot hwI) (sub_pos.mpr hlt)
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg hle
    intro w hw
    have hwI : w ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hη.1, hw.1], by linarith [hI.2, hw.2]⟩
    rcases eq_or_lt_of_le hw.2 with heq | hlt
    · rw [heq]
      simp [phaseSlope, hroot]
    · have h1 := phaseSlope_sign p hη₀ hroot hwI
      have h2 : w - η₀ < 0 := by linarith
      nlinarith

/-- The amplitude is positive for `C > 0`, for all real `h`, `j`, `η₀`, `Λ` and `η`.

Why it matters: it is the hypothesis `0 < F₀(η)` of the exit bound for the amplitude of Lei and
Ren.
Proof idea: a positive constant times an exponential. -/
theorem amplitude_pos (h j η₀ Λ : ℝ) {C : ℝ} (hC : 0 < C) (η : ℝ) :
    0 < amplitude h j η₀ Λ C η :=
  mul_pos (inv_pos.mpr hC) (Real.exp_pos _)

/-- Under `Parameters h j`, with the base point `η₀ ∈ (-j/4, -j/5)` a zero of `H∗`: for `0 < Λ`
and `C ≥ Λ²` the amplitude is at most `Λ⁻²` on `[-1, 1]`, in the form `F₀(η) Λ² ≤ 1`.

Why it matters: it is the hypothesis `F₀(η) Λ² ≤ 1` of the exit bound, so the amplitude of Lei
and Ren with `C ≥ Λ²` is an instance of that bound.
Proof idea: the exponent is nonnegative (`exponent_nonneg`), so the exponential is at most `1`,
and `C⁻¹ Λ² ≤ 1`. -/
theorem amplitude_mul_le {h j η₀ Λ C η : ℝ} (p : Parameters h j)
    (hη₀ : η₀ ∈ Ioo (-j / 4) (-j / 5)) (hroot : H h j η₀ = 0) (hΛ : 0 < Λ) (hC : Λ ^ 2 ≤ C)
    (hη : η ∈ Icc (-1 : ℝ) 1) : amplitude h j η₀ Λ C η * Λ ^ 2 ≤ 1 := by
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hG := exponent_nonneg p hη₀ hroot hη
  have hexp : Real.exp (-(Λ * exponent h j η₀ η)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hinv : C⁻¹ * Λ ^ 2 ≤ 1 := by
    rw [inv_mul_le_iff₀ hCpos]
    linarith
  unfold amplitude
  have hCi : 0 ≤ C⁻¹ * Λ ^ 2 := by positivity
  nlinarith [Real.exp_pos (-(Λ * exponent h j η₀ η))]

/-- For `j ≠ 0`, the derivative of the amplitude: `F₀' = -Λ (L H∗ / (H∗² + σ²)) F₀`. -/
theorem hasDerivAt_amplitude (h : ℝ) {j : ℝ} (hj : j ≠ 0) (η₀ Λ C η : ℝ) :
    HasDerivAt (amplitude h j η₀ Λ C)
      (-(Λ * phaseSlope h j η) * amplitude h j η₀ Λ C η) η := by
  have hG : HasDerivAt (exponent h j η₀) (phaseSlope h j η) η :=
    ((continuous_phaseSlope h hj).integral_hasStrictDerivAt η₀ η).hasDerivAt
  have h1 : HasDerivAt (fun w : ℝ ↦ -(Λ * exponent h j η₀ w)) (-(Λ * phaseSlope h j η)) η :=
    (hG.const_mul Λ).fun_neg
  have h2 : HasDerivAt (amplitude h j η₀ Λ C)
      (C⁻¹ * (Real.exp (-(Λ * exponent h j η₀ η)) * -(Λ * phaseSlope h j η))) η :=
    (h1.exp).const_mul C⁻¹
  convert h2 using 1
  unfold amplitude
  ring

/-- For `j ≠ 0`, the transport identity of the amplitude: `H∗ F₀' = -Λ L χ F₀`. For `Λ > 0`
and `L > 0` this term raises the radial decay rate of the model where `χ > 0`, that is away from
the zero of `H∗`. -/
theorem transport_amplitude (h : ℝ) {j : ℝ} (hj : j ≠ 0) (η₀ Λ C η : ℝ) :
    H h j η * deriv (amplitude h j η₀ Λ C) η =
      -(Λ * L h η * chi h j (j / 500) η) * amplitude h j η₀ Λ C η := by
  have hden : (H h j η) ^ 2 + (j / 500) ^ 2 ≠ 0 := by positivity
  rw [(hasDerivAt_amplitude h hj η₀ Λ C η).deriv]
  unfold phaseSlope chi
  field_simp

/-- The real phase of the default library at the cutoff width `σ = j/500` is minus the integral
of the integrand of the exponent from `0`. -/
theorem realPhase_eq (h j x : ℝ) :
    NaturalAxisCoefficients.realPhase h j (j / 500) x = -∫ w in (0 : ℝ)..x, phaseSlope h j w := by
  have hg : ∀ w : ℝ, NaturalAxisCoefficients.realGradient h j (j / 500) w = -phaseSlope h j w := by
    intro w
    unfold NaturalAxisCoefficients.realGradient phaseSlope
    ring
  unfold NaturalAxisCoefficients.realPhase
  rw [intervalIntegral.mul_integral_comp_mul_right]
  simp only [zero_mul, one_mul, hg, intervalIntegral.integral_neg]

/-- The amplitude `C⁻¹ exp(-Λ G)` with base point `η₀` is the amplitude `realAmplitude` of the
default library, whose phase is based at `0`, at the normalization `C exp(Λ G(0))`, for
`j ≠ 0`. Here `h`, `η₀`, `Λ`, `C` and `η` are arbitrary real numbers.

Why it matters: the amplitudes of Lei and Ren and of the default library are the same family,
and the identity translates the normalization constant of one into that of the other.
Proof idea: the phase of the default library is minus the integral of the same integrand from
`0` (`realPhase_eq`); split the integral from `η₀` to `η` at `0`. -/
@[answers zoom : family]
theorem amplitude_eq_realAmplitude (h : ℝ) {j : ℝ} (hj : j ≠ 0) (η₀ Λ C η : ℝ) :
    amplitude h j η₀ Λ C η =
      NaturalAxisCoefficients.realAmplitude h j (j / 500) Λ
        (C * Real.exp (Λ * exponent h j η₀ 0)) η := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (phaseSlope h j) MeasureTheory.volume a b :=
    fun a b ↦ (continuous_phaseSlope h hj).intervalIntegrable a b
  have hadd : exponent h j η₀ η = exponent h j η₀ 0 + ∫ w in (0 : ℝ)..η, phaseSlope h j w := by
    unfold exponent
    rw [intervalIntegral.integral_add_adjacent_intervals (hint η₀ 0) (hint 0 η)]
  unfold amplitude NaturalAxisCoefficients.realAmplitude
  rw [realPhase_eq, hadd,
    show -(Λ * (exponent h j η₀ 0 + ∫ w in (0 : ℝ)..η, phaseSlope h j w)) =
      Λ * -(∫ w in (0 : ℝ)..η, phaseSlope h j w) - Λ * exponent h j η₀ 0 by ring,
    Real.exp_sub, inv_mul_eq_div, div_div, mul_comm (Real.exp (Λ * exponent h j η₀ 0)) C]

/-! ### The exit bound for the amplitude of Lei and Ren -/

/-- **The exit bound for the linear model with the amplitude `C⁻¹ exp(-ΛG)`,** for the pressure
data of the default library. For `0 < h ≤ 1/100`, `0 < j ≤ 1/20`, `Λ ≥ 500`, `Λ ≥ j⁻²`,
`C ≥ Λ²`, `η₀ ∈ (-j/4, -j/5)` the zero of `H∗` and every axis pressure with `PressureData`: the
cone size of the linear model at the exit radius `X = 4/Λ` exceeds `3` for all `|η| ≤ 1`. -/
theorem three_lt_coneSize {h j Λ C η₀ η : ℝ} {P : ℝ → ℝ} (p : Parameters h j)
    (pP : PressureData P) (hΛ : 500 ≤ Λ) (hΛj : 1 ≤ j ^ 2 * Λ) (hC : Λ ^ 2 ≤ C)
    (hη₀ : η₀ ∈ Ioo (-j / 4) (-j / 5)) (hroot : H h j η₀ = 0) (hη : η ∈ Icc (-1 : ℝ) 1) :
    3 < coneSize (swirl (amplitude h j η₀ Λ C) h j Λ) (axial h j P) (4 / Λ, η) := by
  have hΛpos : 0 < Λ := by linarith
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC
  exact three_lt_coneSize_of_amplitude p hΛ hΛj hη (amplitude_pos h j η₀ Λ hCpos η)
    (amplitude_mul_le p hη₀ hroot hΛpos hC hη)
    fun hmem ↦ AxisData.pressureData_sign pP hη (by linarith [hmem.2, p.j_pos])

/-- The same exit bound for an axis pressure with the two pressure bounds of Lei and Ren
(`AxisData.PressureBounds`). This is the inequality `κ^m(R_a, Z) > 3` of their lemma on the exit
bound for the linear model, here for `0 < h ≤ 1/100` (they assume `δ = 2h ≤ 1/100`). The two
regional statements of that lemma are `three_lt_p1` and `three_lt_axial`. The hypotheses are
`0 < j ≤ 1/20`, `Λ ≥ 500`, `j² Λ ≥ 1`, `C ≥ Λ²`, the base point `η₀ ∈ (-j/4, -j/5)` a zero of
`H∗`, and `|η| ≤ 1`.

Why it matters: this is the exit bound in the setting of Lei and Ren, with their amplitude and
their pressure bounds, for all `|η| ≤ 1`.
Proof idea: `three_lt_coneSize_of_amplitude` with `amplitude_pos`, `amplitude_mul_le` and the
sign of the pressure in `(-j/4, -j/5)` (`AxisData.PressureBounds.sign`). -/
theorem three_lt_coneSize_of_pressureBounds {h j Λ C η₀ η Ps : ℝ} {P : ℝ → ℝ}
    (p : Parameters h j) (b : AxisData.PressureBounds Ps P) (hΛ : 500 ≤ Λ)
    (hΛj : 1 ≤ j ^ 2 * Λ) (hC : Λ ^ 2 ≤ C) (hη₀ : η₀ ∈ Ioo (-j / 4) (-j / 5))
    (hroot : H h j η₀ = 0) (hη : η ∈ Icc (-1 : ℝ) 1) :
    3 < coneSize (swirl (amplitude h j η₀ Λ C) h j Λ) (axial h j P) (4 / Λ, η) := by
  have hΛpos : 0 < Λ := by linarith
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC
  exact three_lt_coneSize_of_amplitude p hΛ hΛj hη (amplitude_pos h j η₀ Λ hCpos η)
    (amplitude_mul_le p hη₀ hroot hΛpos hC hη)
    fun hmem ↦ b.sign (by linarith [hmem.1, p.j_le]) (by linarith [hmem.2, p.j_pos])

/-- The hypotheses of the exit bound are satisfiable: for every `0 < h ≤ 1/100` and
`0 < j ≤ 1/20` the zero `η₀` of `H∗` exists, and with `Λ = max 500 j⁻²`, `C = Λ²` and the
reference pressure `-5 Ps² / (2 (1 + η²)²)`, `Ps ≥ 1`, the cone size of the model at the exit
exceeds `3` for all `|η| ≤ 1`.

Why it matters: the exit bound is not a statement about an empty set of parameters. This is one
explicit model for each `h`, `j` and `Ps`.
Proof idea: the zero of `H∗` exists (`NaturalAxisRange.exists_unique_root`), the reference
pressure has the pressure bounds (`AxisData.pressureBounds_reference`), and
`three_lt_coneSize_of_pressureBounds` applies with `Λ = max 500 j⁻²` and `C = Λ²`. -/
@[answers perturbation : example]
theorem exists_model {h j Ps : ℝ} (p : Parameters h j) (hPs : 1 ≤ Ps) :
    ∃ η₀ ∈ Ioo (-j / 4) (-j / 5), H h j η₀ = 0 ∧ ∀ η ∈ Icc (-1 : ℝ) 1,
      3 < coneSize
        (swirl (amplitude h j η₀ (max 500 (j⁻¹ ^ 2)) (max 500 (j⁻¹ ^ 2) ^ 2)) h j
          (max 500 (j⁻¹ ^ 2)))
        (axial h j fun η : ℝ ↦ -(5 * Ps ^ 2) / (2 * (1 + η ^ 2) ^ 2))
        (4 / max 500 (j⁻¹ ^ 2), η) := by
  obtain ⟨η₀, hη₀, hroot, -⟩ := exists_unique_root p
  refine ⟨η₀, hη₀, hroot, fun η hη ↦ ?_⟩
  have hj := p.j_pos
  have hΛj : 1 ≤ j ^ 2 * max 500 (j⁻¹ ^ 2) := by
    have h1 : j ^ 2 * j⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hj.ne', one_pow]
    have h2 : j ^ 2 * j⁻¹ ^ 2 ≤ j ^ 2 * max 500 (j⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg j)
    linarith
  exact three_lt_coneSize_of_pressureBounds p (AxisData.pressureBounds_reference hPs)
    (le_max_left _ _) hΛj le_rfl hη₀ hroot hη

end NavierStokes.LeiRen.LinearModel

end
