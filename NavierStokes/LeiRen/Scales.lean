/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Questions.NavierStokes

/-!
# Bounds forced by the parameter formulas and constraints of Lei and Ren for the leading profile

## Motivation

Which numbers do the parameter choices of Lei and Ren force on the scales of the leading
profile? Lei and Ren fix part of the parameters of the inner construction of the leading profile
by formulas, in terms of constants without numerical value (`C_pres ≥ 1`, `e∗`, `K₁ ≥ 1`, `c∗`),
and bound the others from one side: the gluing accuracy `ε₀ = [10⁶ (1 + K_N)]⁻¹` with
`K_N = 1000 (1 + C_pres)`, `C_pres ≥ 1`; the axis shift `j = η_tol / 8` with
`η_tol = min {ε₀/4, e∗/100}`; the cutoff width `σ₀ = j/500`; the core scale
`Λ ≥ max {500, j⁻²}`; the normalization constant `C∗ ≥ Λ²`; the exit radius `R_a = 4/Λ`; the
reference radius `R_ref = 110 (C∗ P∗)¹⁰` with `P∗ ≥ 1`; and the collar width `h_b = c∗ K⁻¹⁰⁰`
with `K ≥ 10⁶ + 100 + R_a⁻¹ + C∗ + P∗` and `0 < c∗ ≤ min {ε₀/(10¹⁰ K₁), η_tol/(12 K₁)}`,
`K₁ ≥ 1`. This module evaluates what these constraints force.

It serves question `zoom` (Hou's fifth question, thought experiment `zoom`): the exit radius of
the core and the reference radius are radii of the leading profile in the similarity variable,
and the collar width is a logarithmic length in it. So the bounds say how many orders of
magnitude a computation that follows these choices would have to span.

## The idea

Every bound is arithmetic, and each one is put into the next. The gluing accuracy is at most
`1/(2001 · 10⁶)` because `C_pres ≥ 1`. The axis shift is at most one thirty-second of it. The
core scale is at least the inverse square of the axis shift, the normalization constant is at
least the square of the core scale, the reference radius contains the tenth power of the
normalization constant, and the collar width contains the inverse of the hundredth power of a
number that exceeds the normalization constant. The constraints are recorded as a structure, so
every statement holds for every tuple of numbers that satisfies them, and one explicit tuple
shows that the structure has an instance.

## Main results

* **definition** `NavierStokes.LeiRen.Scales.Choices`: the scalar constraints above as a
  structure. It is a subset of the constraints of Lei and Ren: it omits the analytic estimates,
  their constants, further terms of `K`, the stronger condition on `C∗` for the nonlinear core
  and the order of the choices. `gluingConstant`, `gluingAccuracy`, `tolerance` are `K_N`, `ε₀`,
  `η_tol`, and `Choices.cutoffWidth`, `Choices.exitRadius`, `Choices.referenceRadius`,
  `Choices.collarWidth` are `σ₀`, `R_a`, `R_ref`, `h_b`.
* **definition** `NavierStokes.LeiRen.Scales.sample`: a record that satisfies the scalar
  constraints of `Choices`, so the statements below are not vacuous. It does not realize the
  analytic construction of Lei and Ren.

The bounds below are necessary consequences of the stated formulas, for every record of
`Choices`:

* **general lemma** `NavierStokes.LeiRen.Scales.Choices.j_le`: `j ≤ 1/(64032 · 10⁶)`, below
  `1.6 · 10⁻¹¹`.
* **general lemma** `NavierStokes.LeiRen.Scales.Choices.le_scale`,
  `NavierStokes.LeiRen.Scales.Choices.exitRadius_mem`: `Λ ≥ 4.1 · 10²¹` and `0 < R_a < 10⁻²¹`.
* **general lemma** `NavierStokes.LeiRen.Scales.Choices.le_normalization`,
  `NavierStokes.LeiRen.Scales.Choices.referenceRadius_gt`,
  `NavierStokes.LeiRen.Scales.Choices.radius_ratio_gt`: `C∗ ≥ 1.68 · 10⁴³` (so `C∗ > 0`,
  `NavierStokes.LeiRen.Scales.Choices.normalization_pos`), `R_ref > 10⁴³⁴` and
  `R_ref / R_a > 10⁴⁵⁵`.
* **general lemma** `NavierStokes.LeiRen.Scales.Choices.collarWidth_mem`: `0 < h_b < 10⁻⁴³¹⁹`.
* **general lemma** `NavierStokes.LeiRen.Scales.Choices.model_hypotheses`,
  `NavierStokes.LeiRen.Scales.Choices.cutoffWidth_mem`: the instance for the linear model. Every
  record satisfies the four scalar inequalities `j ≤ 1/20`, `Λ ≥ 500`, `j² Λ ≥ 1`, `C∗ ≥ Λ²`
  used by the exit bound for the linear model
  (`NavierStokes.LeiRen.LinearModel.three_lt_coneSize`); the remaining hypotheses of that bound
  (the range of `h`, the pressure, the amplitude) are separate. Its cutoff width `σ₀ = j/500` is
  positive and below `3.2 · 10⁻¹⁴`.

## Relations

* Inside the module the bounds form a chain: `gluingAccuracy_mem` gives `Choices.j_le`, which
  gives `Choices.le_scale`, which gives `Choices.exitRadius_mem` and `Choices.le_normalization`.
  `Choices.referenceRadius_gt` uses `Choices.le_normalization`, `Choices.radius_ratio_gt` uses
  `Choices.referenceRadius_gt` and `Choices.exitRadius_mem`, and `Choices.collarWidth_mem` uses
  `Choices.le_normalization` and `Choices.cstar_lt`.
* The module imports Mathlib and `Questions.NavierStokes` only. `Choices.model_hypotheses`
  states the scalar hypotheses of `NavierStokes.LeiRen.LinearModel.three_lt_coneSize` and of
  `NavierStokes.LeiRen.LinearModel.three_lt_coneSize_of_pressureBounds` for the recorded
  choices, and `NavierStokes.LeiRen.Relations.three_lt_coneSize_of_choices` applies the second
  with them: the exit bound of the linear model at the recorded choices.
* A consequence that is not stated as a theorem: `1/C∗ < 6 · 10⁻⁴⁴` by
  `Choices.le_normalization`, and for `0 < h ≤ 1/100`, `|η| ≤ 1` and the base point at the zero
  of `H∗` the amplitude `C∗⁻¹ exp(-ΛG)` of the linear model is at most `1/C∗` by
  `NavierStokes.LeiRen.LinearModel.exponent_nonneg`.

## What stays open

* These are necessary arithmetic consequences of the parameter formulas that Lei and Ren state.
  They are not sufficient conditions for constructing a profile: the record `sample` satisfies
  the constraints and realizes no construction.
* They do not show that the mechanism requires these scales, and they are not statements about
  the construction of the default library, whose parameters are existential.

## Implementation notes

Three theorems raise `maxRecDepth`: the elaborator needs it for powers of real numbers with
literal natural exponents of a few hundred and more. The radii are in the similarity variable
`R = r²/(2λ²)` of Lei and Ren, which is the variable `X` of the default library.

## References

* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part I*,
  arXiv:2609.35406v3: the fixed axis choices (4.27), the radii (6.6), the parameters (6.22) of the
  linear model, the data size `K` of (6.38) and the collar width `h_b = c∗ K⁻¹⁰⁰` of Section 6.2.
-/

noncomputable section

namespace NavierStokes.LeiRen.Scales

/-- The constant `K_N = 1000 (1 + C_pres)` of the gluing accuracy. -/
def gluingConstant (Cpres : ℝ) : ℝ := 1000 * (1 + Cpres)

/-- The gluing accuracy `ε₀ = [10⁶ (1 + K_N)]⁻¹`. -/
def gluingAccuracy (Cpres : ℝ) : ℝ := (10 ^ 6 * (1 + gluingConstant Cpres))⁻¹

/-- The tolerance `η_tol = min {ε₀/4, e∗/100}`. -/
def tolerance (Cpres estar : ℝ) : ℝ := min (gluingAccuracy Cpres / 4) (estar / 100)

/-- The gluing accuracy is positive and at most `1/(2001 · 10⁶)` for `C_pres ≥ 1`. -/
theorem gluingAccuracy_mem {Cpres : ℝ} (h : 1 ≤ Cpres) :
    0 < gluingAccuracy Cpres ∧ gluingAccuracy Cpres ≤ 1 / (2001 * 10 ^ 6) := by
  have hpos : (0 : ℝ) < 10 ^ 6 * (1 + gluingConstant Cpres) := by
    unfold gluingConstant
    positivity
  refine ⟨inv_pos.mpr hpos, ?_⟩
  unfold gluingAccuracy
  rw [one_div]
  apply inv_anti₀ (by norm_num)
  unfold gluingConstant
  nlinarith

/-- Scalar constraints on the parameters of Lei and Ren's inner construction of the leading
profile. The fields stand for the quantities of Lei and Ren; the structure records only the
listed inequalities, a subset of their constraints. -/
structure Choices where
  /-- The absolute pressure constant `C_pres`. -/
  Cpres : ℝ
  /-- The threshold `e∗` for the correction of the five moments. -/
  estar : ℝ
  /-- The absolute constant `K₁` of the bridge and switch estimates. -/
  K1 : ℝ
  /-- The constant `c∗` of the collar width. -/
  cstar : ℝ
  /-- The axis shift `j`. -/
  j : ℝ
  /-- The core scale `Λ`. -/
  scale : ℝ
  /-- The normalization constant `C∗`: the amplitude of the linear model is `C∗⁻¹ exp(-ΛG)`. -/
  normalization : ℝ
  /-- The swirl amplitude `P∗` of the outer profile. -/
  Pstar : ℝ
  /-- The data size `K` of the exit. -/
  K : ℝ
  /-- The pressure constant is at least one. -/
  Cpres_ge : 1 ≤ Cpres
  /-- The moment threshold is positive. -/
  estar_pos : 0 < estar
  /-- The bridge constant is at least one. -/
  K1_ge : 1 ≤ K1
  /-- The axis shift is `η_tol / 8`. -/
  j_eq : j = tolerance Cpres estar / 8
  /-- The core scale is at least `max {500, j⁻²}`. -/
  scale_ge : max 500 (j⁻¹ ^ 2) ≤ scale
  /-- The normalization constant is at least `Λ²`. -/
  normalization_ge : scale ^ 2 ≤ normalization
  /-- The outer swirl amplitude is at least one. -/
  Pstar_ge : 1 ≤ Pstar
  /-- The data size is at least `10⁶ + 100 + R_a⁻¹ + C∗ + P∗`, with `R_a⁻¹ = Λ/4`. In the
  paper of Lei and Ren it contains further nonnegative terms. -/
  K_ge : 10 ^ 6 + 100 + scale / 4 + normalization + Pstar ≤ K
  /-- The collar constant is positive. -/
  cstar_pos : 0 < cstar
  /-- The collar constant is at most `min {ε₀/(10¹⁰ K₁), η_tol/(12 K₁)}`. -/
  cstar_le : cstar ≤ min (gluingAccuracy Cpres / (10 ^ 10 * K1))
    (tolerance Cpres estar / (12 * K1))

namespace Choices

variable (c : Choices)

/-- The cutoff width `σ₀ = j/500`. -/
def cutoffWidth : ℝ := c.j / 500

/-- The exit radius of the core, `R_a = 4/Λ`. -/
def exitRadius : ℝ := 4 / c.scale

/-- The reference radius `R_ref = 110 (C∗ P∗)¹⁰`. -/
def referenceRadius : ℝ := 110 * (c.normalization * c.Pstar) ^ 10

/-- The logarithmic length `h_b = c∗ K⁻¹⁰⁰` of the interval after the exit on which the shear is
reduced. -/
def collarWidth : ℝ := c.cstar * (c.K ^ 100)⁻¹

/-- The tolerance is positive. -/
theorem tolerance_pos : 0 < tolerance c.Cpres c.estar :=
  lt_min (div_pos (gluingAccuracy_mem c.Cpres_ge).1 (by norm_num))
    (div_pos c.estar_pos (by norm_num))

/-- The axis shift is positive. -/
theorem j_pos : 0 < c.j := by
  rw [c.j_eq]
  exact div_pos c.tolerance_pos (by norm_num)

/-- The axis shift is at most `1/(64032 · 10⁶)`, which is below `1.6 · 10⁻¹¹`. This holds for
every record of the constraints `Choices`.

Why it matters: the axis shift is the first parameter of the list with a numerical bound, and
every later bound of this module follows from it. It is a necessary consequence of the stated
choices, not a property of the mechanism and not of the Lean construction.
Proof idea: `j = η_tol / 8`, `η_tol ≤ ε₀ / 4` and `ε₀ ≤ 1/(2001 · 10⁶)`, and
`2001 · 4 · 8 = 64032`. -/
@[answers zoom : lemma]
theorem j_le : c.j ≤ 1 / (64032 * 10 ^ 6) := by
  have h1 := (gluingAccuracy_mem c.Cpres_ge).2
  have h2 : tolerance c.Cpres c.estar ≤ gluingAccuracy c.Cpres / 4 := min_le_left _ _
  rw [c.j_eq]
  have h3 : gluingAccuracy c.Cpres / 4 / 8 ≤ 1 / (2001 * 10 ^ 6) / 4 / 8 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact div_le_div_of_nonneg_right h1 (by norm_num)
  have h4 : tolerance c.Cpres c.estar / 8 ≤ gluingAccuracy c.Cpres / 4 / 8 :=
    div_le_div_of_nonneg_right h2 (by norm_num)
  have h5 : (1 : ℝ) / (2001 * 10 ^ 6) / 4 / 8 = 1 / (64032 * 10 ^ 6) := by norm_num
  linarith

/-- The cutoff width is positive and below `3.2 · 10⁻¹⁴`, for every record.

Why it matters: `σ₀ = j/500` is the width of the cutoff of the linear model
(`NavierStokes.LeiRen.LinearModel`), so this is the range of that width for the recorded
choices.
Proof idea: `0 < j ≤ 1/(64032 · 10⁶) < 1.6 · 10⁻¹¹` by `j_pos` and `j_le`, divided by `500`. -/
theorem cutoffWidth_mem : 0 < c.cutoffWidth ∧ c.cutoffWidth < 32 / 10 ^ 15 := by
  have h1 := c.j_pos
  have h2 := c.j_le
  have h3 : (1 : ℝ) / (64032 * 10 ^ 6) < 16 / 10 ^ 12 := by norm_num
  unfold cutoffWidth
  constructor
  · positivity
  · linarith

/-- The core scale is at least `4.1 · 10²¹`, for every record.

Why it matters: the core scale `Λ` fixes the exit radius `4/Λ` of the core and bounds the
normalization constant from below.
Proof idea: `Λ ≥ j⁻²` and `j⁻¹ ≥ 64032 · 10⁶` by `j_le`, and `(64032 · 10⁶)² ≥ 4.1 · 10²¹`. -/
theorem le_scale : 41 * 10 ^ 20 ≤ c.scale := by
  have h1 : (64032 * 10 ^ 6 : ℝ) ≤ c.j⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) c.j_pos, ← one_div]
    exact c.j_le
  have h2 : (64032 * 10 ^ 6 : ℝ) ^ 2 ≤ c.j⁻¹ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have h3 : c.j⁻¹ ^ 2 ≤ c.scale := (le_max_right _ _).trans c.scale_ge
  have h4 : (41 * 10 ^ 20 : ℝ) ≤ (64032 * 10 ^ 6) ^ 2 := by norm_num
  linarith

/-- The core scale is positive. -/
theorem scale_pos : 0 < c.scale := lt_of_lt_of_le (by norm_num) c.le_scale

/-- Every record satisfies the four scalar inequalities `j ≤ 1/20`, `Λ ≥ 500`, `j² Λ ≥ 1` and
`C∗ ≥ Λ²` that the exit bound for the linear model uses
(`NavierStokes.LeiRen.LinearModel.three_lt_coneSize`). The other hypotheses of that bound are
not part of the record.

Why it matters: the recorded choices are an instance of the scalar hypotheses of the linear
model, so the exit bound is not about an empty range of parameters.
Proof idea: `j ≤ 1/(64032 · 10⁶) ≤ 1/20` by `j_le`, and the other three are the fields
`scale_ge` and `normalization_ge` of the record. -/
theorem model_hypotheses :
    c.j ≤ 1 / 20 ∧ 500 ≤ c.scale ∧ 1 ≤ c.j ^ 2 * c.scale ∧ c.scale ^ 2 ≤ c.normalization := by
  have hj := c.j_pos
  have h1 : c.j ^ 2 * c.j⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hj.ne', one_pow]
  have h2 : c.j ^ 2 * c.j⁻¹ ^ 2 ≤ c.j ^ 2 * c.scale :=
    mul_le_mul_of_nonneg_left ((le_max_right _ _).trans c.scale_ge) (sq_nonneg _)
  refine ⟨?_, (le_max_left _ _).trans c.scale_ge, by linarith, c.normalization_ge⟩
  have h3 := c.j_le
  have h4 : (1 : ℝ) / (64032 * 10 ^ 6) ≤ 1 / 20 := by norm_num
  linarith

/-- The exit radius of the core is positive and below `10⁻²¹`, for every record. The radius is
in the similarity variable.

Why it matters: the inner core of the leading profile of Lei and Ren ends at this radius, so a
computation that follows their choices has to resolve the similarity variable below `10⁻²¹`. It
is a necessary consequence of the stated choices, not a property of the mechanism.
Proof idea: `R_a = 4/Λ` and `Λ ≥ 4.1 · 10²¹` by `le_scale`. -/
@[answers zoom : lemma]
theorem exitRadius_mem : 0 < c.exitRadius ∧ c.exitRadius < 1 / 10 ^ 21 := by
  have h := c.le_scale
  have hpos := c.scale_pos
  unfold exitRadius
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  nlinarith

/-- The normalization constant is at least `1.68 · 10⁴³`, for every record.

Why it matters: the amplitude of the linear model is `C∗⁻¹ exp(-ΛG)`, and the reference radius
and the collar width are bounded through `C∗`.
Proof idea: `C∗ ≥ Λ²` and `Λ ≥ 4.1 · 10²¹` by `le_scale`, and `(4.1 · 10²¹)² ≥ 1.68 · 10⁴³`. -/
theorem le_normalization : 168 * 10 ^ 41 ≤ c.normalization := by
  have h1 : (41 * 10 ^ 20 : ℝ) ^ 2 ≤ c.scale ^ 2 := pow_le_pow_left₀ (by norm_num) c.le_scale 2
  have h2 : (168 * 10 ^ 41 : ℝ) ≤ (41 * 10 ^ 20) ^ 2 := by norm_num
  linarith [c.normalization_ge]

/-- The normalization constant is positive, for every record.

Why it matters: the proof of `referenceRadius_gt` uses it as a hint for its arithmetic.
Proof idea: `C∗ ≥ 1.68 · 10⁴³` by `le_normalization`. -/
theorem normalization_pos : 0 < c.normalization :=
  lt_of_lt_of_le (by norm_num) c.le_normalization

set_option maxRecDepth 8192 in
/-- The reference radius exceeds `10⁴³⁴`, for every record. The radius is in the similarity
variable.

Why it matters: with the exit radius below `10⁻²¹` the leading profile of these choices spans
more than `455` orders of magnitude of the similarity variable (`radius_ratio_gt`). It is a
necessary consequence of the stated choices, not a property of the mechanism.
Proof idea: `R_ref = 110 (C∗ P∗)¹⁰` with `C∗ ≥ 1.68 · 10⁴³` (`le_normalization`) and `P∗ ≥ 1`,
and `110 · 168¹⁰ > 10²⁴`. -/
@[answers zoom : lemma]
theorem referenceRadius_gt : 10 ^ 434 < c.referenceRadius := by
  have h1 : (168 * 10 ^ 41 : ℝ) ≤ c.normalization * c.Pstar := by
    have h2 := c.le_normalization
    nlinarith [c.Pstar_ge, c.normalization_pos]
  have h3 : (168 * 10 ^ 41 : ℝ) ^ 10 ≤ (c.normalization * c.Pstar) ^ 10 :=
    pow_le_pow_left₀ (by norm_num) h1 10
  have h4 : (10 : ℝ) ^ 434 < 110 * (168 * 10 ^ 41) ^ 10 := by
    have e1 : (10 : ℝ) ^ 434 = 10 ^ 24 * 10 ^ 410 := by rw [← pow_add]
    have e2 : ((168 : ℝ) * 10 ^ 41) ^ 10 = 168 ^ 10 * 10 ^ 410 := by rw [mul_pow, ← pow_mul]
    rw [e1, e2, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  unfold referenceRadius
  exact lt_of_lt_of_le h4 (mul_le_mul_of_nonneg_left h3 (by norm_num))

set_option maxRecDepth 8192 in
/-- The reference radius exceeds the exit radius of the core by a factor above `10⁴⁵⁵`, for
every record.

Why it matters: this is the range of the similarity variable between the two radii, in one
number.
Proof idea: `R_ref > 10⁴³⁴` (`referenceRadius_gt`) and `R_a < 10⁻²¹` (`exitRadius_mem`). -/
theorem radius_ratio_gt : 10 ^ 455 < c.referenceRadius / c.exitRadius := by
  have h1 := c.referenceRadius_gt
  obtain ⟨h2, h3⟩ := c.exitRadius_mem
  have h4 : 10 ^ 21 * c.exitRadius < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp h3
  have e : (10 : ℝ) ^ 455 = 10 ^ 434 * 10 ^ 21 := by rw [← pow_add]
  rw [lt_div_iff₀ h2, e, mul_assoc]
  calc (10 : ℝ) ^ 434 * (10 ^ 21 * c.exitRadius) < 10 ^ 434 * 1 :=
        mul_lt_mul_of_pos_left h4 (by positivity)
    _ = 10 ^ 434 := mul_one _
    _ < c.referenceRadius := h1

/-- The collar constant is below `10⁻¹⁹`. -/
theorem cstar_lt : c.cstar < 1 / 10 ^ 19 := by
  have h1 := (gluingAccuracy_mem c.Cpres_ge).2
  have hK : (0 : ℝ) < 10 ^ 10 * c.K1 := by nlinarith [c.K1_ge]
  have h2 : c.cstar ≤ gluingAccuracy c.Cpres / (10 ^ 10 * c.K1) :=
    c.cstar_le.trans (min_le_left _ _)
  have h3 : gluingAccuracy c.Cpres / (10 ^ 10 * c.K1) ≤ gluingAccuracy c.Cpres / 10 ^ 10 :=
    div_le_div_of_nonneg_left (gluingAccuracy_mem c.Cpres_ge).1.le (by norm_num)
      (by nlinarith [c.K1_ge])
  have h4 : gluingAccuracy c.Cpres / 10 ^ 10 ≤ 1 / (2001 * 10 ^ 6) / 10 ^ 10 :=
    div_le_div_of_nonneg_right h1 (by norm_num)
  have h5 : (1 : ℝ) / (2001 * 10 ^ 6) / 10 ^ 10 < 1 / 10 ^ 19 := by norm_num
  linarith

set_option maxRecDepth 100000 in
/-- The collar width `h_b = c∗ K⁻¹⁰⁰` is positive and below `10⁻⁴³¹⁹`, for every record.

Why it matters: it is the smallest of the lengths evaluated in this module, the logarithmic
length of the interval after the exit on which the shear is reduced. It is a necessary
consequence of the stated choices, not a property of the mechanism.
Proof idea: `K ≥ C∗ ≥ 10⁴³` by `K_ge` and `le_normalization`, so `K¹⁰⁰ ≥ 10⁴³⁰⁰`, and
`c∗ < 10⁻¹⁹` by `cstar_lt`. -/
@[answers zoom : lemma]
theorem collarWidth_mem : 0 < c.collarWidth ∧ c.collarWidth < 1 / 10 ^ 4319 := by
  have hK : (10 : ℝ) ^ 43 ≤ c.K := by
    have h1 := c.le_normalization
    have h2 := c.K_ge
    have h3 := c.scale_pos
    have h4 := c.Pstar_ge
    have h5 : (10 : ℝ) ^ 43 ≤ 168 * 10 ^ 41 := by norm_num
    linarith
  have hKpos : 0 < c.K := lt_of_lt_of_le (by norm_num) hK
  have hpow : (10 : ℝ) ^ 4300 ≤ c.K ^ 100 := by
    have e : (10 : ℝ) ^ 4300 = (10 ^ 43) ^ 100 := by rw [← pow_mul]
    rw [e]
    exact pow_le_pow_left₀ (by norm_num) hK 100
  have hinv : (c.K ^ 100)⁻¹ ≤ ((10 : ℝ) ^ 4300)⁻¹ := inv_anti₀ (by positivity) hpow
  have hinvpos : 0 < (c.K ^ 100)⁻¹ := by positivity
  have hc := c.cstar_lt
  have e2 : (1 : ℝ) / 10 ^ 4319 = 1 / 10 ^ 19 * (10 ^ 4300)⁻¹ := by
    rw [one_div, one_div, ← mul_inv, ← pow_add]
  unfold collarWidth
  refine ⟨mul_pos c.cstar_pos hinvpos, ?_⟩
  rw [e2]
  calc c.cstar * (c.K ^ 100)⁻¹ < 1 / 10 ^ 19 * (c.K ^ 100)⁻¹ :=
        mul_lt_mul_of_pos_right hc hinvpos
    _ ≤ 1 / 10 ^ 19 * ((10 : ℝ) ^ 4300)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)

end Choices

/-- A record that satisfies the scalar constraints: `C_pres = e∗ = K₁ = P∗ = 1`,
`j = η_tol/8`, `Λ = max {500, j⁻²}`, `C∗ = Λ²`; `K` saturates the lower bound of the record and
`c∗` its upper bound. It does not realize the analytic construction of Lei and Ren. -/
def sample : Choices where
  Cpres := 1
  estar := 1
  K1 := 1
  cstar := min (gluingAccuracy 1 / (10 ^ 10 * 1)) (tolerance 1 1 / (12 * 1))
  j := tolerance 1 1 / 8
  scale := max 500 ((tolerance 1 1 / 8)⁻¹ ^ 2)
  normalization := max 500 ((tolerance 1 1 / 8)⁻¹ ^ 2) ^ 2
  Pstar := 1
  K := 10 ^ 6 + 100 + max 500 ((tolerance 1 1 / 8)⁻¹ ^ 2) / 4 +
    max 500 ((tolerance 1 1 / 8)⁻¹ ^ 2) ^ 2 + 1
  Cpres_ge := le_rfl
  estar_pos := one_pos
  K1_ge := le_rfl
  j_eq := rfl
  scale_ge := le_rfl
  normalization_ge := le_rfl
  Pstar_ge := le_rfl
  K_ge := le_rfl
  cstar_pos := by
    have h := (gluingAccuracy_mem (le_refl (1 : ℝ))).1
    have ht : 0 < tolerance 1 1 := lt_min (div_pos h (by norm_num)) (by norm_num)
    exact lt_min (div_pos h (by norm_num)) (div_pos ht (by norm_num))
  cstar_le := le_rfl

end NavierStokes.LeiRen.Scales

end
