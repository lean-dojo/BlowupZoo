/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Questions.NavierStokes

/-!
# Averages of the translates of a smooth field

## Motivation

Is an average of translates of a smooth field with bounded derivatives again such a field, and
how far is it from the field? The results that use this module answer question `analytic` (Hou's
third question, "Could this blowup be built with a real-analytic force?", thought experiment
`analytic-force`). The folder answers it with companion flows: velocity and pressure of a flow of
Theorem 1.1 are replaced, on slabs of time, by Gaussian averages in space with a small positive
width, and the new force is the Navier-Stokes residual of the new fields. The Gaussian average is
an average in the sense of this module (`mollify` in `Gaussian.lean`). The module is general
analysis and has no fluid equations in it.

## The idea

For a finite measure `μ` on a space `Y` and a measurable map `τ : Y → Z` into a normed space,
the average of a field `w : Z → F` is the field `z ↦ ∫ y, w (z - τ y) ∂μ`. For a finite measure
and fields that are smooth with every derivative bounded, the average is again such a field and
derivatives of every order commute with it. The reason is differentiation under the integral
sign: the derivative of the integrand is bounded by a constant, and a constant is integrable for
a finite measure. In Lean the average is `average μ τ w` and the class of the fields is
`BoundedSmooth`.

For a probability measure and such a field, the average differs from the field, in every derivative
and with a polynomial weight, by at most a bound for the next derivative times a weighted moment of
`τ`; the estimate asks a size function `φ ≥ 0` with `φ z ≤ φ (z - v) + ‖v‖`, a field that vanishes
where `φ > R` for some `R ≥ 0`, an integrable weighted moment and values in a complete space. The
reason is the mean value inequality: the derivatives of order `k` at `z - τ y` and at `z` differ by
at most `C * ‖τ y‖`, where `C` bounds the derivative of order `k + 1`. Where this difference is not
zero, `φ z ≤ R + ‖τ y‖`, so the weight `(1 + φ z) ^ N` is at most `(1 + R + ‖τ y‖) ^ N`.

## Main results

* **definition** `NavierStokes.AnalyticForce.BoundedSmooth w`: `w` is smooth and each derivative is
  bounded.
* **definition** `NavierStokes.AnalyticForce.average μ τ w`: the average of the translates of
  `w`.
* **general lemma** `NavierStokes.AnalyticForce.fderiv_average`, `iteratedFDeriv_average`: for every
  finite measure, every measurable `τ` and every field with `BoundedSmooth`, the derivatives of the
  average are the averages of the derivatives (`iteratedFDeriv_average` asks that the space of the
  values is complete).
* **general lemma** `NavierStokes.AnalyticForce.average_clm_comp`: for every finite measure and
  every measurable `τ`, a continuous linear map commutes with the average of a bounded continuous
  field with values in complete spaces.
* **general lemma** `NavierStokes.AnalyticForce.BoundedSmooth.average`: for every finite measure,
  every measurable `τ` and every field with `BoundedSmooth` and values in a complete space, the
  average is smooth with bounded derivatives.
* **general lemma** `NavierStokes.AnalyticForce.weighted_norm_iteratedFDeriv_average_sub_le`: for a
  probability measure `μ`, a size function `φ ≥ 0` on `Z` with `φ z ≤ φ (z - v) + ‖v‖`, `R ≥ 0`,
  and a field with `BoundedSmooth` that vanishes where `φ > R`:
  `(1 + φ z) ^ N * ‖D^k (average μ τ w - w) z‖ ≤ C * ∫ (1 + R + ‖τ y‖) ^ N * ‖τ y‖ ∂μ`,
  where `C` bounds the derivative of order `k + 1` of `w`, for a measurable `τ` whose displayed
  weighted moment is integrable, and for values in a complete space.

## Relations

Apart from `Questions.NavierStokes` (the names of the questions, for the tag `answers`), the
module imports only Mathlib, and it does not mention the equations. From Mathlib,
`hasFDerivAt_integral_of_dominated_of_fderiv_le` (the derivative of an integral that depends on a
parameter) carries `hasFDerivAt_average`; `ContinuousLinearMap.integral_comp_comm` and
`ContinuousLinearEquiv.integral_comp_comm` move linear maps through the integral;
`Convex.norm_image_sub_le_of_norm_fderiv_le` is the mean value inequality of the estimate.

Later modules of this folder: `Gaussian.lean` defines the Gaussian average `mollify ρ w` as an
`average` with respect to its measure `gaussian`, and gets `BoundedSmooth.mollify`,
`fderiv_mollify`, `mollify_clm_comp` and `weighted_mollify_sub_le` from `BoundedSmooth.average`,
`fderiv_average`, `average_clm_comp` and `weighted_norm_iteratedFDeriv_average_sub_le`. The class
`BoundedSmooth` is used in `Small.lean`, `Companion.lean`, `NoGlobalSolution.lean`, `Theorem.lean`
and `UniformAnalytic.lean`. `Small.lean`, `Companion.lean`, `Theorem.lean` and
`UniformAnalytic.lean` get members of the class from `BoundedSmooth.of_hasCompactSupport`.

## What stays open

* `BoundedSmooth.average` does not record the bounds: the statement says that a bound exists for
  each derivative of the average, not which one.
* The module proves nothing about real-analyticity of an average. For the Gaussian average this is
  in `GaussianAnalytic.lean`.
* The estimate `weighted_norm_iteratedFDeriv_average_sub_le` is for probability measures and for
  fields that vanish where `φ > R`. The module has no estimate of the difference for other fields.
  The bound is of first order in the size of `τ`; no bound of higher order is stated.
* In the statements about derivatives the spaces `Z` and `F` are in the same universe
  (`Z : Type u`, `F : Type u`). All statements about `average` ask that `Z` is second
  countable, with its Borel σ-algebra.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace NavierStokes.AnalyticForce

universe u

section BoundedSmooth

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `w` is smooth and each of its derivatives is bounded on the whole space. -/
structure BoundedSmooth (w : Z → F) : Prop where
  /-- The field is smooth. -/
  contDiff : ContDiff ℝ ∞ w
  /-- Each derivative is bounded on the whole space. -/
  bound : ∀ k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k w z‖ ≤ C

/-- A smooth field with compact support has bounded derivatives. -/
theorem BoundedSmooth.of_hasCompactSupport {w : Z → F} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) : BoundedSmooth w :=
  ⟨hw, fun k ↦ (hw.continuous_iteratedFDeriv
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).bounded_above_of_compact_support
      (hs.iteratedFDeriv k)⟩

/-- The derivative of a smooth field with bounded derivatives is such a field. -/
theorem BoundedSmooth.fderiv {w : Z → F} (hw : BoundedSmooth w) : BoundedSmooth (fderiv ℝ w) := by
  refine ⟨hw.contDiff.fderiv_right le_rfl, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := hw.bound (k + 1)
  exact ⟨C, fun z ↦ by rw [norm_iteratedFDeriv_fderiv]; exact hC z⟩

/-- The sum of two smooth fields with bounded derivatives is such a field. -/
theorem BoundedSmooth.add {w₁ w₂ : Z → F} (h₁ : BoundedSmooth w₁) (h₂ : BoundedSmooth w₂) :
    BoundedSmooth fun z ↦ w₁ z + w₂ z := by
  refine ⟨h₁.contDiff.add h₂.contDiff, fun k ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := h₁.bound k
  obtain ⟨C₂, hC₂⟩ := h₂.bound k
  refine ⟨C₁ + C₂, fun z ↦ ?_⟩
  have hk : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  have h : iteratedFDeriv ℝ k (fun z ↦ w₁ z + w₂ z) z =
      iteratedFDeriv ℝ k w₁ z + iteratedFDeriv ℝ k w₂ z :=
    iteratedFDeriv_add_apply (f := w₁) (g := w₂) (h₁.contDiff.of_le hk).contDiffAt
      (h₂.contDiff.of_le hk).contDiffAt
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (hC₁ z) (hC₂ z))

/-- A smooth field with bounded derivatives is bounded. -/
theorem BoundedSmooth.exists_norm_le {w : Z → F} (hw : BoundedSmooth w) :
    ∃ C : ℝ, ∀ z, ‖w z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hw.bound 0
  exact ⟨C, fun z ↦ by simpa [norm_iteratedFDeriv_zero] using hC z⟩

end BoundedSmooth

section Average

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
variable {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z]

/-- The average of the translates `z ↦ w (z - τ y)` of the field `w`, with respect to `μ`. -/
def average {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure Y) (τ : Y → Z)
    (w : Z → F) (z : Z) : F :=
  ∫ y, w (z - τ y) ∂μ

variable {τ : Y → Z}

omit [NormedSpace ℝ Z] in
/-- A translate of a bounded continuous field, as a function of the shift, is integrable for a
finite measure. -/
theorem integrable_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [IsFiniteMeasure μ] (hτ : Measurable τ) {w : Z → F} (hc : Continuous w) {C : ℝ}
    (hC : ∀ z, ‖w z‖ ≤ C) (z : Z) : Integrable (fun y ↦ w (z - τ y)) μ :=
  Integrable.of_bound
    (hc.comp_aestronglyMeasurable (measurable_const.sub hτ).aestronglyMeasurable) C
    (Eventually.of_forall fun _ ↦ hC _)

omit [NormedSpace ℝ Z] in
/-- A continuous linear map commutes with the average of a bounded continuous field.

Why it matters: linear operations on the values can be taken before or after the average;
`Gaussian.lean` gets `mollify_clm_comp` for the Gaussian average from it.

Proof idea: the translates of a bounded continuous field are integrable for a finite measure
(`integrable_translate`), and a continuous linear map passes through the integral of an integrable
function. -/
theorem average_clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [IsFiniteMeasure μ]
    (hτ : Measurable τ) {w : Z → F} (hc : Continuous w) {C : ℝ} (hC : ∀ z, ‖w z‖ ≤ C)
    (L : F →L[ℝ] G) (z : Z) : average μ τ (fun z ↦ L (w z)) z = L (average μ τ w z) :=
  L.integral_comp_comm (integrable_translate hτ hc hC z)

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The average of a smooth field with bounded derivatives is differentiable, and its
derivative is the average of the derivative. -/
theorem hasFDerivAt_average [IsFiniteMeasure μ] (hτ : Measurable τ) {w : Z → F}
    (hw : BoundedSmooth w) (z : Z) :
    HasFDerivAt (average μ τ w) (average μ τ (fderiv ℝ w) z) z := by
  obtain ⟨C₀, hC₀⟩ := hw.exists_norm_le
  obtain ⟨C₁, hC₁⟩ := hw.fderiv.exists_norm_le
  have hd : Differentiable ℝ w := hw.contDiff.differentiable (by simp)
  have hm : ∀ z' : Z, AEStronglyMeasurable (fun y ↦ z' - τ y) μ := fun z' ↦
    (measurable_const.sub hτ).aestronglyMeasurable
  -- differentiate under the integral sign: the derivative of the integrand is bounded by the
  -- constant `C₁`, which is integrable for a finite measure
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := fun z y ↦ w (z - τ y)) (F' := fun z y ↦ fderiv ℝ w (z - τ y))
    (bound := fun _ ↦ C₁) (s := univ) univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun z' ↦ hw.contDiff.continuous.comp_aestronglyMeasurable (hm z')
  · exact integrable_translate hτ hw.contDiff.continuous hC₀ z
  · exact hw.fderiv.contDiff.continuous.comp_aestronglyMeasurable (hm z)
  · exact Eventually.of_forall fun y z' _ ↦ hC₁ _
  · exact integrable_const _
  -- the derivative of the translate `z ↦ w (z - τ y)` is the derivative of `w` at `z - τ y`
  · refine Eventually.of_forall fun y z' _ ↦ ?_
    have h := (hd (z' - τ y)).hasFDerivAt.comp z' ((hasFDerivAt_id z').sub_const (τ y))
    rw [ContinuousLinearMap.comp_id] at h
    exact h

/-- The derivative of the average is the average of the derivative.

Why it matters: the derivatives of an average are computed from the derivatives of the field;
`Gaussian.lean` gets `fderiv_mollify` for the Gaussian average from it.

Proof idea: differentiate under the integral sign (`hasFDerivAt_average`). The derivative of the
integrand is bounded by a constant, and a constant is integrable for a finite measure. -/
theorem fderiv_average [IsFiniteMeasure μ] (hτ : Measurable τ) {w : Z → F}
    (hw : BoundedSmooth w) : fderiv ℝ (average μ τ w) = average μ τ (fderiv ℝ w) :=
  funext fun z ↦ (hasFDerivAt_average hτ hw z).fderiv

variable [CompleteSpace F]

/-- The average of a smooth field with bounded derivatives is of class `C^n`. -/
private theorem contDiff_average_nat [IsFiniteMeasure μ] (hτ : Measurable τ) (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {w : Z → F},
      BoundedSmooth w → ContDiff ℝ n (average μ τ w) := by
  induction n with
  | zero =>
    intro F _ _ _ w hw
    exact contDiff_zero.2
      (continuous_iff_continuousAt.2 fun z ↦ (hasFDerivAt_average hτ hw z).continuousAt)
  | succ n ih =>
    intro F _ _ _ w hw
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun z ↦ (hasFDerivAt_average hτ hw z).differentiableAt,
      by simp, ?_⟩
    rw [fderiv_average hτ hw]
    exact ih hw.fderiv

/-- The average of a smooth field with bounded derivatives is smooth. -/
theorem contDiff_average [IsFiniteMeasure μ] (hτ : Measurable τ) {w : Z → F}
    (hw : BoundedSmooth w) : ContDiff ℝ ∞ (average μ τ w) :=
  contDiff_infty.2 fun n ↦ contDiff_average_nat hτ n hw

/-- Derivatives of every order commute with the average.

Why it matters: a bound for a derivative of the field gives a bound for the same derivative of the
average (`BoundedSmooth.average`), and the difference of the two can be estimated order by order
(`weighted_norm_iteratedFDeriv_average_sub_le`).

Proof idea: induction on the order `k`, with `fderiv_average` and the induction hypothesis for the
derivative of the field. The derivative of order `k + 1` is the derivative of order `k` of the
first derivative up to a continuous linear equivalence, and this equivalence passes through the
integral. -/
theorem iteratedFDeriv_average [IsFiniteMeasure μ] (hτ : Measurable τ) (k : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {w : Z → F},
      BoundedSmooth w → ∀ z : Z,
        iteratedFDeriv ℝ k (average μ τ w) z = ∫ y, iteratedFDeriv ℝ k w (z - τ y) ∂μ := by
  induction k with
  -- order zero: both sides are the average, read as a multilinear map without arguments
  | zero =>
    intro F _ _ _ w hw z
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, average]
    exact ((continuousMultilinearCurryFin0 ℝ Z F).symm.toLinearIsometry.integral_comp_comm _).symm
  -- order `k + 1`: the derivative of order `k` of the first derivative; use `fderiv_average`, the
  -- induction hypothesis for `fderiv ℝ w`, and move the identification through the integral
  | succ k ih =>
    intro F _ _ _ w hw z
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    have h1 : (fun y ↦ fderiv ℝ (average μ τ w) y) = average μ τ (fderiv ℝ w) :=
      fderiv_average hτ hw
    have hL := ContinuousLinearEquiv.integral_comp_comm (μ := μ) (𝕜 := ℝ)
      (E := Z [×k]→L[ℝ] Z →L[ℝ] F) (F := Z [×(k + 1)]→L[ℝ] F)
      (continuousMultilinearCurryRightEquiv' ℝ k Z F).symm.toContinuousLinearEquiv
      (fun y ↦ iteratedFDeriv ℝ k (fderiv ℝ w) (z - τ y))
    rw [h1, ih hw.fderiv z]
    refine Eq.trans hL.symm (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    rfl

/-- The average of a smooth field with bounded derivatives and values in a complete space, for a
finite measure and a measurable `τ`, is such a field. The statement does not record the bounds.

Why it matters: the average stays in the class for which the rules of this module hold;
`Gaussian.lean` gets `BoundedSmooth.mollify` for the Gaussian average from it.

Proof idea: the derivative of order `k` of the average is the average of the derivative of order
`k` of the field (`iteratedFDeriv_average`), so its norm is at most the bound for the field times
the total mass of `μ`. -/
theorem BoundedSmooth.average [IsFiniteMeasure μ] (hτ : Measurable τ) {w : Z → F}
    (hw : BoundedSmooth w) : BoundedSmooth (average μ τ w) := by
  refine ⟨contDiff_average hτ hw, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := hw.bound k
  refine ⟨C * μ.real univ, fun z ↦ ?_⟩
  rw [iteratedFDeriv_average hτ k hw z]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint : Integrable (fun y ↦ ‖iteratedFDeriv ℝ k w (z - τ y)‖) μ :=
    (integrable_translate hτ (hw.contDiff.continuous_iteratedFDeriv
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)) hC z).norm
  calc ∫ y, ‖iteratedFDeriv ℝ k w (z - τ y)‖ ∂μ ≤ ∫ _, C ∂μ :=
        integral_mono hint (integrable_const _) fun y ↦ hC _
    _ = C * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- **The average is close to the field in every weighted `C^k` norm.** Let `μ` be a probability
measure, `φ` a nonnegative function on `Z` with `φ z ≤ φ (z - v) + ‖v‖`, and `w` a smooth field
with bounded derivatives and values in a complete space that vanishes where `φ > R`, for some
`R ≥ 0`. If `τ` is measurable, the weighted moment below is integrable and `C` bounds the
derivative of order `k + 1` of `w`, then
`(1 + φ z) ^ N * ‖D^k (average μ τ w - w) z‖ ≤ C * ∫ (1 + R + ‖τ y‖) ^ N * ‖τ y‖ ∂μ`.

Why it matters: an average over small translations is close to the field in every weighted norm;
for the Gaussian average of width `ρ` with `|ρ| ≤ 1` the right-hand side is at most a constant
times `|ρ|` (`weighted_mollify_sub_le` in `Gaussian.lean`).

Proof idea: the derivative of order `k` of the difference is the average of the differences
`D^k w (z - τ y) - D^k w z`. By the mean value inequality each difference is at most
`C * ‖τ y‖`. It is zero if `φ > R` at both points; otherwise `φ z ≤ R + ‖τ y‖`, which
bounds the weight. -/
@[answers analytic : lemma]
theorem weighted_norm_iteratedFDeriv_average_sub_le [IsProbabilityMeasure μ] (hτ : Measurable τ)
    {φ : Z → ℝ} (hφ0 : ∀ z, 0 ≤ φ z) (hφ : ∀ z v, φ z ≤ φ (z - v) + ‖v‖) {w : Z → F}
    (hw : BoundedSmooth w) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ z, R < φ z → w z = 0) (N : ℕ)
    (hmom : Integrable (fun y ↦ (1 + R + ‖τ y‖) ^ N * ‖τ y‖) μ) {k : ℕ} {C : ℝ}
    (hC : ∀ z, ‖iteratedFDeriv ℝ (k + 1) w z‖ ≤ C) (z : Z) :
    (1 + φ z) ^ N * ‖iteratedFDeriv ℝ k (fun z ↦ average μ τ w z - w z) z‖ ≤
      C * ∫ y, (1 + R + ‖τ y‖) ^ N * ‖τ y‖ ∂μ := by
  have hk : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  have hcont : Continuous (iteratedFDeriv ℝ k w) := hw.contDiff.continuous_iteratedFDeriv hk
  obtain ⟨Ck, hCk⟩ := hw.bound k
  -- the derivative of order `k` vanishes where `φ > R`
  -- (`φ` is continuous by the hypothesis `hφ`, so the set where `φ > R` is open)
  have hφc : Continuous φ := by
    refine continuous_iff_continuousAt.2 fun a ↦ ?_
    refine Metric.continuousAt_iff.2 fun ε hε ↦ ⟨ε, hε, fun b hb ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 := hφ b (b - a)
    have h2 := hφ a (a - b)
    rw [sub_sub_cancel] at h1 h2
    rw [dist_eq_norm] at hb
    rw [norm_sub_rev] at h2
    constructor <;> linarith
  have hzero : ∀ a, R < φ a → iteratedFDeriv ℝ k w a = 0 := by
    intro a ha
    have hev : w =ᶠ[𝓝 a] fun _ ↦ (0 : F) :=
      (hφc.continuousAt.eventually (lt_mem_nhds ha)).mono fun b hb ↦ hR b hb
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
    simp
  -- pointwise bound for the integrand
  have hpt : ∀ y, (1 + φ z) ^ N * ‖iteratedFDeriv ℝ k w (z - τ y) - iteratedFDeriv ℝ k w z‖ ≤
      C * ((1 + R + ‖τ y‖) ^ N * ‖τ y‖) := by
    intro y
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z)
    -- mean value inequality with the bound `C` for the derivative of order `k + 1`
    have hlip : ‖iteratedFDeriv ℝ k w (z - τ y) - iteratedFDeriv ℝ k w z‖ ≤ C * ‖τ y‖ := by
      have h := (convex_univ (𝕜 := ℝ) (E := Z)).norm_image_sub_le_of_norm_fderiv_le
        (f := iteratedFDeriv ℝ k w) (C := C) (x := z) (y := z - τ y)
        (fun a _ ↦ ((hw.contDiff.differentiable_iteratedFDeriv
          (by exact_mod_cast (WithTop.coe_lt_top _))) a))
        (fun a _ ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hC a) (mem_univ _) (mem_univ _)
      simpa [norm_neg] using h
    -- if `φ > R` at both points the difference is zero; otherwise `φ z ≤ R + ‖τ y‖`
    by_cases hz : R < φ z ∧ R < φ (z - τ y)
    · rw [hzero _ hz.1, hzero _ hz.2, sub_zero, norm_zero, mul_zero]
      have hR1 : 0 ≤ 1 + R + ‖τ y‖ := by linarith [norm_nonneg (τ y)]
      positivity
    · have hle : φ z ≤ R + ‖τ y‖ := by
        rcases not_and_or.1 hz with h | h
        · linarith [not_lt.1 h, norm_nonneg (τ y)]
        · linarith [not_lt.1 h, hφ z (τ y)]
      have hpow : (1 + φ z) ^ N ≤ (1 + R + ‖τ y‖) ^ N :=
        pow_le_pow_left₀ (by linarith [hφ0 z]) (by linarith) N
      calc (1 + φ z) ^ N * ‖iteratedFDeriv ℝ k w (z - τ y) - iteratedFDeriv ℝ k w z‖
          ≤ (1 + R + ‖τ y‖) ^ N * (C * ‖τ y‖) :=
            mul_le_mul hpow hlip (norm_nonneg _) (pow_nonneg (by linarith [hφ0 z]) N)
        _ = C * ((1 + R + ‖τ y‖) ^ N * ‖τ y‖) := by ring
  -- the derivative of the difference is the average of the differences
  have hint : Integrable (fun y ↦ iteratedFDeriv ℝ k w (z - τ y)) μ :=
    integrable_translate hτ hcont hCk z
  have hsub : iteratedFDeriv ℝ k (fun z ↦ average μ τ w z - w z) z =
      ∫ y, (iteratedFDeriv ℝ k w (z - τ y) - iteratedFDeriv ℝ k w z) ∂μ := by
    have h1 : iteratedFDeriv ℝ k (fun z ↦ average μ τ w z - w z) z =
        iteratedFDeriv ℝ k (average μ τ w) z - iteratedFDeriv ℝ k w z :=
      iteratedFDeriv_sub_apply (f := average μ τ w) (g := w)
        ((contDiff_average hτ hw).of_le hk).contDiffAt (hw.contDiff.of_le hk).contDiffAt
    rw [h1, iteratedFDeriv_average hτ k hw z, integral_sub hint (integrable_const _),
      integral_const, probReal_univ, one_smul]
  -- integrate the pointwise bound
  rw [hsub]
  have hint2 : Integrable (fun y ↦ iteratedFDeriv ℝ k w (z - τ y) - iteratedFDeriv ℝ k w z) μ :=
    hint.sub (integrable_const _)
  calc (1 + φ z) ^ N * ‖∫ y, (iteratedFDeriv ℝ k w (z - τ y) - iteratedFDeriv ℝ k w z) ∂μ‖
      ≤ (1 + φ z) ^ N *
          ∫ y, ‖iteratedFDeriv ℝ k w (z - τ y) - iteratedFDeriv ℝ k w z‖ ∂μ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
          (pow_nonneg (by linarith [hφ0 z]) N)
    _ = ∫ y, (1 + φ z) ^ N * ‖iteratedFDeriv ℝ k w (z - τ y) - iteratedFDeriv ℝ k w z‖ ∂μ :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ y, C * ((1 + R + ‖τ y‖) ^ N * ‖τ y‖) ∂μ :=
        integral_mono (hint2.norm.const_mul _) (hmom.const_mul _) hpt
    _ = C * ∫ y, (1 + R + ‖τ y‖) ^ N * ‖τ y‖ ∂μ := integral_const_mul _ _

end Average

end NavierStokes.AnalyticForce
