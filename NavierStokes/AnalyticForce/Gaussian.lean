/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import NavierStokes.AnalyticForce.Average
import NavierStokes.ProblemStatement

/-!
# The Gaussian average in space

## Motivation

How much does a Gaussian average in space of small width `ρ` change a smooth field, in every
derivative and with every weight `(1 + ‖x‖) ^ N`? The results that use this file answer question
`analytic` (Hou's third question, "Could this blowup be built with a real-analytic force?",
thought experiment `analytic-force`). The companion of a flow of Theorem 1.1
(`NavierStokes.AnalyticForce.Companion`) replaces velocity and pressure, on slabs of time, by
Gaussian averages in space of small width. This file defines the average and bounds the change
by a constant times `|ρ|`.

## The idea

The Gaussian average of width `ρ` of a field `w` on space-time is the field
`(t, x) ↦ ∫ w (t, x - ρ y) dγ(y)`, where `γ` is the probability measure on space with density
proportional to `exp (-‖y‖²)`. Time is not averaged. In Lean the average is `mollify ρ w` and
the measure is `gaussian`. This file specializes
`NavierStokes.AnalyticForce.average` to it: for a field that is smooth with bounded derivatives the
Gaussian average is such a field and its derivative is the Gaussian average of the derivative; for
`|ρ| ≤ 1`, `R ≥ 0` and such a field that vanishes for `‖x‖ > R` the average differs from the field
by at most `|ρ|` times a constant, in every derivative and with every weight `(1 + ‖x‖) ^ N`. The
first and the last statement ask that the values of the field lie in a complete space.

The factor `|ρ|` comes from the size of the shift. The general estimate for averages bounds the
difference by a bound for the next derivative times a weighted moment of the shift. Here the
shift is `ρ y`, of norm `|ρ| ‖y‖`, so for `|ρ| ≤ 1` its weighted moment is at most `|ρ|` times
`moment N R`, a moment of the Gaussian measure. For `R ≥ 0` the integrand of this moment is
integrable: the weight `(1 + R + ‖y‖) ^ N * ‖y‖` times `exp (-‖y‖²)` is at most a constant times
the integrable function `exp (-‖y‖² / 2)`.

## Main results

* **definition** `NavierStokes.AnalyticForce.gaussian`: the Gaussian probability measure on
  space, with density proportional to `exp (-‖y‖²)`.
* **definition** `NavierStokes.AnalyticForce.mollify ρ w`: the Gaussian average in space of
  width `ρ` of a field `w` on space-time.
* **definition** `NavierStokes.AnalyticForce.moment N R`: the moment
  `∫ (1 + R + ‖y‖) ^ N * ‖y‖ ∂gaussian`.
* **general lemma** `NavierStokes.AnalyticForce.integral_gaussian_eq_smul`: integrals against
  `gaussian` are Lebesgue integrals with the weight `exp (-‖y‖²)`, divided by the total mass.
* **general lemma** `NavierStokes.AnalyticForce.BoundedSmooth.mollify`, `fderiv_mollify`: for every
  real `ρ`, the average of a smooth field with bounded derivatives is such a field, and its
  derivative is the average of the derivative (`BoundedSmooth.mollify` asks values in a complete
  space).
* **general lemma** `NavierStokes.AnalyticForce.weighted_mollify_sub_le`:
  `(1 + ‖x‖) ^ N * ‖D^k (mollify ρ w - w) (t, x)‖ ≤ |ρ| * (C * moment N R)` for `|ρ| ≤ 1`,
  `R ≥ 0`, a field `w` with `BoundedSmooth` and values in a complete space that vanishes for
  `‖x‖ > R`, and a bound `C` for its derivative of order `k + 1`.

## Relations

* Uses, of this folder: the average of translates `average` and the class `BoundedSmooth` of
  `NavierStokes.AnalyticForce.Average`. `mollify ρ` is `average gaussian (shift ρ)`, and
  `BoundedSmooth.mollify`, `fderiv_mollify`, `mollify_clm_comp` and `weighted_mollify_sub_le` are
  the cases of `BoundedSmooth.average`, `fderiv_average`, `average_clm_comp` and
  `weighted_norm_iteratedFDeriv_average_sub_le` for the measure `gaussian` and the shifts
  `(0, ρ y)`. In the last one the size function is `‖x‖`, and the weighted moment of the shift
  is replaced by `|ρ| * moment N R`, which shows the dependence on `ρ`.
* Uses, of the older library: the types `Space` and `SpaceTime` of
  `NavierStokes.ProblemStatement`.
* Uses, of Mathlib: `GaussianFourier.integrable_cexp_neg_mul_sq_norm_add` for the integrability
  of `exp (-(b ‖y‖²))`, and `Real.pow_div_factorial_le_exp` for the moments.
* Used by, in this folder: `NavierStokes.AnalyticForce.Small` (`Small.mollify_sub` restates
  `weighted_mollify_sub_le` for fields with compact support);
  `NavierStokes.AnalyticForce.Companion` (`mollify` in the corrections `piece`; `fderiv_mollify`,
  `mollify_clm_comp` and `mollify_zero` for the divergence);
  `NavierStokes.AnalyticForce.Analytic` and `NavierStokes.AnalyticForce.UniformAnalytic`
  (`mollify_eq_integral`).

## What stays open

* Analyticity of the average is not proved in this file. It is `analyticOnNhd_mollify` of
  `NavierStokes.AnalyticForce.Analytic`, for widths `ρ ≠ 0` and time slices that are continuous
  with compact support.
* The estimate `weighted_mollify_sub_le` is for `|ρ| ≤ 1` and for fields that vanish for
  `‖x‖ > R`. This file has no estimate for other widths or for fields without this support.
* The constant `C * moment N R` is not evaluated. `moment N R` is defined as an integral and no
  value is computed for it; `C` is any bound for the derivative of order `k + 1`.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

namespace NavierStokes.AnalyticForce

open NavierStokes.ProblemStatement (Space SpaceTime)

/-! ## The Gaussian measure -/

/-- The function `exp (-(b ‖y‖²))` is integrable on space, for `b > 0`. -/
theorem integrable_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : Space ↦ Real.exp (-(b * ‖y‖ ^ 2))) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  refine h.congr (Eventually.of_forall fun y ↦ ?_)
  simp only [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg]

/-- The density `exp (-‖y‖²)` is measurable. -/
private theorem measurable_density :
    Measurable fun y : Space ↦ ENNReal.ofReal (Real.exp (-‖y‖ ^ 2)) := by
  fun_prop

/-- The measure on space with the density `exp (-‖y‖²)`. -/
def gaussMass : Measure Space :=
  volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-‖y‖ ^ 2))

/-- The measure with density `exp (-‖y‖²)` is finite. -/
instance : IsFiniteMeasure gaussMass := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  have h := (integrable_exp_neg_mul_norm_sq (b := 1) one_pos).hasFiniteIntegral
  simpa using h

/-- The measure with density `exp (-‖y‖²)` is not zero. -/
instance : NeZero gaussMass := by
  refine ⟨fun h ↦ ?_⟩
  rw [gaussMass, withDensity_eq_zero_iff measurable_density.aemeasurable] at h
  have h2 : ∀ᵐ _ : Space, False := h.mono fun y hy ↦ by
    have hpos : 0 < ENNReal.ofReal (Real.exp (-‖y‖ ^ 2)) := ENNReal.ofReal_pos.2 (Real.exp_pos _)
    exact hpos.ne' hy
  rw [eventually_false_iff_eq_bot, ae_eq_bot] at h2
  exact NeZero.ne (volume : Measure Space) h2

/-- The Gaussian probability measure on space, with density proportional to `exp (-‖y‖²)`. -/
def gaussian : Measure Space := (gaussMass univ)⁻¹ • gaussMass

/-- The normalized measure `gaussian` is a probability measure. -/
instance : IsProbabilityMeasure gaussian := by
  unfold gaussian
  infer_instance

/-- An integral against the Gaussian measure is the Lebesgue integral with the weight
`exp (-‖y‖²)`, divided by the total mass of the weight.

Why it matters: through `mollify_eq_integral` the Gaussian average is a Lebesgue integral with
an explicit weight, the form in which `NavierStokes.AnalyticForce.Analytic` proves that it is
analytic in space.

Proof idea: `gaussian` is the measure with the density `exp (-‖y‖²)` divided by its total mass,
and an integral against a measure with a density is the integral of the density times the
function. -/
theorem integral_gaussian_eq_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : Space → F) :
    ∫ y, φ y ∂gaussian = (gaussMass.real univ)⁻¹ • ∫ y, Real.exp (-‖y‖ ^ 2) • φ y := by
  rw [gaussian, integral_smul_measure, gaussMass,
    integral_withDensity_eq_integral_toReal_smul measurable_density
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_inv, Measure.real, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The polynomial moments of the Gaussian measure are finite. -/
theorem integrable_moment (N : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun y : Space ↦ (1 + R + ‖y‖) ^ N * ‖y‖) gaussian := by
  -- for Lebesgue measure: the integrand times the density `exp (-‖y‖²)` is integrable
  have hvol : Integrable (fun y : Space ↦ (1 + R + ‖y‖) ^ N * ‖y‖ * Real.exp (-‖y‖ ^ 2)) := by
    -- the dominating function: a constant times `exp (-‖y‖² / 2)`
    have hdom := (integrable_exp_neg_mul_norm_sq (b := 1 / 2) (by norm_num)).const_mul
      (((N + 1).factorial : ℝ) * Real.exp (R + 3 / 2))
    refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    have hs : 0 ≤ ‖y‖ := norm_nonneg y
    have ha : 0 ≤ 1 + R + ‖y‖ := by linarith
    -- the integrand is at most a power, and a power is at most a factorial times `exp`
    have h1 : (1 + R + ‖y‖) ^ N * ‖y‖ ≤ (1 + R + ‖y‖) ^ (N + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg ha N)
    have h2 : (1 + R + ‖y‖) ^ (N + 1) ≤ ((N + 1).factorial : ℝ) * Real.exp (1 + R + ‖y‖) := by
      have h := Real.pow_div_factorial_le_exp _ ha (N + 1)
      rwa [div_le_iff₀ (by positivity), mul_comm] at h
    -- half of the Gaussian exponent absorbs `exp (1 + R + ‖y‖)`
    have h3 : Real.exp (1 + R + ‖y‖) * Real.exp (-‖y‖ ^ 2) ≤
        Real.exp (R + 3 / 2) * Real.exp (-(1 / 2 * ‖y‖ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (‖y‖ - 1)])
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + R + ‖y‖) ^ N * ‖y‖ * Real.exp (-‖y‖ ^ 2)
        ≤ ((N + 1).factorial : ℝ) * Real.exp (1 + R + ‖y‖) * Real.exp (-‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = ((N + 1).factorial : ℝ) * (Real.exp (1 + R + ‖y‖) * Real.exp (-‖y‖ ^ 2)) := by ring
      _ ≤ ((N + 1).factorial : ℝ) * (Real.exp (R + 3 / 2) * Real.exp (-(1 / 2 * ‖y‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((N + 1).factorial : ℝ) * Real.exp (R + 3 / 2) * Real.exp (-(1 / 2 * ‖y‖ ^ 2)) := by ring
  -- so the integrand is integrable for the measure with the density, and for `gaussian`
  have h1 : Integrable (fun y : Space ↦ (1 + R + ‖y‖) ^ N * ‖y‖) gaussMass := by
    rw [gaussMass, integrable_withDensity_iff measurable_density
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le] using hvol
  exact h1.smul_measure (by simp [NeZero.ne])

/-- The moment `∫ (1 + R + ‖y‖) ^ N * ‖y‖` of the Gaussian measure. -/
def moment (N : ℕ) (R : ℝ) : ℝ := ∫ y, (1 + R + ‖y‖) ^ N * ‖y‖ ∂gaussian

/-! ## The average -/

/-- The shift of space-time by the vector `ρ y` of space. -/
def shift (ρ : ℝ) (y : Space) : SpaceTime := (0, ρ • y)

/-- The shift is measurable. -/
theorem measurable_shift (ρ : ℝ) : Measurable (shift ρ) := by
  unfold shift
  fun_prop

/-- The shift by `ρ y` has norm `|ρ| ‖y‖`. -/
theorem norm_shift (ρ : ℝ) (y : Space) : ‖shift ρ y‖ = |ρ| * ‖y‖ := by
  simp [shift, Prod.norm_mk, norm_smul, mul_nonneg]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Gaussian average in space of width `ρ` of a field on space-time. -/
def mollify (ρ : ℝ) (w : SpaceTime → F) : SpaceTime → F := average gaussian (shift ρ) w

/-- The Gaussian average at a point. -/
theorem mollify_apply (ρ : ℝ) (w : SpaceTime → F) (t : ℝ) (x : Space) :
    mollify ρ w (t, x) = ∫ y, w (t, x - ρ • y) ∂gaussian := by
  simp [mollify, average, shift]

/-- The Gaussian average as a Lebesgue integral with the weight `exp (-‖y‖²)`. -/
theorem mollify_eq_integral (ρ : ℝ) (w : SpaceTime → F) (t : ℝ) (x : Space) :
    mollify ρ w (t, x) =
      (gaussMass.real univ)⁻¹ • ∫ y, Real.exp (-‖y‖ ^ 2) • w (t, x - ρ • y) := by
  rw [mollify_apply, integral_gaussian_eq_smul]

/-- The Gaussian average of a `BoundedSmooth` field with values in a complete space is such a field.

Why it matters: the corrections of the companion are built from differences `mollify ρ w - w`,
and their smoothness comes from here (`Small.mollify_sub`).

Proof idea: the case of `BoundedSmooth.average` for the measure `gaussian` and the shifts
`(0, ρ y)`. -/
theorem BoundedSmooth.mollify [CompleteSpace F] {w : SpaceTime → F} (hw : BoundedSmooth w)
    (ρ : ℝ) : BoundedSmooth (mollify ρ w) :=
  hw.average (measurable_shift ρ)

/-- The derivative of the Gaussian average is the Gaussian average of the derivative.

Why it matters: with `mollify_clm_comp`, a linear condition on the derivative of a field passes
to its average; `SlabField.divJet_piece` of `NavierStokes.AnalyticForce.Companion` uses this for
the divergence.

Proof idea: the case of `fderiv_average` for the measure `gaussian` and the shifts
`(0, ρ y)`. -/
theorem fderiv_mollify {w : SpaceTime → F} (hw : BoundedSmooth w) (ρ : ℝ) :
    fderiv ℝ (mollify ρ w) = mollify ρ (fderiv ℝ w) :=
  fderiv_average (measurable_shift ρ) hw

/-- A continuous linear map commutes with the Gaussian average of a bounded continuous
field. -/
theorem mollify_clm_comp {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace F]
    [CompleteSpace G] {w : SpaceTime → F} (hc : Continuous w) {C : ℝ} (hC : ∀ z, ‖w z‖ ≤ C)
    (L : F →L[ℝ] G) (ρ : ℝ) (z : SpaceTime) :
    mollify ρ (fun z ↦ L (w z)) z = L (mollify ρ w z) :=
  average_clm_comp (measurable_shift ρ) hc hC L z

/-- The Gaussian average of the zero field is zero. -/
theorem mollify_zero (ρ : ℝ) (z : SpaceTime) : mollify ρ (fun _ ↦ (0 : F)) z = 0 := by
  simp [mollify, average]

/-- **The Gaussian average is close to the field in every weighted `C^k` norm.** For `|ρ| ≤ 1`,
`R ≥ 0`, a field `w` with `BoundedSmooth` (smooth with bounded derivatives) and values in a complete
real normed space that vanishes for `‖x‖ > R`, and a bound `C` for its derivative of order `k + 1`:
`(1 + ‖x‖) ^ N * ‖D^k (mollify ρ w - w) (t, x)‖ ≤ |ρ| * (C * moment N R)`.

Why it matters: this is the estimate that makes the corrections of the companion small when
the widths are small (`Small.mollify_sub`).

Proof idea: `weighted_norm_iteratedFDeriv_average_sub_le` with the size function `‖x‖` bounds
the left side by `C` times the weighted moment of the shift. The shift `ρ y` has norm
`|ρ| ‖y‖`, so for `|ρ| ≤ 1` this moment is at most `|ρ| * moment N R`. -/
theorem weighted_mollify_sub_le [CompleteSpace F] {w : SpaceTime → F} (hw : BoundedSmooth w)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ z : SpaceTime, R < ‖z.2‖ → w z = 0) (N : ℕ) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) {k : ℕ} {C : ℝ} (hC : ∀ z, ‖iteratedFDeriv ℝ (k + 1) w z‖ ≤ C)
    (z : SpaceTime) :
    (1 + ‖z.2‖) ^ N * ‖iteratedFDeriv ℝ k (fun z ↦ mollify ρ w z - w z) z‖ ≤
      |ρ| * (C * moment N R) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z)
  -- pointwise, for `|ρ| ≤ 1`: the weight of the shift is at most `|ρ|` times that of `y`
  have hpt : ∀ y : Space, (1 + R + ‖shift ρ y‖) ^ N * ‖shift ρ y‖ ≤
      |ρ| * ((1 + R + ‖y‖) ^ N * ‖y‖) := by
    intro y
    rw [norm_shift]
    have hs : 0 ≤ ‖y‖ := norm_nonneg y
    have h1 : |ρ| * ‖y‖ ≤ ‖y‖ := by nlinarith [abs_nonneg ρ]
    have h2 : (1 + R + |ρ| * ‖y‖) ^ N ≤ (1 + R + ‖y‖) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith) N
    calc (1 + R + |ρ| * ‖y‖) ^ N * (|ρ| * ‖y‖)
        ≤ (1 + R + ‖y‖) ^ N * (|ρ| * ‖y‖) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = |ρ| * ((1 + R + ‖y‖) ^ N * ‖y‖) := by ring
  -- so the weighted moment of the shift is integrable
  have hmom : Integrable (fun y ↦ (1 + R + ‖shift ρ y‖) ^ N * ‖shift ρ y‖) gaussian := by
    refine ((integrable_moment N hR0).const_mul |ρ|).mono'
      (by unfold shift; fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt y
  -- the general estimate for averages, with the size function `‖x‖`
  have h := weighted_norm_iteratedFDeriv_average_sub_le (μ := gaussian) (measurable_shift ρ)
    (φ := fun z : SpaceTime ↦ ‖z.2‖) (fun z ↦ norm_nonneg _)
    (fun z v ↦ by
      have h1 : ‖z.2‖ ≤ ‖(z - v).2‖ + ‖v.2‖ := by
        simpa using norm_add_le ((z - v).2) (v.2)
      exact h1.trans (by gcongr; exact le_max_right _ _))
    hw hR0 hR N hmom hC z
  refine h.trans ?_
  -- the weighted moment of the shift is at most `|ρ| * moment N R`
  have hint : ∫ y, (1 + R + ‖shift ρ y‖) ^ N * ‖shift ρ y‖ ∂gaussian ≤ |ρ| * moment N R := by
    rw [moment, ← integral_const_mul]
    exact integral_mono hmom ((integrable_moment N hR0).const_mul |ρ|) hpt
  calc C * ∫ y, (1 + R + ‖shift ρ y‖) ^ N * ‖shift ρ y‖ ∂gaussian
      ≤ C * (|ρ| * moment N R) := mul_le_mul_of_nonneg_left hint hC0
    _ = |ρ| * (C * moment N R) := by ring

end NavierStokes.AnalyticForce
