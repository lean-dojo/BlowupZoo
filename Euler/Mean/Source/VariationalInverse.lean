/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Boundary.Regularity.Localization
public import Euler.Mean.Localization.ScaledCutoff
public import Euler.Mean.Variational.Inverse
public import Euler.Analysis.Pressure.Representatives.Lifted

/-!
# The variational mean inverse for the source coefficients

In the variational form (3.21) for the source data of §3.2, the boundary operator is
`A = curl χ N χ curl` from (3.20), and its lower bound is proved from the quadratic-form assumptions
(3.11) together with the local mass estimate (3.23); it is not an input. The inner and outer lower
bounds of the coefficient are glued across the core, and a smallness condition on `T` makes the form
coercive. The resulting operator `sourceMeanSolver` returns the mean derivatives of Lemma 3.2.

## Main definitions

* `effectiveNegativeBound`: the negative part `Be + C₂ Bc r³` of the source form.
* `sourceMeanSolver`: the Lax-Milgram inverse of (3.21) for the source coefficients.

## Main results

* `scaled_mean_boundary_lower_bound`: the boundary lower bound on the core `{|ℓ x| < r}`.
* `smallness_effectiveNegativeBound`: the smallness condition in terms of `effectiveNegativeBound`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2 and Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1).
  Sections 1.1, 1.2, 7.4, 8.3, 8.4 and 13.1.
-/

public section

section

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerMeanSolenoidal Euler.LiftedPressure
open scoped NNReal

/-- If `M ≥ -Be` off `s` and `M ≥ -Bc` on `s`, then `⟪M z, z⟫ ≥ -Be ‖z‖² - Bc ∫_s |z|²`. -/
private theorem localized_coefficient_lower (M : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3)
    (hM : AEStronglyMeasurable M volume) (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C)
    (s : Set ℝ^3) (hs : MeasurableSet s) (Be Bc : ℝ) (hBe : 0 ≤ Be)
    (hext : ∀ x, x ∉ s → ∀ v : ℝ^3, -Be * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (hcore : ∀ x, x ∈ s → ∀ v : ℝ^3, -Bc * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (z : L2) :
    -Be * ‖z‖^2 - Bc * localL2Energy s z ≤
      ⟪coefficientOperator M hM C hC z, z⟫_ℝ := by
  have hi := integrable_norm_sq_L2 z
  have his := hi.indicator hs
  have hieq : (∫ x, -Be * ‖z x‖^2 - Bc * s.indicator (fun y ↦ ‖z y‖^2) x) =
      -Be * ‖z‖^2 - Bc * localL2Energy s z := by
    rw [integral_sub (hi.const_mul (-Be)) (his.const_mul Bc), integral_const_mul,
      integral_const_mul, integral_indicator hs, integral_norm_sq_L2]
    rfl
  rw [← hieq, MeasureTheory.L2.inner_def]
  apply integral_mono_ae ((hi.const_mul (-Be)).sub (his.const_mul Bc))
    (MeasureTheory.L2.integrable_inner (coefficientOperator M hM C hC z) z)
  filter_upwards [coefficientOperator_ae M hM C hC z] with x hx
  change -Be * ‖z x‖^2 - Bc * s.indicator (fun y ↦ ‖z y‖^2) x ≤
    ⟪(coefficientOperator M hM C hC z) x, z x⟫_ℝ
  rw [hx]
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs]
    have H := hcore x hxs (z x)
    nlinarith only [H, mul_nonneg hBe (sq_nonneg ‖z x‖)]
  · rw [Set.indicator_of_notMem hxs, mul_zero, sub_zero]
    exact hext x hxs (z x)

end EulerMeanHarmonic

end

end

section

/-! ## The boundary lower bound -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerMeanSolenoidal EulerMeanBoundary Euler.LiftedPressure
open scoped NNReal

/-- The localized boundary operator compensates for the core's negative gradient. -/
theorem mean_boundary_lower_bound (χ : Cutoff) (R : ℝ) (hR : 0 < R)
    (hχ : ∀ x ∈ Metric.ball (0 : ℝ^3) R, χ.field x = 1)
    (M : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) (hM : AEStronglyMeasurable M volume)
    (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C)
    (Be Bc L r : ℝ) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
    (hL : boundaryLocalizationC1 * Bc ≤ L) (hr : 0 ≤ r) (hrquarter : r ≤ 1 / 4)
    (hext : ∀ x, x ∉ Metric.ball (0 : ℝ^3) (R * r) →
      ∀ v : ℝ^3, -Be * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (hcore : ∀ x, x ∈ Metric.ball (0 : ℝ^3) (R*r) →
      ∀ v : ℝ^3, -Bc * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (z : L2) (hz : z ∈ solenoidalSpace) :
    -(Be + boundaryLocalizationC2 * Bc * r^3) * ‖z‖^2 ≤
      ⟪coefficientOperator M hM C hC z, z⟫_ℝ + L * ⟪boundaryOperator χ z, z⟫_ℝ := by
  have hcoeff := localized_coefficient_lower M hM C hC
    (Metric.ball (0 : ℝ^3) (R*r)) Metric.isOpen_ball.measurableSet Be Bc hBe hext hcore z
  have hloc := mul_le_mul_of_nonneg_left
    (localL2Energy_ball_le_form χ R hR z hz hχ r hr hrquarter) hBc
  have hcomp := mul_le_mul_of_nonneg_right hL (boundaryOperator_positive χ z)
  nlinarith only [hcoeff, hloc, hcomp]

/-- `mean_boundary_lower_bound` for the scaled cutoff and the core `{|ℓ x| < r}` of (3.23). -/
theorem scaled_mean_boundary_lower_bound (ℓ : ℝ) (hℓ : 0 < ℓ)
    (M : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) (hM : AEStronglyMeasurable M volume)
    (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C)
    (Be Bc L r : ℝ) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
    (hL : boundaryLocalizationC1 * Bc ≤ L) (hr : 0 ≤ r) (hrquarter : r ≤ 1 / 4)
    (hext : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v : ℝ^3, -Be * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (hcore : ∀ x, ‖ℓ • x‖ < r → ∀ v : ℝ^3, -Bc * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (z : L2) (hz : z ∈ solenoidalSpace) :
    -(Be + boundaryLocalizationC2 * Bc * r^3) * ‖z‖^2 ≤
      ⟪coefficientOperator M hM C hC z, z⟫_ℝ +
        L * ⟪boundaryOperator (scaledCutoff ℓ hℓ) z, z⟫_ℝ := by
  apply mean_boundary_lower_bound (scaledCutoff ℓ hℓ) ℓ⁻¹ (inv_pos.mpr hℓ)
    (scaledCutoff_one_on_ball ℓ hℓ) M hM C hC Be Bc L r hBe hBc hL hr hrquarter
    ?_ ?_ z hz
  · intro x hx
    apply hext x
    rw [← physical_ball_eq ℓ r hℓ] at hx
    exact le_of_not_gt hx
  · intro x hx
    apply hcore x
    rw [← physical_ball_eq ℓ r hℓ] at hx
    exact hx

end EulerMeanHarmonic

end

end

section

/-!
## The mean inverse with the nonlocal boundary operator

The boundary lower bound is proved from the quadratic-form assumptions (3.11).
-/

noncomputable section

namespace Euler.MeanSourceInverse

open MeasureTheory Set InnerProductSpace EulerMeanSolenoidal EulerMeanHarmonic EulerMeanBoundary
  Euler.LiftedPressure Euler.TimeLp Euler.MeanVariationalInverse
open scoped NNReal

/-- The negative part `Be + C₂ Bc r³` of the source form, where `C₂` is the boundary
localization constant. -/
@[expose] def effectiveNegativeBound (Be Bc r : ℝ) : ℝ :=
  Be + boundaryLocalizationC2 * Bc * r^3

/-- The effective negative bound is nonnegative when `Be`, `Bc` and `r` are. -/
theorem effectiveNegativeBound_nonneg (Be Bc r : ℝ)
    (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc) (hr : 0 ≤ r) :
    0 ≤ effectiveNegativeBound Be Bc r := by
  unfold effectiveNegativeBound
  have hc := boundaryLocalizationC2_nonneg
  positivity

/-- The smallness hypothesis on `T` restated with `effectiveNegativeBound`: `K T²/2 + (Be + C₂
Bc r³) T ≤ 1/2`. -/
theorem smallness_effectiveNegativeBound (T K Be Bc r : ℝ)
    (hsmall : K * (T ^ 2 / 2) + Be * T + boundaryLocalizationC2 * Bc * r ^ 3 * T ≤ 1 / 2) :
    K*(T^2/2) + effectiveNegativeBound Be Bc r * T ≤ 1/2 := by cas

variable (T : ℝ) (hT : 0 ≤ T) (ℓ : ℝ) (hℓ : 0 < ℓ)
  (M : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) (hM : AEStronglyMeasurable M volume)
  (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C)
  (Be Bc L r : ℝ) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
  (hL : boundaryLocalizationC1 * Bc ≤ L) (hr : 0 ≤ r) (hrquarter : r ≤ 1 / 4)
  (hext : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v : ℝ^3, -Be * ‖v‖ ^ 2 ≤ ⟪M x v, v⟫_ℝ)
  (hcore : ∀ x, ‖ℓ • x‖ < r → ∀ v : ℝ^3, -Bc * ‖v‖ ^ 2 ≤ ⟪M x v, v⟫_ℝ)
  (FInv H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (K : ℝ) (hK : 0 ≤ K)
  (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
  (hH : ∀ t z, ⟪H t z, z⟫_ℝ ≤ K * ‖z‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) + Be * T + boundaryLocalizationC2 * Bc * r ^ 3 * T ≤ 1 / 2)

/-- The Lax-Milgram inverse of the mean form (3.21) for the source coefficients. -/
@[expose] def sourceMeanSolver : TimeLp T L2 →L[ℝ] meanDerivatives T hT FInv :=
  meanSolver T hT FInv H (coefficientOperator M hM C hC)
    (boundaryOperator (scaledCutoff ℓ hℓ)) L K (effectiveNegativeBound Be Bc r)
    hK (effectiveNegativeBound_nonneg Be Bc r hBe hBc hr) hF0 hH
    (scaled_mean_boundary_lower_bound ℓ hℓ M hM C hC Be Bc L r hBe hBc hL hr hrquarter hext hcore)
    (smallness_effectiveNegativeBound T K Be Bc r hsmall)

end Euler.MeanSourceInverse

end

end
