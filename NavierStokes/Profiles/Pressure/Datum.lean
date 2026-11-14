/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The pressure datum from a nonnegative weighted schedule

The axis pressure datum (4.31) of Lemma 4.8(i) in the paper, written in the clock variable `y` as
`pressure g a η = -(1/2) ∫ g(y) (1 + η²)^(-2 a(y)) dy` for a nonnegative integrable weight `g` and a
measurable exponent `0 ≤ a ≤ A`. It has the properties Lemma 4.8(i) states: the datum extends
holomorphically to the strip `|Im z| < 1/2` (`complexPressure_analytic`), so it is smooth
(`pressure_contDiff`); `η Π₀'(η) > 0` for `η ≠ 0` when `∫ g(y) a(y) dy > 0` (`deriv_pressure_pos`,
`deriv_pressure_neg`); and `Π₀ ≤ -(5/2) P² f²` with `f = (1 + η²)⁻¹` when the prefix `y ≤ 0` has
weight `P² exp (y / 5)` and exponent one (`pressure_le_of_ideal_prefix`).

## Main definitions

* `kernel`, `pressure`: the kernel `(1 + η²)^(-2a)` and the pressure datum.
* `Admissible`: the hypotheses on the weight and the exponent.
* `complexKernel`, `complexPressure`: their holomorphic extensions to `strip`.

## Main results

* `complexPressure_analytic`, `pressure_contDiff`: holomorphy and smoothness.
* `deriv_pressure`: the derivative `2η/(1 + η²) ∫ g a kernel`.
* `deriv_pressure_pos`, `deriv_pressure_neg`: the sign of the derivative.
* `pressure_le_of_ideal_prefix`: the upper bound from the ideal prefix.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemmas 4.8(i) and A.5: the pressure datum (A.21), its analyticity, the sign of `Π₀'` and the
  bound (A.22).
-/

public section

noncomputable section

namespace NavierStokes.PressureDatum

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

/-- Real form of `(1 + η²)^(-2a)`. -/
@[expose] def kernel (a η : ℝ) : ℝ := Real.exp (-2 * a * Real.log (1 + η ^ 2))

/-- The pressure datum `-(1/2) ∫ g(y) (1 + η²)^(-2 a(y)) dy`. -/
@[expose] def pressure (g a : ℝ → ℝ) (η : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ y, g y * kernel (a y) η

/-- Sufficient hypotheses on the fixed clock data. No pressure derivatives occur here. -/
structure Admissible (g a : ℝ → ℝ) (A : ℝ) : Prop where
  /-- The upper exponent bound is nonnegative. -/
  cap_nonneg : 0 ≤ A
  /-- The pressure weight is integrable on the real line. -/
  integrable : Integrable g
  /-- The pressure weight is pointwise nonnegative. -/
  nonneg : ∀ y, 0 ≤ g y
  /-- The exponent function is measurable. -/
  measurable : Measurable a
  /-- The exponent function is pointwise nonnegative. -/
  exponent_nonneg : ∀ y, 0 ≤ a y
  /-- The exponent function is bounded above by the common cap. -/
  exponent_le : ∀ y, a y ≤ A

/-- `kernel a η = (1 + η²) ^ (-2a)`. -/
private theorem kernel_eq_rpow (a η : ℝ) : kernel a η = (1 + η ^ 2) ^ (-2 * a) := by
  rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + η ^ 2)]
  simp [kernel, mul_comm]

/-- The kernel is positive. -/
theorem kernel_pos (a η : ℝ) : 0 < kernel a η := Real.exp_pos _

/-- For `a ≥ 0` the kernel is at most one. -/
theorem kernel_le_one {a : ℝ} (ha : 0 ≤ a) (η : ℝ) : kernel a η ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hl : 0 ≤ Real.log (1 + η ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg η])
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hl

/-- The kernel decreases in the exponent. -/
theorem kernel_antitone {a b : ℝ} (hab : a ≤ b) (η : ℝ) :
    kernel b η ≤ kernel a η := by
  apply Real.exp_le_exp.mpr
  have hl : 0 ≤ Real.log (1 + η ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg η])
  exact mul_le_mul_of_nonneg_right (by linarith) hl

/-- The kernel is measurable in the clock variable. -/
private theorem kernel_measurable {a : ℝ → ℝ} (ha : Measurable a) (η : ℝ) :
    Measurable (fun y ↦ kernel (a y) η) := by
  exact (Real.continuous_exp.measurable.comp
    ((measurable_const.mul ha).mul_const (Real.log (1 + η ^ 2))))

/-- The weighted kernel is integrable. -/
theorem integrable_kernel {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) (η : ℝ) : Integrable (fun y ↦ g y * kernel (a y) η) := by
  apply h.integrable.mono'
    (h.integrable.aestronglyMeasurable.mul (kernel_measurable h.measurable η).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y ↦ by
    change ‖g y * kernel (a y) η‖ ≤ g y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.nonneg y) (kernel_pos _ _).le)]
    exact mul_le_of_le_one_right (h.nonneg y) (kernel_le_one (h.exponent_nonneg y) η)

/-- Upper bound by the total mass times the kernel at the exponent cap. -/
private theorem pressure_le_mass {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) (η : ℝ) :
    pressure g a η ≤ -(1 / 2 : ℝ) * kernel A η * ∫ y, g y := by
  have hm : (∫ y, g y * kernel A η) ≤ ∫ y, g y * kernel (a y) η :=
    integral_mono (h.integrable.mul_const _) (integrable_kernel h η)
      (fun y ↦ mul_le_mul_of_nonneg_left (kernel_antitone (h.exponent_le y) η) (h.nonneg y))
  rw [integral_mul_const] at hm
  dsimp [pressure]
  nlinarith

/-- A strip containing the complete real axis and therefore `[-1,1]`. -/
def strip : Set ℂ := {z | |z.im| < (1 / 2 : ℝ)}

/-- The strip is open. -/
theorem strip_open : IsOpen strip :=
  isOpen_lt (Complex.continuous_im.abs) continuous_const

/-- Real points lie in the strip. -/
@[simp] theorem real_mem_strip (η : ℝ) : (η : ℂ) ∈ strip := by
  norm_num [strip]

/-- On the strip, `1 + z²` lies in the slit plane. -/
private theorem base_mem_slitPlane {z : ℂ} (hz : z ∈ strip) :
    1 + z ^ 2 ∈ Complex.slitPlane := by
  apply Or.inl
  have him := abs_lt.mp (show |z.im| < (1 / 2 : ℝ) from hz)
  simp only [Complex.add_re, Complex.one_re, pow_two, Complex.mul_re]
  nlinarith [sq_nonneg z.re, sq_nonneg (z.im - 1 / 2), sq_nonneg (z.im + 1 / 2)]

/-- The holomorphic extension `exp (-2a log (1 + z²))` of the kernel. -/
def complexKernel (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((-2 * (a : ℂ)) * Complex.log (1 + z ^ 2))

/-- The complex derivative of `complexKernel a`. -/
def complexKernelDeriv (a : ℝ) (z : ℂ) : ℂ :=
  complexKernel a z * ((-2 * (a : ℂ)) * ((1 + z ^ 2)⁻¹ * (2 * z)))

/-- `complexKernel a` has derivative `complexKernelDeriv a` on the strip. -/
private theorem hasDerivAt_complexKernel (a : ℝ) {z : ℂ} (hz : z ∈ strip) :
    HasDerivAt (complexKernel a) (complexKernelDeriv a z) z := by
  have hb : HasDerivAt (fun w : ℂ ↦ 1 + w ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_id z).pow 2).const_add (1 : ℂ)
  exact (((Complex.hasDerivAt_log (base_mem_slitPlane hz)).comp z hb).const_mul
    (-2 * (a : ℂ))).cexp

/-- The complex kernel is continuous in the exponent. -/
private theorem continuous_complexKernel_parameter (z : ℂ) :
    Continuous (fun b : ℝ ↦ complexKernel b z) := by
  unfold complexKernel
  fun_prop

/-- The complex kernel derivative is continuous in the exponent. -/
private theorem continuous_complexKernelDeriv_parameter (z : ℂ) :
    Continuous (fun b : ℝ ↦ complexKernelDeriv b z) := by
  unfold complexKernelDeriv complexKernel
  fun_prop

/-- The complex kernel is jointly continuous over the strip. -/
private theorem continuousOn_complexKernel {s : Set (ℝ × ℂ)}
    (hs : ∀ p ∈ s, p.2 ∈ strip) :
    ContinuousOn (fun p : ℝ × ℂ ↦ complexKernel p.1 p.2) s := by
  have hb : Continuous (fun p : ℝ × ℂ ↦ 1 + p.2 ^ 2) := by fun_prop
  have ha : Continuous (fun p : ℝ × ℂ ↦ -2 * (p.1 : ℂ)) := by fun_prop
  exact (ha.continuousOn.mul (hb.continuousOn.clog
    (fun p hp ↦ base_mem_slitPlane (hs p hp)))).cexp

/-- The complex kernel derivative is jointly continuous over the strip. -/
private theorem continuousOn_complexKernelDeriv {s : Set (ℝ × ℂ)}
    (hs : ∀ p ∈ s, p.2 ∈ strip) :
    ContinuousOn (fun p : ℝ × ℂ ↦ complexKernelDeriv p.1 p.2) s := by
  have hb : Continuous (fun p : ℝ × ℂ ↦ 1 + p.2 ^ 2) := by fun_prop
  have ha : Continuous (fun p : ℝ × ℂ ↦ -2 * (p.1 : ℂ)) := by fun_prop
  have hz : Continuous (fun p : ℝ × ℂ ↦ 2 * p.2) := by fun_prop
  exact (continuousOn_complexKernel hs).mul (ha.continuousOn.mul
    ((hb.continuousOn.inv₀ (fun p hp ↦ Complex.slitPlane_ne_zero
      (base_mem_slitPlane (hs p hp)))).mul hz.continuousOn))

/-- `g(y) k(a(y))` is strongly measurable for continuous `k`. -/
private theorem measurable_weighted_parameter {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) {k : ℝ → ℂ} (hk : Continuous k) :
    AEStronglyMeasurable (fun y ↦ (g y : ℂ) * k (a y)) := by
  exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
    h.integrable.aestronglyMeasurable).mul
      (hk.measurable.comp h.measurable).aestronglyMeasurable

/-- Compactness of the bounded exponent interval supplies the dominating constant. -/
private theorem integrable_weighted_parameter {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) {k : ℝ → ℂ} (hk : Continuous k) :
    Integrable (fun y ↦ (g y : ℂ) * k (a y)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 A) hk.continuousOn
  apply (h.integrable.mul_const M).mono' (measurable_weighted_parameter h hk)
  exact Filter.Eventually.of_forall fun y ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.nonneg y)]
    exact mul_le_mul_of_nonneg_left (hM (a y) ⟨h.exponent_nonneg y, h.exponent_le y⟩)
      (h.nonneg y)

/-- The holomorphic extension of the pressure datum. -/
def complexPressure (g a : ℝ → ℝ) (z : ℂ) : ℂ :=
  -(1 / 2 : ℂ) * ∫ y, (g y : ℂ) * complexKernel (a y) z

/-- Differentiation of the complex pressure under the integral on the strip. -/
private theorem hasDerivAt_complexPressure {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) {z : ℂ} (hz : z ∈ strip) :
    HasDerivAt (complexPressure g a)
      (-(1 / 2 : ℂ) * ∫ y, (g y : ℂ) * complexKernelDeriv (a y) z) z := by
  obtain ⟨ε, hε, hεs⟩ : ∃ ε, 0 < ε ∧ closedBall z ε ⊆ strip :=
    nhds_basis_closedBall.mem_iff.mp (strip_open.mem_nhds hz)
  have hc : IsCompact (Icc (0 : ℝ) A ×ˢ closedBall z ε) :=
    isCompact_Icc.prod (isCompact_closedBall z ε)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn
    (continuousOn_complexKernelDeriv (fun p hp ↦ hεs hp.2))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun w y ↦ (g y : ℂ) * complexKernel (a y) w)
    (F' := fun w y ↦ (g y : ℂ) * complexKernelDeriv (a y) w)
    (bound := fun y ↦ g y * M) (Metric.ball_mem_nhds _ hε)
    (Filter.Eventually.of_forall fun w ↦ measurable_weighted_parameter h
      (continuous_complexKernel_parameter w))
    (integrable_weighted_parameter h (continuous_complexKernel_parameter z))
    (measurable_weighted_parameter h (continuous_complexKernelDeriv_parameter z))
    (Filter.Eventually.of_forall fun y w hw ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.nonneg y)]
      exact mul_le_mul_of_nonneg_left
        (hM (a y, w) ⟨⟨h.exponent_nonneg y, h.exponent_le y⟩, ball_subset_closedBall hw⟩)
        (h.nonneg y))
    (h.integrable.mul_const M)
    (Filter.Eventually.of_forall fun y w hw ↦
      (hasDerivAt_complexKernel (a y) (hεs (ball_subset_closedBall hw))).const_mul (g y : ℂ))
  exact hd.2.const_mul (-(1 / 2 : ℂ))

/-- Holomorphic extension is proved by dominated differentiation on the strip. -/
theorem complexPressure_analytic {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) : AnalyticOnNhd ℂ (complexPressure g a) strip := by
  apply DifferentiableOn.analyticOnNhd _ strip_open
  intro z hz
  exact (hasDerivAt_complexPressure h hz).differentiableAt.differentiableWithinAt

/-- On real points the complex kernel is the real kernel. -/
@[simp] private theorem complexKernel_ofReal (a η : ℝ) :
    complexKernel a (η : ℂ) = (kernel a η : ℂ) := by
  have hb : (1 : ℂ) + (η : ℂ) ^ 2 = ((1 + η ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [complexKernel, hb, ← Complex.ofReal_log (by positivity : 0 ≤ 1 + η ^ 2)]
  have he : (-2 * (a : ℂ)) * (Real.log (1 + η ^ 2) : ℂ) =
      ((-2 * a * Real.log (1 + η ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [he, ← Complex.ofReal_exp]
  rfl

/-- On real points the complex pressure is the real pressure. -/
@[simp] theorem complexPressure_ofReal (g a : ℝ → ℝ) (η : ℝ) :
    complexPressure g a (η : ℂ) = (pressure g a η : ℂ) := by
  unfold complexPressure pressure
  simp only [complexKernel_ofReal, ← Complex.ofReal_mul, integral_complex_ofReal]
  push_cast
  rfl

/-- Smoothness follows from the proved complex extension, for every finite order at once. -/
theorem pressure_contDiff {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) : ContDiff ℝ ∞ (pressure g a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro η
  have hc : ContDiffAt ℂ ∞ (complexPressure g a) (η : ℂ) :=
    (complexPressure_analytic h (η : ℂ) (real_mem_strip η)).contDiffAt
  simpa only [complexPressure_ofReal, Complex.ofReal_re] using hc.real_of_complex

/-- `g a` is integrable. -/
private theorem integrable_exponent_weight {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) : Integrable (fun y ↦ g y * a y) := by
  apply (h.integrable.mul_const A).mono'
    (h.integrable.aestronglyMeasurable.mul h.measurable.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y ↦ by
    change ‖g y * a y‖ ≤ g y * A
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.nonneg y) (h.exponent_nonneg y))]
    exact mul_le_mul_of_nonneg_left (h.exponent_le y) (h.nonneg y)

/-- The weight `g a` is admissible with the same exponent. -/
theorem exponent_weight_admissible {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) : Admissible (fun y ↦ g y * a y) a A where
  cap_nonneg := h.cap_nonneg
  integrable := integrable_exponent_weight h
  nonneg := fun y ↦ mul_nonneg (h.nonneg y) (h.exponent_nonneg y)
  measurable := h.measurable
  exponent_nonneg := h.exponent_nonneg
  exponent_le := h.exponent_le

/-- The complex kernel derivative at a real point. -/
private theorem complexKernelDeriv_ofReal (a η : ℝ) :
    complexKernelDeriv a (η : ℂ) =
      ((kernel a η * (-4 * a * η / (1 + η ^ 2)) : ℝ) : ℂ) := by
  rw [complexKernelDeriv, complexKernel_ofReal]
  push_cast
  ring

/-- The derivative is the positive radial factor times the weighted positive-exponent mass. -/
theorem hasDerivAt_pressure {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) (η : ℝ) :
    HasDerivAt (pressure g a)
      ((2 * η / (1 + η ^ 2)) * ∫ y, g y * a y * kernel (a y) η) η := by
  have hc := (hasDerivAt_complexPressure h (real_mem_strip η)).real_of_complex
  have hi : (∫ y, (g y : ℂ) * complexKernelDeriv (a y) (η : ℂ)) =
      (((-4 * η / (1 + η ^ 2)) * ∫ y, g y * a y * kernel (a y) η : ℝ) : ℂ) := by
    simp only [complexKernelDeriv_ofReal, ← Complex.ofReal_mul, integral_complex_ofReal,
      ← integral_const_mul]
    congr 2 with y
    ring
  rw [hi] at hc
  have hr : (-(1 / 2 : ℂ) *
      (((-4 * η / (1 + η ^ 2)) * ∫ y, g y * a y * kernel (a y) η : ℝ) : ℂ)).re =
      (2 * η / (1 + η ^ 2)) * ∫ y, g y * a y * kernel (a y) η := by
    have hhalf : -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [hr] at hc
  simpa only [complexPressure_ofReal, Complex.ofReal_re] using hc

/-- The derivative `2η/(1 + η²) ∫ g a kernel` of the pressure datum. -/
private theorem deriv_pressure {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) (η : ℝ) :
    deriv (pressure g a) η =
      (2 * η / (1 + η ^ 2)) * ∫ y, g y * a y * kernel (a y) η :=
  (hasDerivAt_pressure h η).deriv

/-- The `g a`-weighted kernel integral is positive when the `g a` mass is. -/
private theorem weighted_kernel_pos {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) (hmass : 0 < ∫ y, g y * a y) (η : ℝ) :
    0 < ∫ y, g y * a y * kernel (a y) η := by
  have hp := pressure_le_mass (exponent_weight_admissible h) η
  have hpos := mul_pos (kernel_pos A η) hmass
  dsimp [pressure] at hp
  nlinarith

/-- The pressure datum increases for `η > 0`. -/
theorem deriv_pressure_pos {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) (hmass : 0 < ∫ y, g y * a y)
    {η : ℝ} (hη : 0 < η) : 0 < deriv (pressure g a) η := by
  rw [deriv_pressure h]
  exact mul_pos (div_pos (by positivity) (by positivity)) (weighted_kernel_pos h hmass η)

/-- The pressure datum decreases for `η < 0`. -/
theorem deriv_pressure_neg {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) (hmass : 0 < ∫ y, g y * a y)
    {η : ℝ} (hη : η < 0) : deriv (pressure g a) η < 0 := by
  rw [deriv_pressure h]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by positivity))
    (weighted_kernel_pos h hmass η)

/-- `kernel 1 η = ((1 + η²)⁻¹)²`. -/
theorem kernel_one (η : ℝ) : kernel 1 η = (1 + η ^ 2)⁻¹ ^ 2 := by
  rw [kernel_eq_rpow]
  have hb : 0 ≤ 1 + η ^ 2 := by positivity
  norm_num only [mul_one]
  rw [Real.rpow_neg hb, Real.rpow_two, inv_pow]

/-- Exact integral of the ideal clock prefix `P² exp(y/5)`. -/
theorem ideal_prefix_mass (P : ℝ) :
    (∫ y in Iic (0 : ℝ), P ^ 2 * Real.exp ((1 / 5 : ℝ) * y)) = 5 * P ^ 2 := by
  rw [integral_const_mul, integral_exp_mul_Iic (by norm_num : 0 < (1 / 5 : ℝ))]
  norm_num
  ring

/-- For the ideal prefix `g = P² exp(y/5)` on `y ≤ 0`, the prefix mass is `5 P²`. -/
private theorem prefix_mass_eq {g : ℝ → ℝ} {P : ℝ}
    (hg : ∀ y ≤ 0, g y = P ^ 2 * Real.exp ((1 / 5 : ℝ) * y)) :
    (∫ y in Iic (0 : ℝ), g y) = 5 * P ^ 2 := by
  rw [← ideal_prefix_mass P]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  exact hg y hy

/-- The exact lower bound of the paper, with the prefix integral evaluated. -/
theorem pressure_le_of_ideal_prefix {g a : ℝ → ℝ} {A P : ℝ}
    (h : Admissible g a A)
    (hg : ∀ y ≤ 0, g y = P ^ 2 * Real.exp ((1 / 5 : ℝ) * y))
    (ha : ∀ y ≤ 0, a y = 1) (η : ℝ) :
    pressure g a η ≤ -(5 / 2 : ℝ) * P ^ 2 * ((1 + η ^ 2)⁻¹) ^ 2 := by
  have hp := setIntegral_le_integral (s := Iic (0 : ℝ)) (integrable_kernel h η)
    (Filter.Eventually.of_forall fun y ↦ mul_nonneg (h.nonneg y) (kernel_pos _ _).le)
  have heq : (∫ y in Iic (0 : ℝ), g y * kernel (a y) η) = 5 * P ^ 2 * (1 + η ^ 2)⁻¹ ^ 2 := by
    rw [← prefix_mass_eq hg, ← kernel_one, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    rw [ha y hy]
  rw [heq] at hp
  unfold pressure
  linarith

/-- The ideal prefix with exponent one gives positive `g a` mass. -/
theorem exponent_mass_pos_of_ideal_prefix {g a : ℝ → ℝ} {A P : ℝ}
    (h : Admissible g a A) (hP : 0 < P)
    (hg : ∀ y ≤ 0, g y = P ^ 2 * Real.exp ((1 / 5 : ℝ) * y))
    (ha : ∀ y ≤ 0, a y = 1) : 0 < ∫ y, g y * a y := by
  have hp := setIntegral_le_integral (s := Iic (0 : ℝ)) (integrable_exponent_weight h)
    (Filter.Eventually.of_forall fun y ↦ mul_nonneg (h.nonneg y) (h.exponent_nonneg y))
  have heq : (∫ y in Iic (0 : ℝ), g y * a y) = 5 * P ^ 2 := by
    rw [← prefix_mass_eq hg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    rw [ha y hy, mul_one]
  rw [heq] at hp
  exact lt_of_lt_of_le (by positivity) hp

end NavierStokes.PressureDatum
