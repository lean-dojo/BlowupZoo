/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Smooth.Covariance
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Concentration of pulse covariance columns

Each pulse of the primary covariance matrix concentrates its direction on one slot. This is the
first step of the covariance computation in Section 7.3 for the pulses of Lemma 7.4. With
`r = sqrt L`, a slot has length `r ^ 2`. Pointwise Gaussian bounds on the fundamental
component and a compactly supported cutoff give a mass of order `r` (`mass_lower`,
`mass_upper`) and a first centred moment of order `r ^ 2`. Dividing by the mass gives a
direction error of order `1 / r` (`averagedDirection_error_order`). The covariance column of
one pulse factors as `ci` times its positive mass times the normalized column
(`pulseColumn_factorization`), and for a signed pair of slopes the model matrix sends the target
into the strict cone (`signedModel_strictCone`).

## Main definitions

* `PulseBounds`: Gaussian bounds on one slot for a cutoff and a pulse component.
* `averagedDirection`: the weighted average of a direction against the covariance weight.
* `pulseColumn`, `normalizedColumn`: the covariance column of one pulse and its normalization.
* `signedModel`: the model matrix at the slopes `u` and `-u`.

## Main results

* `PulseBounds.mass_lower`, `PulseBounds.mass_upper`: the mass is of order `r`.
* `PulseBounds.averagedDirection_error_order`: the direction error is of order `1 / r`.
* `PulseBounds.pulseColumn_factorization`: the column is `ci` times the mass times the
  normalized column.
* `signedModel_strictCone`: the model matrix sends the target into the strict cone.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 7.5, Step 1: the covariance columns (7.27) of the pulses of Lemma 7.4.
-/

public section

noncomputable section

namespace NavierStokes.PulseCovariance

open Set MeasureTheory Filter
open scoped Topology

/-- The Gaussian `exp (-b ((v - m) / r) ^ 2)` of width `r` centred at `m`. -/
noncomputable def gaussian (b m r v : ℝ) : ℝ :=
  Real.exp (-b * ((v - m) / r) ^ 2)

/-- The first absolute moment `∫ |v| exp (-b v ^ 2)` of the unit Gaussian. -/
noncomputable def firstGaussianMoment (b : ℝ) : ℝ :=
  ∫ v : ℝ, |v| * Real.exp (-b * v ^ 2)

/-- Gaussians are positive. -/
private theorem gaussian_pos (b m r v : ℝ) : 0 < gaussian b m r v := Real.exp_pos _

/-- The Gaussian written with the squared width in the denominator. -/
theorem gaussian_eq_length (b m r v : ℝ) :
    gaussian b m r v = Real.exp (-b * (v - m) ^ 2 / r ^ 2) := by cas

/-- Gaussians with positive rate and width are integrable. -/
private theorem integrable_gaussian {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (m : ℝ) :
    Integrable (gaussian b m r) :=
  ((integrable_exp_neg_mul_sq hb).comp_div hr.ne').comp_sub_right m

/-- Rescaling the distance `|v - m|` by the width `r`. -/
private theorem abs_sub_scaled {r : ℝ} (hr : 0 < r) (v m : ℝ) :
    |v - m| = r * |(v - m) / r| := by
  rw [abs_div, abs_of_pos hr]
  field_simp

/-- The first-moment integrand of a width-`r` Gaussian is integrable. -/
private theorem integrable_first_gaussian_scaled {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (m : ℝ) : Integrable (fun v : ℝ ↦ |v - m| * gaussian b m r v) := by
  have integrable_first_gaussian {b : ℝ} (hb : 0 < b) :
      Integrable (fun v : ℝ ↦ |v| * Real.exp (-b * v ^ 2)) := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using
      (integrable_mul_exp_neg_mul_sq hb).norm
  have hi := (((integrable_first_gaussian hb).comp_div hr.ne').comp_sub_right m).const_mul r
  convert! hi using 1
  ext v
  rw [abs_sub_scaled hr v m]
  simp only [gaussian]
  ring

/-- The covariance weight `ψ ^ 2 * x ^ 2` of a pulse. -/
noncomputable def weight (ψ x : ℝ → ℝ) (v : ℝ) : ℝ := ψ v ^ 2 * x v ^ 2

/-- The mass `∫ ψ ^ 2 x ^ 2` of a pulse. -/
noncomputable def mass (ψ x : ℝ → ℝ) : ℝ := ∫ v : ℝ, weight ψ x v

/-- The first moment `∫ |v - m| ψ ^ 2 x ^ 2` of a pulse about `m`. -/
private noncomputable def centeredMoment (ψ x : ℝ → ℝ) (m : ℝ) : ℝ :=
  ∫ v : ℝ, |v - m| * weight ψ x v

/-- Pointwise bounds on one slot of length `r ^ 2`: a cutoff `ψ` and a component `x` squeezed
between two Gaussians centred at the slot midpoint. -/
structure PulseBounds (r a A b B : ℝ) (ψ x : ℝ → ℝ) : Prop where
  /-- The pulse radius is at least one. -/
  radius_one_le : 1 ≤ r
  /-- The lower Gaussian prefactor is positive. -/
  lower_pos : 0 < a
  /-- The upper Gaussian decay parameter is positive. -/
  decay_pos : 0 < b
  /-- The lower Gaussian decay parameter is positive. -/
  lower_decay_pos : 0 < B
  /-- The pulse cutoff is continuous on the real line. -/
  cutoff_continuous : Continuous ψ
  /-- The pulse component is continuous on the real line. -/
  component_continuous : Continuous x
  /-- The pulse cutoff has absolute value at most one. -/
  cutoff_abs_le : ∀ v, |ψ v| ≤ 1
  /-- The cutoff vanishes outside the middle two-thirds of the squared-radius interval. -/
  cutoff_zero : ∀ v, v ∉ Icc (r ^ 2 / 6) (5 * r ^ 2 / 6) → ψ v = 0
  /-- The cutoff equals one on the middle third of the squared-radius interval. -/
  cutoff_one : ∀ v ∈ Icc (r ^ 2 / 3) (2 * r ^ 2 / 3), ψ v = 1
  /-- The pulse component lies above its lower Gaussian on the closed squared-radius interval. -/
  component_lower : ∀ v ∈ Icc 0 (r ^ 2), a * gaussian B (r ^ 2 / 2) r v ≤ x v
  /-- The pulse component lies below its upper Gaussian on the closed squared-radius interval. -/
  component_upper : ∀ v ∈ Icc 0 (r ^ 2), x v ≤ A * gaussian b (r ^ 2 / 2) r v

/-- The cutoff conditions, separated from the ODE envelope for the adapter. -/
structure CutoffBounds (r : ℝ) (ψ : ℝ → ℝ) : Prop where
  /-- The pulse cutoff is continuous on the real line. -/
  continuous : Continuous ψ
  /-- The pulse cutoff has absolute value at most one. -/
  abs_le : ∀ v, |ψ v| ≤ 1
  /-- The cutoff vanishes outside the middle two-thirds of the squared-radius interval. -/
  zero_outside : ∀ v, v ∉ Icc (r ^ 2 / 6) (5 * r ^ 2 / 6) → ψ v = 0
  /-- The cutoff equals one on the middle third of the squared-radius interval. -/
  one_inside : ∀ v ∈ Icc (r ^ 2 / 3) (2 * r ^ 2 / 3), ψ v = 1

/-- Direct adapter from the growing-mode comparison `a P ≤ x ≤ A P` and
two-sided Gaussian estimates on the reference envelope `P`. -/
theorem pulseBounds_of_envelope {r a A b B : ℝ} {ψ x P : ℝ → ℝ}
    (hr : 1 ≤ r) (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hB : 0 < B)
    (hψ : CutoffBounds r ψ) (hx : Continuous x)
    (hP : ∀ v ∈ Icc 0 (r ^ 2),
      gaussian B (r ^ 2 / 2) r v ≤ P v ∧ P v ≤ gaussian b (r ^ 2 / 2) r v)
    (hcompare : ∀ v ∈ Icc 0 (r ^ 2), a * P v ≤ x v ∧ x v ≤ A * P v) :
    PulseBounds r a A b B ψ x := by
  refine ⟨hr, ha, hb, hB, hψ.continuous, hx,
    hψ.abs_le, hψ.zero_outside, hψ.one_inside, ?_, ?_⟩
  · intro v hv
    exact (mul_le_mul_of_nonneg_left (hP v hv).1 ha.le).trans (hcompare v hv).1
  · intro v hv
    exact (hcompare v hv).2.trans (mul_le_mul_of_nonneg_left (hP v hv).2 hA.le)

namespace PulseBounds

variable {r a A b B : ℝ} {ψ x : ℝ → ℝ} (h : PulseBounds r a A b B ψ x)

include h

/-- The slot radius is positive. -/
theorem radius_pos : 0 < r := lt_of_lt_of_le zero_lt_one h.radius_one_le

/-- The component is positive on the slot. -/
private theorem component_pos {v : ℝ} (hv : v ∈ Icc 0 (r ^ 2)) : 0 < x v :=
  lt_of_lt_of_le (mul_pos h.lower_pos (gaussian_pos _ _ _ _)) (h.component_lower v hv)

omit h in
/-- The covariance weight is nonnegative. -/
theorem weight_nonneg (v : ℝ) : 0 ≤ weight ψ x v := mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The covariance weight is continuous. -/
private theorem weight_continuous : Continuous (weight ψ x) :=
  (h.cutoff_continuous.pow 2).mul (h.component_continuous.pow 2)

/-- The covariance weight lies below `A ^ 2` times a Gaussian of rate `2 b`. -/
private theorem weight_gaussian_upper (v : ℝ) :
    weight ψ x v ≤ A ^ 2 * gaussian (2 * b) (r ^ 2 / 2) r v := by
  by_cases hv : v ∈ Icc (r ^ 2 / 6) (5 * r ^ 2 / 6)
  · have hslot : v ∈ Icc 0 (r ^ 2) := by grind
    have hx := h.component_upper v hslot
    have hx0 := (h.component_pos hslot).le
    have hψ : ψ v ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (h.cutoff_abs_le v)
    have he : gaussian b (r ^ 2 / 2) r v ^ 2 =
        gaussian (2 * b) (r ^ 2 / 2) r v := by
      simp only [gaussian, sq, ← Real.exp_add]
      congr 1
      ring
    calc
      weight ψ x v ≤ x v ^ 2 := by cas
      _ ≤ (A * gaussian b (r ^ 2 / 2) r v) ^ 2 :=
        pow_le_pow_left₀ hx0 hx 2
      _ = A ^ 2 * gaussian (2 * b) (r ^ 2 / 2) r v := by rw [mul_pow, he]
  · rw [weight, h.cutoff_zero v hv]
    simpa using mul_nonneg (sq_nonneg A) (gaussian_pos (2 * b) (r ^ 2 / 2) r v).le

/-- The covariance weight is integrable. -/
private theorem weight_integrable : Integrable (weight ψ x) := by
  apply ((integrable_gaussian (b := 2 * b) (by linarith [h.decay_pos]) h.radius_pos
    (r ^ 2 / 2)).const_mul (A ^ 2)).mono' h.weight_continuous.aestronglyMeasurable
  filter_upwards [] with v
  simpa only [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg v)] using
    h.weight_gaussian_upper v

/-- The centred first-moment integrand is integrable. -/
private theorem moment_integrable :
    Integrable (fun v : ℝ ↦ |v - r ^ 2 / 2| * weight ψ x v) := by
  apply ((integrable_first_gaussian_scaled (b := 2 * b) (by linarith [h.decay_pos]) h.radius_pos
    (r ^ 2 / 2)).const_mul (A ^ 2)).mono'
      (((continuous_id.fun_sub continuous_const).abs.fun_mul
          h.weight_continuous).aestronglyMeasurable)
  filter_upwards [] with v
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (abs_nonneg _) (weight_nonneg v))]
  simp only [id_eq]
  nlinarith [mul_le_mul_of_nonneg_left (h.weight_gaussian_upper v) (abs_nonneg (v - r ^ 2 / 2))]

/-- The pulse mass is at most `A ^ 2 sqrt (π / (2 b)) r`. -/
theorem mass_upper : mass ψ x ≤ A ^ 2 * Real.sqrt (Real.pi / (2 * b)) * r := by
  have integral_gaussian_scaled (b m r : ℝ) (hr : 0 < r) :
      (∫ v : ℝ, gaussian b m r v) = r * Real.sqrt (Real.pi / b) := by
    unfold gaussian
    rw [integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-b * (v / r) ^ 2)) m]
    rw [Measure.integral_comp_div (fun u : ℝ ↦ Real.exp (-b * u ^ 2)) r,
      integral_gaussian, abs_of_pos hr, smul_eq_mul]
  have hi := integral_mono h.weight_integrable
    ((integrable_gaussian (b := 2 * b) (by linarith [h.decay_pos]) h.radius_pos
        (r ^ 2 / 2)).const_mul
      (A ^ 2)) h.weight_gaussian_upper
  rw [integral_const_mul, integral_gaussian_scaled _ _ _ h.radius_pos] at hi
  exact hi.trans_eq (by ring)

/-- The constant in the lower mass bound. -/
noncomputable def lowerMassConstant (a B : ℝ) : ℝ := a ^ 2 * Real.exp (-B / 18) / 3

/-- The lower mass constant is positive. -/
theorem lowerMassConstant_pos : 0 < lowerMassConstant a B := by
  unfold lowerMassConstant
  have := h.lower_pos
  positivity

/-- The pulse mass is at least `lowerMassConstant a B * r`. -/
theorem mass_lower : lowerMassConstant a B * r ≤ mass ψ x := by
  have core_weight_lower {v : ℝ}
      (hv : v ∈ Icc (r ^ 2 / 2 - r / 6) (r ^ 2 / 2 + r / 6)) :
      a ^ 2 * Real.exp (-B / 18) ≤ weight ψ x v := by
    have core_scaled_sq {v : ℝ}
        (hv : v ∈ Icc (r ^ 2 / 2 - r / 6) (r ^ 2 / 2 + r / 6)) :
        ((v - r ^ 2 / 2) / r) ^ 2 ≤ 1 / 36 := by
      rw [div_pow, div_le_iff₀ (pow_pos h.radius_pos 2)]
      nlinarith [mul_nonneg (sub_nonneg.2 hv.1) (sub_nonneg.2 hv.2)]
    have core_mem_middle {v : ℝ}
        (hv : v ∈ Icc (r ^ 2 / 2 - r / 6) (r ^ 2 / 2 + r / 6)) :
        v ∈ Icc (r ^ 2 / 3) (2 * r ^ 2 / 3) := by
      have hr := h.radius_one_le
      have hrr : r ≤ r ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) h.radius_pos.le]
      constructor <;> nlinarith [hv.1, hv.2]
    have hmid := core_mem_middle hv
    have hslot : v ∈ Icc 0 (r ^ 2) := by grind
    have hx := h.component_lower v hslot
    have he : Real.exp (-B / 18) ≤ gaussian B (r ^ 2 / 2) r v ^ 2 := by
      unfold gaussian
      rw [pow_two, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (core_scaled_sq hv) h.lower_decay_pos.le]
    rw [weight, h.cutoff_one v hmid]
    simp only [one_pow, one_mul]
    calc
      a ^ 2 * Real.exp (-B / 18) ≤ a ^ 2 * gaussian B (r ^ 2 / 2) r v ^ 2 :=
        mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ = (a * gaussian B (r ^ 2 / 2) r v) ^ 2 := by ring
      _ ≤ x v ^ 2 := pow_le_pow_left₀
        (mul_pos h.lower_pos (gaussian_pos _ _ _ _)).le hx 2
  have hv : (volume : Measure ℝ) (Icc (r ^ 2 / 2 - r / 6) (r ^ 2 / 2 + r / 6)) ≠ ⊤ :=
    ne_of_lt (isCompact_Icc.measure_lt_top)
  have hi := setIntegral_ge_of_const_le measurableSet_Icc hv
    (fun v hv ↦ core_weight_lower hv) h.weight_integrable.integrableOn
  rw [Real.volume_real_Icc_of_le (by linarith [h.radius_pos])] at hi
  have hj := setIntegral_le_integral (s := Icc (r ^ 2 / 2 - r / 6) (r ^ 2 / 2 + r / 6))
    h.weight_integrable (ae_of_all _ weight_nonneg)
  change _ ≤ mass ψ x at hj
  calc
    lowerMassConstant a B * r =
        (a ^ 2 * Real.exp (-B / 18)) *
          (r ^ 2 / 2 + r / 6 - (r ^ 2 / 2 - r / 6)) := by
      unfold lowerMassConstant
      ring
    _ ≤ _ := by simpa only [smul_eq_mul, mul_comm] using hi
    _ ≤ mass ψ x := hj

/-- The pulse mass is positive. -/
private theorem mass_pos : 0 < mass ψ x :=
  lt_of_lt_of_le (mul_pos h.lowerMassConstant_pos h.radius_pos) h.mass_lower

end PulseBounds

/-- The weighted average of `q` against the covariance weight. -/
noncomputable def averagedDirection (ψ x q : ℝ → ℝ) : ℝ :=
  (∫ v : ℝ, weight ψ x v * q v) / mass ψ x

/-- The constant `A ^ 2 * firstGaussianMoment (2 b) / lowerMassConstant a B` in the normalized
moment bound. -/
noncomputable def concentrationConstant (a A b B : ℝ) : ℝ :=
  A ^ 2 * firstGaussianMoment (2 * b) / PulseBounds.lowerMassConstant a B

namespace PulseBounds

variable {r a A b B : ℝ} {ψ x : ℝ → ℝ} (h : PulseBounds r a A b B ψ x)

include h

/-- The ODE directional error `E/L` is smaller than the Gaussian concentration
error `1/sqrt L`. -/
theorem averagedDirection_error_order {q : ℝ → ℝ}
    (hq : ContinuousOn q (Icc 0 (r ^ 2))) {q₀ E K : ℝ}
    (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hqbound : ∀ v ∈ Icc 0 (r ^ 2),
      |q v - q₀| ≤ E / r ^ 2 + K * |v - r ^ 2 / 2| / r ^ 2) :
    |averagedDirection ψ x q - q₀| ≤
      (E + K * concentrationConstant a A b B) / r := by
  have averagedDirection_error {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 (r ^ 2)))
      {q₀ ε K : ℝ} (hK : 0 ≤ K)
      (hqbound : ∀ v ∈ Icc 0 (r ^ 2),
        |q v - q₀| ≤ ε + K * |v - r ^ 2 / 2| / r ^ 2) :
      |averagedDirection ψ x q - q₀| ≤
        ε + K * concentrationConstant a A b B / r := by
    have averagedDirection_sub {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 (r ^ 2))) (q₀ : ℝ) :
        averagedDirection ψ x q - q₀ =
          (∫ v : ℝ, weight ψ x v * (q v - q₀)) / mass ψ x := by
      have weight_direction_integrable {q : ℝ → ℝ}
          (hq : ContinuousOn q (Icc 0 (r ^ 2))) :
          Integrable (fun v ↦ weight ψ x v * q v) := by
        have hs : Function.support (fun v ↦ weight ψ x v * q v) ⊆ Icc 0 (r ^ 2) := by
          intro v hv
          by_contra hv'
          have hout : v ∉ Icc (r ^ 2 / 6) (5 * r ^ 2 / 6) := by grind
          exact hv (by simp [weight, h.cutoff_zero v hout])
        apply (integrableOn_iff_integrable_of_support_subset hs).mp
        exact (h.weight_continuous.continuousOn.mul hq).integrableOn_Icc
      have he : (fun v ↦ weight ψ x v * (q v - q₀)) =
          (fun v ↦ weight ψ x v * q v - weight ψ x v * q₀) := by grind
      rw [he, integral_sub (weight_direction_integrable hq)
        (h.weight_integrable.mul_const q₀), integral_mul_const]
      change (∫ v : ℝ, weight ψ x v * q v) / mass ψ x - q₀ =
        ((∫ v : ℝ, weight ψ x v * q v) - mass ψ x * q₀) / mass ψ x
      exact div_sub' h.mass_pos.ne'
    have normalized_moment_bound :
        centeredMoment ψ x (r ^ 2 / 2) / mass ψ x ≤ concentrationConstant a A b B * r := by
      have concentrationConstant_nonneg : 0 ≤ concentrationConstant a A b B := by
        have firstGaussianMoment_nonneg (b : ℝ) : 0 ≤ firstGaussianMoment b := by
          apply integral_nonneg
          intro v
          exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        exact div_nonneg (mul_nonneg (sq_nonneg _) (firstGaussianMoment_nonneg _))
          h.lowerMassConstant_pos.le
      have moment_upper :
          centeredMoment ψ x (r ^ 2 / 2) ≤ A ^ 2 * firstGaussianMoment (2 * b) * r ^ 2 := by
        have integral_first_gaussian_scaled (b m r : ℝ) (hr : 0 < r) :
            (∫ v : ℝ, |v - m| * gaussian b m r v) = r ^ 2 * firstGaussianMoment b := by
          have heq : (fun v : ℝ ↦ |v - m| * gaussian b m r v) =
              (fun v : ℝ ↦ r * (|(v - m) / r| * Real.exp (-b * ((v - m) / r) ^ 2))) := by
            ext v
            rw [abs_sub_scaled hr v m]
            simp only [gaussian]
            ring
          rw [heq, integral_const_mul]
          rw [integral_sub_right_eq_self
            (fun v : ℝ ↦ |v / r| * Real.exp (-b * (v / r) ^ 2)) m]
          rw [Measure.integral_comp_div (fun u : ℝ ↦ |u| * Real.exp (-b * u ^ 2)) r,
            abs_of_pos hr, smul_eq_mul]
          simp only [firstGaussianMoment]
          ring
        have hi := integral_mono h.moment_integrable
          ((integrable_first_gaussian_scaled (b := 2 * b) (by linarith [h.decay_pos]) h.radius_pos
            (r ^ 2 / 2)).const_mul (A ^ 2)) (fun v ↦ ?_)
        · rw [integral_const_mul, integral_first_gaussian_scaled _ _ _ h.radius_pos] at hi
          exact hi.trans_eq (by ring)
        · nlinarith [mul_le_mul_of_nonneg_left (h.weight_gaussian_upper v)
            (abs_nonneg (v - r ^ 2 / 2))]
      apply (div_le_iff₀ h.mass_pos).mpr
      calc
        centeredMoment ψ x (r ^ 2 / 2) ≤
            A ^ 2 * firstGaussianMoment (2 * b) * r ^ 2 := moment_upper
        _ = concentrationConstant a A b B * r * (lowerMassConstant a B * r) := by
          unfold concentrationConstant; field_simp [h.lowerMassConstant_pos.ne']
        _ ≤ concentrationConstant a A b B * r * mass ψ x :=
          mul_le_mul_of_nonneg_left h.mass_lower
            (mul_nonneg concentrationConstant_nonneg h.radius_pos.le)
    have hgi : Integrable (fun v ↦ ε * weight ψ x v +
        (K / r ^ 2) * (|v - r ^ 2 / 2| * weight ψ x v)) :=
      (h.weight_integrable.const_mul ε).add (h.moment_integrable.const_mul (K / r ^ 2))
    have hpoint (v : ℝ) : |weight ψ x v * (q v - q₀)| ≤
        ε * weight ψ x v + (K / r ^ 2) * (|v - r ^ 2 / 2| * weight ψ x v) := by
      by_cases hv : v ∈ Icc (r ^ 2 / 6) (5 * r ^ 2 / 6)
      · have hslot : v ∈ Icc 0 (r ^ 2) := by grind
        rw [abs_mul, abs_of_nonneg (weight_nonneg v)]
        convert! mul_le_mul_of_nonneg_left (hqbound v hslot) (weight_nonneg v) using 1
        ring
      · simp [weight, h.cutoff_zero v hv]
    have hi := norm_integral_le_of_norm_le (f := fun v ↦ weight ψ x v * (q v - q₀))
      hgi (ae_of_all _ (fun v ↦ by simpa only [Real.norm_eq_abs] using hpoint v))
    simp only [Real.norm_eq_abs] at hi
    rw [integral_add (h.weight_integrable.const_mul ε)
      (h.moment_integrable.const_mul (K / r ^ 2)), integral_const_mul, integral_const_mul] at hi
    change |∫ v : ℝ, weight ψ x v * (q v - q₀)| ≤
      ε * mass ψ x + (K / r ^ 2) * centeredMoment ψ x (r ^ 2 / 2) at hi
    rw [averagedDirection_sub hq q₀, abs_div, abs_of_pos h.mass_pos]
    apply (div_le_iff₀ h.mass_pos).mpr
    calc
      |∫ v : ℝ, weight ψ x v * (q v - q₀)| ≤
          ε * mass ψ x + (K / r ^ 2) * centeredMoment ψ x (r ^ 2 / 2) := hi
      _ ≤ ε * mass ψ x + (K / r ^ 2) *
          (concentrationConstant a A b B * r * mass ψ x) := by
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hK (sq_nonneg r))
        exact (div_le_iff₀ h.mass_pos).mp normalized_moment_bound
      _ = (ε + K * concentrationConstant a A b B / r) * mass ψ x := by grind
  have hi := averagedDirection_error hq hK hqbound
  have hEr : E / r ^ 2 ≤ E / r := by
    apply div_le_div_of_nonneg_left hE h.radius_pos
    nlinarith [mul_nonneg (sub_nonneg.mpr h.radius_one_le) h.radius_pos.le]
  apply hi.trans
  rw [add_div]
  exact add_le_add_left hEr _

end PulseBounds

/-- The profile `sqrt (1 + s ^ 2)`. -/
noncomputable def radiusProfile (s : ℝ) : ℝ := Real.sqrt (1 + s ^ 2)

/-- The radius profile is positive. -/
private theorem radiusProfile_pos (s : ℝ) : 0 < radiusProfile s := by cas

/-- The square of the radius profile is `1 + s ^ 2`. -/
private theorem radiusProfile_sq (s : ℝ) : radiusProfile s ^ 2 = 1 + s ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The square-root profile of the tangent model is globally
one-Lipschitz. -/
theorem radiusProfile_lipschitz (s t : ℝ) :
    |radiusProfile s - radiusProfile t| ≤ |s - t| := by
  have abs_le_radiusProfile (s : ℝ) : |s| ≤ radiusProfile s := by
    have hp := (radiusProfile_pos s).le
    have hs := radiusProfile_sq s
    nlinarith [sq_abs s, abs_nonneg s]
  have hp : 0 < radiusProfile s + radiusProfile t :=
    add_pos (radiusProfile_pos s) (radiusProfile_pos t)
  have he : (radiusProfile s - radiusProfile t) * (radiusProfile s + radiusProfile t) =
      (s - t) * (s + t) := by cas
  have ha := congrArg abs he
  rw [abs_mul, abs_mul, abs_of_pos hp] at ha
  have hst : |s + t| ≤ radiusProfile s + radiusProfile t :=
    (abs_add_le s t).trans (add_le_add (abs_le_radiusProfile s) (abs_le_radiusProfile t))
  exact (mul_le_mul_iff_left₀ hp).mp (by
    nlinarith [mul_le_mul_of_nonneg_left hst (abs_nonneg (s - t))])

/-- Coordinates in the fixed tangent frame `(N,K)` of `h N - s K`, where
`h = c₀ sqrt(1+s²)`. -/
noncomputable def modelDirection (c₀ s : ℝ) : Vec2 := ![c₀ * radiusProfile s, -s]

/-- The covariance column `ci ∫ ψ ^ 2 x t` of one pulse with tangent `t`. -/
@[expose] noncomputable def pulseColumn (ci : ℝ) (ψ x : ℝ → ℝ) (t : ℝ → Vec2) : Vec2 :=
  fun i ↦ ci * ∫ v : ℝ, ψ v ^ 2 * x v * t v i

/-- The covariance column divided by its mass, coordinatewise the averaged direction of `t / x`. -/
noncomputable def normalizedColumn (ψ x : ℝ → ℝ) (t : ℝ → Vec2) : Vec2 :=
  fun i ↦ averagedDirection ψ x (fun v ↦ t v i / x v)

namespace PulseBounds

variable {r a A b B : ℝ} {ψ x : ℝ → ℝ} (h : PulseBounds r a A b B ψ x)

include h

/-- Exact factorization of the covariance integral into its positive
mass and normalized direction. -/
theorem pulseColumn_factorization (ci : ℝ) (t : ℝ → Vec2) :
    pulseColumn ci ψ x t = fun i ↦ (ci * mass ψ x) * normalizedColumn ψ x t i := by
  have raw_integrand_eq {t : ℝ → Vec2} (v : ℝ) (i : Fin 2) :
      ψ v ^ 2 * x v * t v i = weight ψ x v * (t v i / x v) := by cas
  ext i
  unfold pulseColumn normalizedColumn averagedDirection
  simp_rw [raw_integrand_eq]
  exact (mul_div_cancel_right₀
    (ci * (∫ v : ℝ, weight ψ x v * (t v i / x v))) h.mass_pos.ne').symm.trans (by ring)

/-- The direction ratio `t / x` is continuous on the slot. -/
theorem ratio_continuousOn {t : ℝ → Vec2}
    (ht : ∀ i, ContinuousOn (fun v ↦ t v i) (Icc 0 (r ^ 2))) (i : Fin 2) :
    ContinuousOn (fun v ↦ t v i / x v) (Icc 0 (r ^ 2)) :=
  (ht i).div h.component_continuous.continuousOn (fun _ hv ↦ (h.component_pos hv).ne')

end PulseBounds

/-- The pair of slopes `(u, -u)`. -/
noncomputable def signedSlopes (u : ℝ) : Vec2 := ![u, -u]

/-- The model matrix whose columns are the model directions at slopes `u` and `-u`. -/
noncomputable def signedModel (c₀ u : ℝ) : Mat2 :=
  fun i j ↦ modelDirection c₀ (signedSlopes u j) i

/-- For `c₀ < 0 < u`, the model matrix sends the target into the strict cone. -/
theorem signedModel_strictCone {c₀ u m t : ℝ} (hc₀ : c₀ < 0) (hu : 0 < u)
    (hcone : |Covariance.normalMagnitude c₀ u * t| < u * m) :
    SmoothCovariance.StrictCone (signedModel c₀ u) (Covariance.target m t) := by
  have signedModel_eq_covariance (c₀ u : ℝ) :
      signedModel c₀ u = Covariance.signedMatrix (Covariance.normalMagnitude c₀ u) u 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [signedModel, modelDirection, signedSlopes, Covariance.signedMatrix,
        Covariance.normalMagnitude, radiusProfile]
  rw [signedModel_eq_covariance]
  exact SmoothCovariance.signed_model_strictCone (Covariance.normalMagnitude_pos hc₀)
    hu zero_lt_one zero_lt_one hcone

/- This is the same entrywise norm used by SmoothCovariance's compact
perturbation theorem. -/

end NavierStokes.PulseCovariance
