/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import NavierStokes.Profiles.Outgoing.PulseBounds
public import NavierStokes.Profiles.Pulse.Amplitude
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import CAS.CEGA
import CAS.IntegrationTactic -- shake: keep (cas interval-integral frontend)

/-!
# The axial lag along the pulse

In the pulse part of Appendix A.5 the averaged axial velocity `m = A_X(U)/E` solves `m' + β m = R_b`
with `β = 1/2 - λ`. Expanding the exponential convolution twice gives (A.28), `m = R_b/β - λ ∂_ξ R_b
/ β² + O(λ²) + m(0) e^{-βy}`, where Taylor's formula bounds the remainder by the second derivative
of the forcing. For a general forcing whose second derivative is bounded by `M` the remainder is at
most `M / β³`; the pulse forcing `A R₀(λy) + c₁ β₁ + c₂ β₂` has second derivative `O(λ²)`.

Since the forcing is affine in the pair `(η(1 + η²), Amp(η))`, the `η`-derivative of the lag is the
lag of the differentiated coefficients. This gives the same expansion after one `η`-derivative, as
the paper states after (A.28).

## Main definitions

* `lag`: the solution of `m' + β m = f` with initial value `m₀`.
* `affineLag`: the lag of the pulse forcing, started from the prefix moment.
* `fullError`: the remainder of (A.28) in the pulse coordinate, including the initial memory.
* `fullLagBound`: the constant bounding it and its `η`-derivative by `C λ²`.

## Main results

* `affineLag_error`: the expansion (A.28) for the pulse forcing.
* `normalizedLag_eta_hasDerivAt`: the `η`-derivative of the lag is the lag of the differentiated
  coefficients.
* `fullError_bounds_of_amplitude_bounds`: one constant bounds the remainder and its first
  parameter derivative on the whole pulse half-line.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section A.5, the pulse: the expansion (A.28).
-/

public section

noncomputable section

namespace NavierStokes.PulseLag

open Set MeasureTheory
open scoped Topology ContDiff

/-- The exponential kernel `e^{-β (y - t)}` of the lag equation. -/
noncomputable def kernel (β y t : ℝ) : ℝ := Real.exp (-β * (y - t))

/-- The convolution `∫₀^y e^{-β (y - t)} f(t) dt`, the forced part of the solution of `m' + β m =
f`. -/
noncomputable def convolution (β : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, kernel β y t * f t

/-- The solution `m₀ e^{-βy} + ∫₀^y e^{-β (y - t)} f(t) dt` of `m' + β m = f`, `m(0) = m₀`. -/
@[expose] noncomputable def lag (β m₀ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  m₀ * Real.exp (-β * y) + convolution β f y

/-- The kernel is continuous in the integration variable. -/
private theorem kernel_continuous (β y : ℝ) : Continuous (kernel β y) :=
  Real.continuous_exp.comp (continuous_const.fun_mul (continuous_const.sub continuous_id))

/-- The kernel differentiates to `β` times itself in `t`. -/
private theorem kernel_hasDerivAt (β y t : ℝ) :
    HasDerivAt (kernel β y) (β * kernel β y t) t := by
  unfold kernel
  cas

/-- A forcing bounded by `M` gives a convolution bounded by `M / β`. -/
theorem convolution_abs_le {β M y : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) (hy : 0 ≤ y)
    {f : ℝ → ℝ} (hf : Continuous f) (hbound : ∀ t ∈ Icc (0 : ℝ) y, |f t| ≤ M) :
    |convolution β f y| ≤ M / β := by
  have kernel_integral {β : ℝ} (hβ : β ≠ 0) (y : ℝ) :
      (∫ t in (0 : ℝ)..y, kernel β y t) = (1 - Real.exp (-β * y)) / β := by
    unfold kernel
    cas using hβ
  have kernel_pos (β y t : ℝ) : 0 < kernel β y t := Real.exp_pos _
  have hi : IntervalIntegrable (fun t ↦ kernel β y t * f t) volume 0 y :=
    ((kernel_continuous β y).fun_mul hf).intervalIntegrable 0 y
  have hj : IntervalIntegrable (fun t ↦ kernel β y t * M) volume 0 y :=
    ((kernel_continuous β y).fun_mul continuous_const).intervalIntegrable 0 y
  calc
    |convolution β f y| ≤ ∫ t in (0 : ℝ)..y, |kernel β y t * f t| := by
      simpa only [convolution, Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦ kernel β y t * f t) hy)
    _ ≤ ∫ t in (0 : ℝ)..y, kernel β y t * M := by
      apply intervalIntegral.integral_mono_on hy hi.norm hj
      intro t ht
      rw [Real.norm_eq_abs]
      rw [abs_mul, abs_of_pos (kernel_pos β y t)]
      exact mul_le_mul_of_nonneg_left (hbound t ht) (kernel_pos β y t).le
    _ = M * ((1 - Real.exp (-β * y)) / β) := by
      rw [intervalIntegral.integral_mul_const, kernel_integral hβ.ne']
      ring
    _ ≤ M / β := by
      have he : 0 ≤ Real.exp (-β * y) := (Real.exp_pos _).le
      have hdiv : (1 - Real.exp (-β * y)) / β ≤ 1 / β :=
        div_le_div_of_nonneg_right (by linarith) hβ.le
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hdiv hM

section Pulse

open OutgoingSchedule OutgoingPulseBounds

/-- The decay rate `β = 1/2 - λ` of (A.28). -/
@[expose] noncomputable def decay (c : Parameters) : ℝ := 1 / 2 - c.lam

/-- The decay rate is positive. -/
theorem decay_pos (c : Parameters) : 0 < decay c := by
  dsimp [decay]
  linarith [c.lam_lt]

/-- The exponential correction is smaller than a fixed quadratic rate,
uniformly for every positive lambda. -/
theorem exponential_correction_quadratic {lam : ℝ} (hlam : 0 < lam) :
    Real.exp (-(1 / (4 * lam))) ≤ 64 * lam ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 1 / (4 * lam)) (by positivity)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  refine le_trans ?_ h
  field_simp
  nlinarith

/-- A bound on the second derivative of the main pulse `R₀`. -/
noncomputable def mainSecondBound : ℝ := 1 + Classical.choose
  (LocalizedMomentRepair.smooth_compact_derivative_bound mainPulse
    mainPulse_contDiff mainPulse_hasCompactSupport 2)

/-- The second-derivative bound of the main pulse is positive. -/
private theorem mainSecondBound_pos : 0 < mainSecondBound := by
  have h := (Classical.choose_spec (LocalizedMomentRepair.smooth_compact_derivative_bound mainPulse
    mainPulse_contDiff mainPulse_hasCompactSupport 2)).1
  dsimp [mainSecondBound]
  linarith

/-- The pulse forcing `R_b = A R₀(λy) + c₁ β₁ + c₂ β₂`, with affine coefficients `(q, A)`. -/
@[expose] noncomputable def forcing (c : Parameters) (q A y : ℝ) : ℝ :=
  A * mainPulse (c.lam * y) + affineProfile c q A y

/-- The pulse forcing is smooth. -/
theorem forcing_contDiff (c : Parameters) (q A : ℝ) : ContDiff ℝ ∞ (forcing c q A) :=
  (contDiff_const.mul (mainPulse_contDiff.comp (contDiff_const.mul contDiff_id))).add
    (affineProfile_contDiff c q A)

/-- The forcing at `(η(1 + η²), Amp(η))` is the pulse ratio `U/E`. -/
theorem forcing_eq_pulseRatio (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) :
    forcing c (parameterPolynomial eta) (amp eta) y = pulseRatio c amp (y, eta) := by
  rw [pulseRatio, correction_log_eq_affineProfile]
  rfl

/-- Every derivative of the forcing: `λ^k` times that of `R₀` plus that of the end correction. -/
theorem forcing_jet_formula (c : Parameters) (q A : ℝ) (k : ℕ) (y : ℝ) :
    iteratedDeriv k (forcing c q A) y =
      A * c.lam ^ k * iteratedDeriv k mainPulse (c.lam * y) +
        iteratedDeriv k (affineProfile c q A) y := by
  have hm : ContDiff ℝ k (fun t ↦ mainPulse (c.lam * t)) :=
    (mainPulse_contDiff.comp (contDiff_const.mul contDiff_id)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
  have hc : ContDiff ℝ k (affineProfile c q A) := (affineProfile_contDiff c q A).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
  change iteratedDeriv k ((fun t ↦ A * mainPulse (c.lam * t)) + affineProfile c q A) y = _
  rw [iteratedDeriv_add (contDiff_const.mul hm).contDiffAt hc.contDiffAt,
    iteratedDeriv_const_mul A hm.contDiffAt,
    iteratedDeriv_comp_const_mul (mainPulse_contDiff.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)) c.lam]
  ring

/-- The constant in the second-derivative bound of the forcing. -/
noncomputable def forcingBound (P m : ℝ) : ℝ := mainSecondBound + 64 * correctionJetBound P m 2

/-- The forcing constant is positive. -/
private theorem forcingBound_pos {P : ℝ} (hP : 0 < P) (m : ℝ) : 0 < forcingBound P m := by
  have hc := correctionJetBound_pos hP m 2
  dsimp [forcingBound]
  linarith [mainSecondBound_pos]

/-- The lag of the pulse forcing, started from the prefix moment. -/
@[expose] noncomputable def affineLag (c : Parameters) (q A y : ℝ) : ℝ :=
  lag (decay c) (prefixCoefficient c 0 * q) (forcing c q A) y

/-- The constant in the remainder of (A.28). -/
noncomputable def lagBound (P m : ℝ) : ℝ := 16 * forcingBound P m

/-- The lag constant is positive. -/
private theorem lagBound_pos {P : ℝ} (hP : 0 < P) (m : ℝ) : 0 < lagBound P m :=
  mul_pos (by norm_num) (forcingBound_pos hP m)

/-- The expansion (A.28) for the pulse forcing, with remainder `O((|q| + |A|) λ²)`. -/
private theorem affineLag_error (c : Parameters) (hsmall : c.lam ≤ 1 / 120)
    (q A : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    |affineLag c q A y - (forcing c q A y / decay c -
      deriv (forcing c q A) y / decay c ^ 2 +
        (prefixCoefficient c 0 * q) * Real.exp (-decay c * y))| ≤
      lagBound c.P c.m * (|q| + |A|) * c.lam ^ 2 := by
  have forcing_zero_left (c : Parameters) (q A : ℝ) {y : ℝ} (hy : y ≤ 0) :
      forcing c q A y = 0 := by
    have affineProfile_zero_left (c : Parameters) (q A : ℝ) {y : ℝ} (hy : y ≤ 0) :
        affineProfile c q A y = 0 := by
      have hz (j : Fin 2) : logTemplate (y - center c j) = 0 := by
        rw [← bump_log_translate]
        by_contra hb
        have hsupport := LocalizedMomentRepair.bump_tsupport_subset_open
          (c.lower j) (c.upper j) (c.lower_lt_upper j) (subset_tsupport _ hb)
        have hey : Real.exp y ≤ 1 := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hy
        linarith [c.one_lt_lower j, hsupport.1]
      simp only [affineProfile, hz, mul_zero, Finset.sum_const_zero]
    rw [forcing, mainPulse_zero_left (mul_nonpos_of_nonneg_of_nonpos c.lam_pos.le hy),
      affineProfile_zero_left c q A hy]
    ring
  have deriv_zero_of_zero_left {f : ℝ → ℝ} (hf : ∀ y ≤ 0, f y = 0) : deriv f 0 = 0 := by
    have hd : HasDerivWithinAt f 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Iic 0) 0).congr (fun y hy ↦ hf y hy) (hf 0 le_rfl)
    exact hd.deriv_eq_zero (uniqueDiffOn_Iic 0 0 self_mem_Iic)
  have forcing_second_bound (c : Parameters) (hsmall : c.lam ≤ 1 / 120)
      (q A y : ℝ) : |iteratedDeriv 2 (forcing c q A) y| ≤
        forcingBound c.P c.m * (|q| + |A|) * c.lam ^ 2 := by
    have main_second_le (z : ℝ) : |iteratedDeriv 2 mainPulse z| ≤ mainSecondBound := by
      have h := (Classical.choose_spec (LocalizedMomentRepair.smooth_compact_derivative_bound
          mainPulse
        mainPulse_contDiff mainPulse_hasCompactSupport 2)).2 z
      dsimp [mainSecondBound]
      linarith
    have hC := correctionJetBound_pos c.P_pos c.m 2
    have hm : |A * c.lam ^ 2 * iteratedDeriv 2 mainPulse (c.lam * y)| ≤
        |A| * c.lam ^ 2 * mainSecondBound := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c.lam)]
      gcongr
      exact main_second_le _
    have hc : |iteratedDeriv 2 (affineProfile c q A) y| ≤
        correctionJetBound c.P c.m 2 * (64 * c.lam ^ 2) * (|q| + |A|) :=
      (affineProfile_jet_bound c hsmall q A 2 y).trans
        (by gcongr; exact exponential_correction_quadratic c.lam_pos)
    rw [forcing_jet_formula]
    refine (abs_add_le _ _).trans ((add_le_add hm hc).trans ?_)
    dsimp [forcingBound]
    linarith [mul_nonneg (mul_nonneg (abs_nonneg q) (sq_nonneg c.lam)) mainSecondBound_pos.le]
  have decay_inv_cube_le (c : Parameters) {M : ℝ} (hM : 0 ≤ M) :
      M / decay c ^ 3 ≤ 16 * M := by
    have hd : (2 / 5 : ℝ) ≤ decay c := by dsimp [decay]; linarith [c.lam_lt]
    have hb : 1 ≤ 16 * decay c ^ 3 := by
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 5) hd 3]
    rw [div_le_iff₀ (pow_pos (decay_pos c) 3)]
    linarith [mul_le_mul_of_nonneg_right hb hM]
  have lag_second_order_error {β M y : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) (hy : 0 ≤ y)
      {f f₁ f₂ : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f₁ t) t)
      (hf₁ : ∀ t, HasDerivAt f₁ (f₂ t) t) (hf₂ : Continuous f₂)
      (hzero : f 0 = 0) (hzero₁ : f₁ 0 = 0)
      (hbound : ∀ t ∈ Icc (0 : ℝ) y, |f₂ t| ≤ M) (m₀ : ℝ) :
      |lag β m₀ f y - (f y / β - f₁ y / β ^ 2 + m₀ * Real.exp (-β * y))| ≤ M / β ^ 3 := by
    have convolution_second_order {β : ℝ} (hβ : β ≠ 0)
        {f f₁ f₂ : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f₁ t) t)
        (hf₁ : ∀ t, HasDerivAt f₁ (f₂ t) t) (hf₂ : Continuous f₂) (y : ℝ) :
        convolution β f y = f y / β - f₁ y / β ^ 2 -
          Real.exp (-β * y) * (f 0 / β - f₁ 0 / β ^ 2) + convolution β f₂ y / β ^ 2 := by
      have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t ↦ (hf t).continuousAt)
      have hd (t : ℝ) : HasDerivAt
          (fun s ↦ kernel β y s * (f s / β - f₁ s / β ^ 2))
          (kernel β y t * f t - (kernel β y t * f₂ t) / β ^ 2) t := by
        convert! (kernel_hasDerivAt β y t).fun_mul ((hf t).div_const β |>.fun_sub
          ((hf₁ t).div_const (β ^ 2))) using 1
        field_simp; ring
      have hi : IntervalIntegrable (fun t ↦ kernel β y t * f t) volume 0 y :=
        ((kernel_continuous β y).fun_mul hc).intervalIntegrable 0 y
      have hi₂ : IntervalIntegrable (fun t ↦ (kernel β y t * f₂ t) / β ^ 2) volume 0 y :=
        (((kernel_continuous β y).fun_mul hf₂).div_const (β ^ 2)).intervalIntegrable 0 y
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hi.sub hi₂)
      rw [intervalIntegral.integral_sub hi hi₂, intervalIntegral.integral_div] at he
      simp only [kernel, sub_self, mul_zero, Real.exp_zero, one_mul, sub_zero] at he
      dsimp only [convolution, kernel]
      linarith
    have he := convolution_second_order hβ.ne' hf hf₁ hf₂ y
    rw [hzero, hzero₁] at he
    simp only [zero_div, sub_zero, mul_zero] at he
    have herr : lag β m₀ f y - (f y / β - f₁ y / β ^ 2 + m₀ * Real.exp (-β * y)) =
        convolution β f₂ y / β ^ 2 := by rw [lag, he]; ring
    rw [herr, abs_div, abs_of_pos (sq_pos_of_pos hβ)]
    exact (div_le_div_of_nonneg_right (convolution_abs_le hβ hM hy hf₂ hbound)
      (sq_nonneg β)).trans_eq (by ring)
  have hf := forcing_contDiff c q A
  have hd : ∀ t, HasDerivAt (forcing c q A) (deriv (forcing c q A) t) t :=
    fun t ↦ (hf.differentiable (by simp) t).hasDerivAt
  have hd₁ : ∀ t, HasDerivAt (deriv (forcing c q A))
      (iteratedDeriv 2 (forcing c q A) t) t := fun t ↦ by
    simpa only [iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_zero] using
      (hf.differentiable_iteratedDeriv 1 (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 1)
          t).hasDerivAt
  have hc₂ := hf.continuous_iteratedDeriv 2 (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hM : 0 ≤ forcingBound c.P c.m * (|q| + |A|) * c.lam ^ 2 :=
    mul_nonneg (mul_nonneg (forcingBound_pos c.P_pos c.m).le (by positivity)) (sq_nonneg _)
  have he := lag_second_order_error (decay_pos c) hM hy hd hd₁ hc₂
    (forcing_zero_left c q A le_rfl)
    (deriv_zero_of_zero_left (fun t ht ↦ forcing_zero_left c q A ht))
    (fun t _ ↦ forcing_second_bound c hsmall q A t) (prefixCoefficient c 0 * q)
  exact he.trans ((decay_inv_cube_le c hM).trans_eq (by dsimp [lagBound]; ring))

/-- The radial mass average divided by the angular profile,
at pulse-relative log time `y`. -/
@[expose] noncomputable def normalizedLag (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  massMoment c amp eta (c.pulseStart + y) /
    (Real.exp (c.pulseStart + y) *
      angular c.P c.dropLength c.lam (c.pulseStart + y, eta))

/-- The exact exponential-convolution representation of the lag;
it is derived from the radial mass integral. -/
theorem normalizedLag_eq_affineLag (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ)
    {y : ℝ} (hy : 0 ≤ y) :
    normalizedLag c amp eta y = affineLag c (parameterPolynomial eta) (amp eta) y := by
  have massMoment_pulse (c : Parameters) (amp : ℝ → ℝ) (eta : ℝ)
      {y : ℝ} (hy : 0 ≤ y) :
      massMoment c amp eta (c.pulseStart + y) = massMoment c amp eta c.pulseStart +
        (momentScale c 0 * shape eta) *
          ∫ t in (0 : ℝ)..y, Real.exp (decay c * t) *
              forcing c (parameterPolynomial eta) (amp eta) t := by
    let g : ℝ → ℝ := fun t ↦ Real.exp t * axial c amp (t, eta)
    have hg : Continuous g := Real.continuous_exp.mul (axial_radial_contDiff c amp eta).continuous
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) 0 c.pulseStart)
      (hg.intervalIntegrable (μ := volume) c.pulseStart (c.pulseStart + y))
    have hshift := intervalIntegral.integral_comp_add_left (a := 0) (b := y) g c.pulseStart
    simp only [add_zero] at hshift
    have hpart : (∫ t in c.pulseStart..c.pulseStart + y, g t) =
        (momentScale c 0 * shape eta) *
          ∫ t in (0 : ℝ)..y, Real.exp (decay c * t) *
              forcing c (parameterPolynomial eta) (amp eta) t := by
      rw [← hshift, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hy] at ht
      have h := mass_integrand_pulse c amp eta (y := c.pulseStart + t) (by linarith [ht.1])
      rw [add_sub_cancel_left, radialPulse_exp, ← forcing_eq_pulseRatio] at h
      have hdecay : c.exponents 0 + 1 = decay c := by norm_num [Parameters.exponents, decay]; ring
      rwa [hdecay] at h
    change (4 * eta + ∫ t in (0 : ℝ)..c.pulseStart + y, g t) =
      (4 * eta + ∫ t in (0 : ℝ)..c.pulseStart, g t) + _
    rw [← hadd, hpart]
    ring
  have pulse_denominator (c : Parameters) (eta : ℝ) {y : ℝ} (hy : 0 ≤ y) :
      Real.exp (c.pulseStart + y) * angular c.P c.dropLength c.lam (c.pulseStart + y, eta) =
        (momentScale c 0 * shape eta) * Real.exp (decay c * y) := by
    rw [angular_pulse c eta (by linarith), add_sub_cancel_left, Real.exp_add]
    have he : Real.exp y * Real.exp (-(1 / 2 + c.lam) * y) = Real.exp (decay c * y) := by
      rw [← Real.exp_add, decay]
      ring_nf
    norm_num only [momentScale, ite_eq_left rfl]
    simp only [ite_true]
    rw [← he]
    ring
  have convolution_eq_weighted (β : ℝ) (f : ℝ → ℝ) (y : ℝ) :
      convolution β f y = Real.exp (-β * y) * ∫ t in (0 : ℝ)..y, Real.exp (β * t) * f t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [kernel]
    rw [show -β * (y - t) = -β * y + β * t by ring, Real.exp_add]
    ring
  have hs : momentScale c 0 * shape eta ≠ 0 :=
    ne_of_gt (mul_pos (momentScale_pos c 0) (shape_pos eta))
  have hpre := normalized_mass_prefix c amp eta
  have hd0 := pulse_denominator c eta (y := 0) le_rfl
  simp only [add_zero, mul_zero, Real.exp_zero, mul_one] at hd0
  rw [hd0] at hpre
  have hpre' : massMoment c amp eta c.pulseStart =
      (prefixCoefficient c 0 * parameterPolynomial eta) * (momentScale c 0 * shape eta) := by
    apply (div_eq_iff hs).mp
    simpa only [parameterPolynomial, mul_assoc] using hpre
  rw [normalizedLag, massMoment_pulse c amp eta hy, pulse_denominator c eta hy, hpre',
    affineLag, lag, convolution_eq_weighted]
  rw [neg_mul, Real.exp_neg]
  field_simp [(momentScale_pos c 0).ne', (shape_pos eta).ne']

/-- Derivatives of the forcing are affine in `(q, A)`. -/
theorem forcing_jet_decomposition (c : Parameters) (q A : ℝ) (k : ℕ) (y : ℝ) :
    iteratedDeriv k (forcing c q A) y =
      q * iteratedDeriv k (forcing c 1 0) y + A * iteratedDeriv k (forcing c 0 1) y := by
  rw [forcing_jet_formula, forcing_jet_formula, forcing_jet_formula,
    affineProfile_jet_decomposition c q A k y]
  ring

/-- The lag is affine in `(q, A)`. -/
private theorem affineLag_decomposition (c : Parameters) (q A y : ℝ) :
    affineLag c q A y = q * affineLag c 1 0 y + A * affineLag c 0 1 y := by
  have convolution_linear (β q A y : ℝ) {f g : ℝ → ℝ}
      (hf : Continuous f) (hg : Continuous g) :
      convolution β (fun t ↦ q * f t + A * g t) y =
        q * convolution β f y + A * convolution β g y := by
    have heq : (fun t ↦ kernel β y t * (q * f t + A * g t)) =
        (fun t ↦ q * (kernel β y t * f t) + A * (kernel β y t * g t)) := by grind
    unfold convolution
    rw [heq, intervalIntegral.integral_add
      ((continuous_const.fun_mul ((kernel_continuous β y).fun_mul hf)).intervalIntegrable 0 y)
      ((continuous_const.fun_mul ((kernel_continuous β y).fun_mul hg)).intervalIntegrable 0 y),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hF : forcing c q A = fun t ↦ q * forcing c 1 0 t + A * forcing c 0 1 t := by
    funext t
    simpa only [iteratedDeriv_zero] using forcing_jet_decomposition c q A 0 t
  simp only [affineLag, lag]
  rw [hF, convolution_linear (decay c) q A y
    (forcing_contDiff c 1 0).continuous (forcing_contDiff c 0 1).continuous]
  ring

/-- The `η`-derivative of `m` is the lag with coefficients `(1 + 3η², Amp')`. -/
theorem normalizedLag_eta_hasDerivAt (c : Parameters) {amp : ℝ → ℝ} {eta amp' : ℝ}
    (ha : HasDerivAt amp amp' eta) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (fun t ↦ normalizedLag c amp t y)
      (affineLag c (1 + 3 * eta ^ 2) amp' y) eta := by
  have affineLag_eta_hasDerivAt (c : Parameters) {amp : ℝ → ℝ} {eta amp' : ℝ}
      (ha : HasDerivAt amp amp' eta) (y : ℝ) :
      HasDerivAt (fun t ↦ affineLag c (parameterPolynomial t) (amp t) y)
        (affineLag c (1 + 3 * eta ^ 2) amp' y) eta := by
    have hF : (fun t ↦ affineLag c (parameterPolynomial t) (amp t) y) =
        (fun t ↦ parameterPolynomial t * affineLag c 1 0 y + amp t * affineLag c 0 1 y) := by
      funext t
      exact affineLag_decomposition c _ _ y
    rw [hF, affineLag_decomposition c (1 + 3 * eta ^ 2) amp' y]
    exact ((parameterPolynomial_hasDerivAt eta).mul_const _).add (ha.mul_const _)
  exact (affineLag_eta_hasDerivAt c ha y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun t ↦ normalizedLag_eq_affineLag c amp t hy))

/-- The remainder of (A.28) for affine coefficients `(q, A)`. -/
private noncomputable def affineError (c : Parameters) (q A y : ℝ) : ℝ :=
  affineLag c q A y - (forcing c q A y / decay c - deriv (forcing c q A) y / decay c ^ 2 +
    (prefixCoefficient c 0 * q) * Real.exp (-decay c * y))

/-- The pulse ratio in the rescaled coordinate `ξ = λ y`. -/
noncomputable def scaledPulse (c : Parameters) (amp : ℝ → ℝ) (eta z : ℝ) : ℝ :=
  pulseRatio c amp (z / c.lam, eta)

/-- `λ ∂_ξ` of the rescaled pulse is `∂_y` of the pulse ratio. -/
theorem scaledPulse_deriv (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) :
    c.lam * deriv (scaledPulse c amp eta) (c.lam * y) =
      deriv (fun t ↦ pulseRatio c amp (t, eta)) y := by
  have hF : (fun t ↦ pulseRatio c amp (t, eta)) =
      forcing c (parameterPolynomial eta) (amp eta) := by
    funext t
    exact (forcing_eq_pulseRatio c amp eta t).symm
  have hf := forcing_contDiff c (parameterPolynomial eta) (amp eta)
  have hc : HasDerivAt (scaledPulse c amp eta)
      (deriv (forcing c (parameterPolynomial eta) (amp eta)) y / c.lam) (c.lam * y) := by
    have hscaled : scaledPulse c amp eta =
        fun z ↦ forcing c (parameterPolynomial eta) (amp eta) (z / c.lam) := by
      funext z
      exact (forcing_eq_pulseRatio c amp eta (z / c.lam)).symm
    rw [hscaled]
    have h := ((hf.differentiable (by simp) ((c.lam * y) / c.lam)).hasDerivAt).comp (c.lam * y)
      ((hasDerivAt_id (c.lam * y)).div_const c.lam)
    simpa only [Function.comp_def, id_eq, mul_div_cancel_left₀ y c.lam_pos.ne', one_div,
      mul_inv_rev, mul_one, one_mul, div_eq_mul_inv] using h
  rw [hc.deriv, hF]
  field_simp [c.lam_pos.ne']

/-- The remainder `m - (R_b/β - λ ∂_ξ R_b / β²)` of (A.28), including the initial memory. -/
@[expose] noncomputable def fullError (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  normalizedLag c amp eta y - (pulseRatio c amp (y, eta) / decay c -
    c.lam * deriv (scaledPulse c amp eta) (c.lam * y) / decay c ^ 2)

/-- By (A.14) the initial memory `m(0) e^{-βy}` is `O(λ²)`. -/
theorem initial_memory_bound (c : Parameters)
    (hwait : c.wait = 60 * Real.log (1 / c.lam)) (hsmall : c.lam ≤ 1 / 120)
    (q : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    |(prefixCoefficient c 0 * q) * Real.exp (-decay c * y)| ≤
      prefixBound c.P c.m 0 * |q| * c.lam ^ 2 := by
  have hp := prefixCoefficient_small c hwait hsmall 0
  have he : Real.exp (-decay c * y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (decay_pos c).le) hy)
  have hpow : c.lam ^ 29 ≤ c.lam ^ 2 :=
    pow_le_pow_of_le_one c.lam_pos.le (by linarith [c.lam_lt]) (by norm_num)
  have hP := prefixBound_pos c.P_pos c.m 0
  calc
    _ = |prefixCoefficient c 0| * |q| * Real.exp (-decay c * y) := by norm_num
    _ ≤ (prefixBound c.P c.m 0 * c.lam ^ 29) * |q| * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hp (abs_nonneg q)) he
        (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg hP.le (pow_nonneg c.lam_pos.le _)) (abs_nonneg q))
    _ ≤ prefixBound c.P c.m 0 * |q| * c.lam ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (prefixBound_pos c.P_pos c.m 0).le (abs_nonneg q))
      nlinarith

/-- The constant bounding the full remainder and its `η`-derivative by `C λ²`. -/
noncomputable def fullLagBound (P m : ℝ) : ℝ := 5 * lagBound P m + 4 * prefixBound P m 0

/-- The full lag constant is positive. -/
theorem fullLagBound_pos {P : ℝ} (hP : 0 < P) (m : ℝ) : 0 < fullLagBound P m := by
  have h₁ := lagBound_pos hP m
  have h₂ := prefixBound_pos hP m 0
  dsimp [fullLagBound]
  linarith

/-- A common explicit constant bounds the lag error and its first
parameter derivative on the full nonnegative pulse-time half-line. -/
theorem fullError_bounds_of_amplitude_bounds (c : Parameters)
    (hwait : c.wait = 60 * Real.log (1 / c.lam)) (hsmall : c.lam ≤ 1 / 120)
    {amp : ℝ → ℝ} {eta amp' : ℝ} (ha : HasDerivAt amp amp' eta)
    (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hamp' : |amp'| ≤ 1)
    {y : ℝ} (hy : 0 ≤ y) :
    |fullError c amp eta y| ≤ fullLagBound c.P c.m * c.lam ^ 2 ∧
      |deriv (fun t ↦ fullError c amp t y) eta| ≤ fullLagBound c.P c.m * c.lam ^ 2 := by
  have hL := lagBound_pos c.P_pos c.m
  have hP := prefixBound_pos c.P_pos c.m 0
  have hq := parameterPolynomial_bound heta
  have hq' : |1 + 3 * eta ^ 2| ≤ 4 := by cega
  have hF (t : ℝ) : fullError c amp t y = affineError c (parameterPolynomial t) (amp t) y +
      (prefixCoefficient c 0 * parameterPolynomial t) * Real.exp (-decay c * y) := by
    have hfun : (fun s ↦ pulseRatio c amp (s, t)) = forcing c (parameterPolynomial t) (amp t) :=
      funext fun s ↦ (forcing_eq_pulseRatio c amp t s).symm
    rw [fullError, scaledPulse_deriv, normalizedLag_eq_affineLag c amp t hy, hfun,
      ← forcing_eq_pulseRatio c amp t y, affineError]
    ring
  constructor
  · have hmain : |affineError c (parameterPolynomial eta) (amp eta) y| ≤
        lagBound c.P c.m * 4 * c.lam ^ 2 :=
      (affineLag_error c hsmall _ _ hy).trans (by gcongr; linarith)
    have hmemory : |(prefixCoefficient c 0 * parameterPolynomial eta) * Real.exp (-decay c * y)| ≤
        prefixBound c.P c.m 0 * 2 * c.lam ^ 2 :=
      (initial_memory_bound c hwait hsmall _ hy).trans (by gcongr)
    rw [hF]
    refine (abs_add_le _ _).trans ((add_le_add hmain hmemory).trans ?_)
    dsimp [fullLagBound]
    nlinarith [sq_nonneg c.lam]
  · -- The remainder is affine in `(q, A)`, so its `η`-derivative has coefficients
    -- `(1 + 3η², Amp')`.
    have hdec (q A : ℝ) :
        affineError c q A y = q * affineError c 1 0 y + A * affineError c 0 1 y := by
      have h₀ := forcing_jet_decomposition c q A 0 y
      have h₁ := forcing_jet_decomposition c q A 1 y
      simp only [iteratedDeriv_zero, iteratedDeriv_one] at h₀ h₁
      rw [affineError, affineError, affineError, affineLag_decomposition c q A y, h₀, h₁]
      ring
    have hD := (((parameterPolynomial_hasDerivAt eta).mul_const (affineError c 1 0 y)).add
      (ha.mul_const (affineError c 0 1 y))).add
      (((parameterPolynomial_hasDerivAt eta).const_mul (prefixCoefficient c 0)).mul_const
        (Real.exp (-decay c * y)))
    rw [← hdec] at hD
    rw [(hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      rw [hF, hdec (parameterPolynomial t) (amp t)]; rfl)).deriv]
    have hmain : |affineError c (1 + 3 * eta ^ 2) amp' y| ≤
        lagBound c.P c.m * 5 * c.lam ^ 2 :=
      (affineLag_error c hsmall _ _ hy).trans (by gcongr; linarith)
    have hmemory : |(prefixCoefficient c 0 * (1 + 3 * eta ^ 2)) * Real.exp (-decay c * y)| ≤
        prefixBound c.P c.m 0 * 4 * c.lam ^ 2 :=
      (initial_memory_bound c hwait hsmall _ hy).trans (by gcongr)
    refine (abs_add_le _ _).trans ((add_le_add hmain hmemory).trans_eq ?_)
    dsimp [fullLagBound]
    ring

end Pulse

end NavierStokes.PulseLag

end
