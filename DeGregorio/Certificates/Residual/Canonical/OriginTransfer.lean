/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.IntegralEnergy
public import DeGregorio.Certificates.Residual.Canonical.OriginTransfer.ProfileBounds
public import DeGregorio.Certificates.Residual.Canonical.OriginTransfer.VelocityQuotients

/-!
# Transfer of the residual divided by the square of the origin coordinate

Expand the residual difference after subtracting each velocity's linear jet.
Every term then contains either the small profile error or an origin-subtracted
velocity error. The Hilbert quotient isometry and Hardy inequality control the
velocity errors in `L²`; first-panel curvature controls the profile cancellation.
No pointwise modulus for the second derivative of the Hilbert transform is needed.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis CAS.Splines
open DeGregorio.Profiles Approximation
open GlobalReplay (slopeError slopeError_pos)

namespace DeGregorio.Certificates.Residual

local notation "Hc" =>
  HermiteData.assembledEvaluator (referenceInput GlobalReplay.candidateSlopes) referenceMesh
local notation "He" => HermiteData.assembledEvaluator (referenceInput exactSlopes) referenceMesh
local notation "uc" => interpolatedVelocity GlobalReplay.candidateSlopes
local notation "ue" => interpolatedVelocity exactSlopes

/-- The rational candidate residual divided by `x²`, with totalized value at zero.
Only its values at positive coordinates enter IF1. -/
def candidateLeftNormalizedResidual (x : ℝ) : ℝ :=
  ((candidateNormalization + deriv uc x) * Hc x -
    (candidateNormalization * x + uc x) * deriv Hc x) / x ^ 2

/-- The normalized candidate is the same panel residual used by quadrature. -/
theorem candidateLeftNormalizedResidual_eq_panel (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    candidateLeftNormalizedResidual x = candidatePanelResidual i x / x ^ 2 := by
  simp only [candidateLeftNormalizedResidual, candidatePanelResidual,
    HermiteData.assembledEvaluator_eq_piece _ _ i hx,
    HermiteData.deriv_assembledEvaluator_eq_jet _ _ i hx, profilePanel,
    polynomialJet_succ, polynomialJet_zero]

/-- Totalized division preserves measurability of the assembled candidate residual. -/
private theorem measurable_candidateLeftNormalizedResidual :
    Measurable candidateLeftNormalizedResidual := by
  have hH := (referenceInput GlobalReplay.candidateSlopes).contDiff_assembledEvaluator referenceMesh
  have hu := contDiff_one_interpolatedVelocity GlobalReplay.candidateSlopes
  exact ((((continuous_const.add hu.continuous_deriv_one).mul hH.continuous).sub
    (((continuous_const.mul continuous_id).add hu.continuous).mul
      hH.continuous_deriv_one)).measurable.div (measurable_id.pow_const 2))

namespace OriginTransfer

/-- The error in the origin reaction coefficient retains the slope uncertainty. -/
private theorem abs_originCoefficient_error_le :
    |normalization exactSlopes - candidateNormalization + deriv velocityError 0| ≤
      6 * slopeError := by
  have hh := abs_hilbert_error_le (x := 0) (by norm_num)
  rw [← hilbertPV_profileError, ← (hasDerivAt_velocityError 0).deriv] at hh
  have hc := abs_normalization_error_le
  change |normalization exactSlopes - candidateNormalization| ≤ 3 * slopeError at hc
  exact (abs_add_le _ _).trans ((add_le_add hc hh).trans (by cas))

/-- The exact origin reaction coefficient has a coarse absolute bound. -/
private theorem abs_exact_originCoefficient_le :
    |normalization exactSlopes + deriv ue 0| ≤ 202 := by
  have hc : |candidateNormalization + deriv uc 0| ≤ 201 :=
    (abs_add_le _ _).trans ((add_le_add abs_candidateNormalization_le
      (abs_candidate_velocity_deriv_le (by norm_num))).trans (by norm_num))
  have hd : deriv velocityError 0 = deriv ue 0 - deriv uc 0 :=
    deriv_sub (hasDerivAt_interpolatedVelocity exactSlopes 0).differentiableAt
      (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes 0).differentiableAt
  have heq : normalization exactSlopes + deriv ue 0 =
      (candidateNormalization + deriv uc 0) +
        (normalization exactSlopes - candidateNormalization + deriv velocityError 0) := by
    rw [hd]
    cas
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add hc abs_originCoefficient_error_le).trans
    (by norm_num [slopeError,
    GlobalReplay.slopeError, GlobalReplay.residualBudget, GlobalReplay.denominator]))

/-- Six terms expose the small factors before estimating the origin quotient. -/
private theorem normalizedResidual_sub_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    canonicalLeftNormalizedResidual x - candidateLeftNormalizedResidual x =
      velocityGradient ue x * (assembledError x / x) +
      velocityGradient velocityError x * (Hc x / x) -
      velocityRemainder ue x * deriv assembledError x -
      velocityRemainder velocityError x * deriv Hc x +
      (normalization exactSlopes + deriv ue 0) *
        ((assembledError x - x * deriv assembledError x) / x ^ 2) +
      (normalization exactSlopes - candidateNormalization + deriv velocityError 0) *
        ((Hc x - x * deriv Hc x) / x ^ 2) := by
  have he := canonicalResidual_eq_leftNormalized hx
  rw [canonicalResidual_eq_assembled hx] at he
  have heq : canonicalLeftNormalizedResidual x = canonicalAssembledResidual x / x ^ 2 := by
    rw [he]
    cas using hx.1.ne'
  have hdH : deriv assembledError x = deriv He x - deriv Hc x :=
    deriv_sub
      ((referenceInput exactSlopes).contDiff_assembledEvaluator referenceMesh
        |>.differentiable_one x)
      ((referenceInput GlobalReplay.candidateSlopes).contDiff_assembledEvaluator referenceMesh
        |>.differentiable_one x)
  have hdU (y : ℝ) : deriv velocityError y = deriv ue y - deriv uc y :=
    deriv_sub (hasDerivAt_interpolatedVelocity exactSlopes y).differentiableAt
      (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes y).differentiableAt
  rw [heq]
  unfold candidateLeftNormalizedResidual canonicalAssembledResidual
    velocityGradient velocityRemainder
  rw [hdH, hdU x, hdU 0]
  simp only [assembledError, velocityError, Pi.sub_apply]
  cas using hx.1.ne'

/-- An integrable majorant for the square of the normalized residual error. -/
def squaredMajorant (x : ℝ) : ℝ :=
  8 * ((2 * slopeError) ^ 2 * velocityGradient ue x ^ 2 +
    4 * velocityGradient velocityError x ^ 2 +
    (2 * slopeError) ^ 2 * velocityRemainder ue x ^ 2 +
    4 * velocityRemainder velocityError x ^ 2 +
    (202 * 4800 * slopeError) ^ 2 + (6 * 3200 * slopeError) ^ 2)

/-- Squaring a bounded scalar factor leaves the other factor's square explicit. -/
private theorem mul_sq_le_of_abs_le (a : ℝ) {b M : ℝ} (hb : |b| ≤ M) :
    (a * b) ^ 2 ≤ a ^ 2 * M ^ 2 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg b).trans hb)).mpr hb)
    (sq_nonneg a)

/-- The six-term expansion needs only a coarse Cauchy--Schwarz constant. -/
private theorem six_term_sq_le (a b c d e f : ℝ) :
    (a + b - c - d + e + f) ^ 2 ≤
      8 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [add_sq_le (a := a) (b := b), add_sq_le (a := c) (b := d),
    add_sq_le (a := e) (b := f), add_sq_le (a := a + b) (b := -(c + d)),
    add_sq_le (a := a + b - (c + d)) (b := e + f),
    sq_nonneg e, sq_nonneg f]

/-- The checked profile bounds and origin coefficient errors control every positive coordinate. -/
private theorem normalizedResidual_sub_sq_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    (canonicalLeftNormalizedResidual x - candidateLeftNormalizedResidual x) ^ 2 ≤
      squaredMajorant x := by
  have h1 := mul_sq_le_of_abs_le (velocityGradient ue x) (abs_assembledError_div_le hx)
  have h2 := mul_sq_le_of_abs_le (velocityGradient velocityError x) (abs_candidate_div_le hx)
  have h3 := mul_sq_le_of_abs_le (velocityRemainder ue x)
    (abs_deriv_assembledError_le (Ioo_subset_Icc_self hx))
  have h4 := mul_sq_le_of_abs_le (velocityRemainder velocityError x)
    ((Convolution.abs_candidate_assembled_deriv_le (Ioo_subset_Icc_self hx)).trans
      (by norm_num : (501 / 500 : ℝ) ≤ 2))
  have h5 : ((normalization exactSlopes + deriv ue 0) *
      ((assembledError x - x * deriv assembledError x) / x ^ 2)) ^ 2 ≤
        (202 * 4800 * slopeError) ^ 2 := by
    have hb : |(normalization exactSlopes + deriv ue 0) *
        ((assembledError x - x * deriv assembledError x) / x ^ 2)| ≤
          202 * 4800 * slopeError := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul abs_exact_originCoefficient_le (abs_error_origin_remainder_le hx)
        (abs_nonneg _) (by norm_num)
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (by positivity [slopeError_pos.le])).mpr hb
  have h6 : ((normalization exactSlopes - candidateNormalization + deriv velocityError 0) *
      ((Hc x - x * deriv Hc x) / x ^ 2)) ^ 2 ≤ (6 * 3200 * slopeError) ^ 2 := by
    have hb : |(normalization exactSlopes - candidateNormalization + deriv velocityError 0) *
        ((Hc x - x * deriv Hc x) / x ^ 2)| ≤ 6 * 3200 * slopeError := by
      rw [abs_mul, show 6 * 3200 * slopeError = (6 * slopeError) * 3200 by cas]
      exact mul_le_mul abs_originCoefficient_error_le (abs_candidate_origin_remainder_le hx)
        (abs_nonneg _) (by positivity [slopeError_pos.le])
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (by positivity [slopeError_pos.le])).mpr hb
  rw [normalizedResidual_sub_eq hx]
  apply (six_term_sq_le _ _ _ _ _ _).trans
  unfold squaredMajorant
  nlinarith only [h1, h2, h3, h4, h5, h6]

/-- The six terms of the majorant are integrable on the first open interval. -/
private theorem integrable_squaredMajorant_terms :
    Integrable (fun x ↦ (2 * slopeError) ^ 2 * velocityGradient ue x ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 5)) ∧
      Integrable (fun x ↦ 4 * velocityGradient velocityError x ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 5)) ∧
      Integrable (fun x ↦ (2 * slopeError) ^ 2 * velocityRemainder ue x ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 5)) ∧
      Integrable (fun x ↦ 4 * velocityRemainder velocityError x ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 5)) ∧
      IntegrableOn (fun _ : ℝ ↦ (202 * 4800 * slopeError) ^ 2) (Ioo (0 : ℝ) 5) ∧
      IntegrableOn (fun _ : ℝ ↦ (6 * 3200 * slopeError) ^ 2) (Ioo (0 : ℝ) 5) :=
  ⟨(memLp_exact_velocityGradient.restrict (Ioo (0 : ℝ) 5)).integrable_sq.const_mul
      ((2 * slopeError) ^ 2),
    (memLp_error_velocityGradient.restrict (Ioo (0 : ℝ) 5)).integrable_sq.const_mul 4,
    memLp_exact_velocityRemainder.integrable_sq.const_mul ((2 * slopeError) ^ 2),
    memLp_error_velocityRemainder.integrable_sq.const_mul 4,
    integrableOn_const (by simp [Real.volume_Ioo]),
    integrableOn_const (by simp [Real.volume_Ioo])⟩

/-- All singular factors of the majorant have their domains from the quotient theorems. -/
private theorem integrableOn_squaredMajorant : IntegrableOn squaredMajorant (Ioo (0 : ℝ) 5) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := integrable_squaredMajorant_terms
  exact (((((h1.add h2).add h3).add h4).add h5).add h6).const_mul 8

/-- Exact rational arithmetic closes the complete origin-transfer budget. -/
private theorem integral_squaredMajorant_le :
    (∫ x in Ioo (0 : ℝ) 5, squaredMajorant x) ≤ 1 / 10 ^ 18 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := integrable_squaredMajorant_terms
  have hG : (∫ x in Ioo (0 : ℝ) 5, velocityGradient ue x ^ 2) ≤ 500 :=
    (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun x ↦ sq_nonneg _) memLp_exact_velocityGradient.integrable_sq).trans
        integral_exact_velocityGradient_sq_le
  have hE : (∫ x in Ioo (0 : ℝ) 5, velocityGradient velocityError x ^ 2) ≤
      320 * slopeError ^ 2 :=
    (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun x ↦ sq_nonneg _) memLp_error_velocityGradient.integrable_sq).trans
        integral_error_velocityGradient_sq_le
  have h12 := h1.add h2
  have h123 := h12.add h3
  have h1234 := h123.add h4
  have h12345 := h1234.add h5
  change Integrable (fun x : ℝ ↦ (_ : ℝ) + _) _ at h12 h123 h1234 h12345
  simp only [Pi.add_apply] at h123 h1234 h12345
  unfold squaredMajorant
  rw [integral_const_mul, integral_add h12345 h6, integral_add h1234 h5,
    integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
  simp only [integral_const_mul, setIntegral_const, smul_eq_mul]
  simp only [Real.volume_real_Ioo, sub_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 5)]
  calc
    _ ≤ 8 * ((2 * slopeError) ^ 2 * 500 + 4 * (320 * slopeError ^ 2) +
        (2 * slopeError) ^ 2 * 500 + 4 * (320 * slopeError ^ 2) +
        5 * (202 * 4800 * slopeError) ^ 2 + 5 * (6 * 3200 * slopeError) ^ 2) := by
      have hR := integral_exact_velocityRemainder_sq_le
      have hRE := integral_error_velocityRemainder_sq_le
      gcongr
    _ ≤ 1 / 10 ^ 18 := by norm_num [slopeError,
    GlobalReplay.slopeError, GlobalReplay.residualBudget, GlobalReplay.denominator]

end OriginTransfer

open OriginTransfer

/-- The normalized residual difference has a proved square-integrable domain at zero. -/
private theorem integrableOn_leftNormalizedResidual_sub_sq :
    IntegrableOn (fun x ↦ (canonicalLeftNormalizedResidual x -
      candidateLeftNormalizedResidual x) ^ 2) (Ioo (0 : ℝ) 5) := by
  apply integrableOn_squaredMajorant.mono'
  · exact ((memLp_canonicalLeftNormalizedResidual 5 (by norm_num)).aestronglyMeasurable.sub
      measurable_candidateLeftNormalizedResidual.aestronglyMeasurable).pow 2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_sq]
    exact normalizedResidual_sub_sq_le ⟨hx.1, hx.2.trans (by norm_num)⟩

/-- The candidate quotient is in `L²`, including the entire first open panel. -/
theorem memLp_candidateLeftNormalizedResidual :
    MemLp candidateLeftNormalizedResidual 2 (volume.restrict (Ioo (0 : ℝ) 5)) := by
  have he := memLp_canonicalLeftNormalizedResidual 5 (by norm_num)
  have hd : MemLp (fun x ↦ canonicalLeftNormalizedResidual x -
      candidateLeftNormalizedResidual x) 2 (volume.restrict (Ioo (0 : ℝ) 5)) :=
    (memLp_two_iff_integrable_sq
      (he.aestronglyMeasurable.sub
        measurable_candidateLeftNormalizedResidual.aestronglyMeasurable)).mpr
      integrableOn_leftNormalizedResidual_sub_sq
  convert he.sub hd using 1
  funext x
  simp only [Pi.sub_apply, sub_sub_cancel]

/-- Unconditional canonical/candidate transfer for IF1, with a squared error of at most `10⁻¹⁸`. -/
private theorem integral_leftNormalizedResidual_sub_sq_le :
    (∫ x in (0 : ℝ)..5, (canonicalLeftNormalizedResidual x -
      candidateLeftNormalizedResidual x) ^ 2) ≤ 1 / 10 ^ 18 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 5),
    integral_Ioc_eq_integral_Ioo]
  apply (integral_mono_ae integrableOn_leftNormalizedResidual_sub_sq
    integrableOn_squaredMajorant ?_).trans integral_squaredMajorant_le
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact normalizedResidual_sub_sq_le ⟨hx.1, hx.2.trans (by norm_num)⟩

/-- Young's inequality transfers any candidate IF1 budget with a chosen positive slack.
The slope-transfer error and both square-integrability domains are unconditional. -/
theorem integral_canonicalResidual_leftWeighted_sq_le_of_candidate {q η : ℝ}
    (hη : 0 < η)
    (hcandidate : (∫ x in (0 : ℝ)..5, candidateLeftNormalizedResidual x ^ 2) ≤ q) :
    (∫ x in (0 : ℝ)..5, canonicalResidual x ^ 2 / x ^ 4) ≤
      (1 + η) * q + (1 + η⁻¹) * (1 / 10 ^ 18) := by
  have he := integral_leftNormalizedResidual_sub_sq_le
  rw [integral_canonicalResidual_leftWeighted_sq_eq_normalized]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 5),
    integral_Ioc_eq_integral_Ioo] at hcandidate he ⊢
  exact integral_sq_le_of_difference hη
    (memLp_canonicalLeftNormalizedResidual 5 (by norm_num)).integrable_sq
    memLp_candidateLeftNormalizedResidual.integrable_sq
    integrableOn_leftNormalizedResidual_sub_sq hcandidate he


end DeGregorio.Certificates.Residual
