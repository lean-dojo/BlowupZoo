/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.Continuous
public import DeGregorio.Certificates.Residual.Canonical.RightNormalization
public import PDE.Analysis.Fourier.HilbertTransform.InteriorBounds
public import PDE.Spaces.Sobolev.Inequalities.Hardy.PrimitiveDomain

/-!
# Square integrability of the left-normalized canonical residual

Subtract the velocity's linear term at zero before dividing. The Hilbert
quotient isometry gives `(U' - U'(0))/x` in `L²`; the singular Hardy theorem
then gives `(U - x U'(0))/x²` in `L²` on every finite positive interval.
The remaining factor `(H - x H')/x²` is bounded because the assembled
canonical spline is `C²`. Thus `F²/x⁴` is integrable on the full left half.

This argument requires no pointwise second derivative of the Hilbert transform
at zero. It supplies the endpoint domain and exact normalized integral identity,
not a numerical upper bound for IF1.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis CAS.Splines
open DeGregorio.Profiles
open scoped Topology ENNReal

namespace DeGregorio.Certificates.Residual

/-- The profile part left after cancellation of its linear jet. -/
def canonicalOriginProfileRemainder (x : ℝ) : ℝ :=
  ((referenceInput exactSlopes).assembledEvaluator referenceMesh x -
    x * deriv ((referenceInput exactSlopes).assembledEvaluator referenceMesh) x) / x ^ 2

/-- The profile remainder is bounded on each finite positive interval.
The mean value estimate retains the factor `x` in its derivative. -/
private theorem memLp_canonicalOriginProfileRemainder (L : ℝ) (p : ℝ≥0∞) :
    MemLp canonicalOriginProfileRemainder p (volume.restrict (Ioo 0 L)) := by
  let H := (referenceInput exactSlopes).assembledEvaluator referenceMesh
  have hH : ContDiff ℝ 2 H :=
    (referenceInput exactSlopes).contDiff_two_assembledEvaluator referenceMesh
      c2SlopeEquations_exactSlopes
  have hH' : ContDiff ℝ 1 (deriv H) := hH.deriv'
  have hH0 : H 0 = 0 := by
    have h := (referenceInput exactSlopes).assembledEvaluator_knot referenceMesh (by norm_num) 0
    rw [referenceMesh_endpoints.1] at h
    exact h.trans (referenceInput_endpoints exactSlopes).1
  let g : ℝ → ℝ := fun x ↦ H x - x * deriv H x
  have hd (x : ℝ) : HasDerivAt g (-x * deriv (deriv H) x) x := by
    have h := (hH.differentiable (by norm_num) x).hasDerivAt.sub
      ((hasDerivAt_id x).mul (hH'.differentiable_one x).hasDerivAt)
    simp only [id_eq] at h
    convert h using 1 <;> cas
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) L) hH'.continuous_deriv_one.continuousOn
  apply MemLp.of_bound
    (((hH.continuous.sub (continuous_id.mul hH'.continuous)).measurable.div
      (measurable_id.pow_const 2)).aestronglyMeasurable) M
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hb := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (hd y).hasDerivWithinAt)
    (C := x * M) (fun y hy ↦ by
      rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hy.1]
      exact mul_le_mul hy.2 (hM y ⟨hy.1, hy.2.trans hx.2.le⟩)
        (norm_nonneg _) hx.1.le)
    ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩
  have hbound : ‖g x‖ ≤ M * x ^ 2 := by
    simpa only [g, hH0, zero_mul, sub_zero, Real.norm_eq_abs,
      abs_of_pos hx.1, mul_assoc, ← pow_two, mul_comm x M] using hb
  change ‖g x / x ^ 2‖ ≤ M
  rw [norm_div, Real.norm_eq_abs (x ^ 2), abs_of_nonneg (sq_nonneg x)]
  exact (div_le_iff₀ (sq_pos_of_pos hx.1)).mpr hbound

/-- The origin-subtracted first velocity quotient belongs to `L²` on the whole line. -/
private theorem memLp_canonicalOriginVelocityGradient :
    MemLp (fun x ↦ (deriv (interpolatedVelocity exactSlopes) x -
      deriv (interpolatedVelocity exactSlopes) 0) / x) 2 volume := by
  have h := (isHilbertPair_div_sub
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec
    (hasCompactSupport_interpolatedProfile exactSlopes)
    (odd_interpolatedProfile exactSlopes).map_zero).memLp_right
  simpa only [(hasDerivAt_interpolatedVelocity exactSlopes _).deriv, sub_zero] using h

/-- Hardy supplies the second velocity quotient on every finite positive interval. -/
private theorem memLp_canonicalOriginVelocityRemainder (L : ℝ) (hL : 0 < L) :
    MemLp (fun x ↦ (interpolatedVelocity exactSlopes x -
      deriv (interpolatedVelocity exactSlopes) 0 * x) / x ^ 2)
      2 (volume.restrict (Ioo 0 L)) := by
  apply SobolevSpace.Hardy.memLp_primitive_div_pow (k := 1) (by norm_num)
    (fun x ↦ ?_) (by simp [interpolatedVelocity_zero])
    (by simpa only [pow_one] using memLp_canonicalOriginVelocityGradient) hL
  exact (contDiff_one_interpolatedVelocity exactSlopes).differentiable_one x |>.hasDerivAt.sub
    (hasDerivAt_const_mul _)

/-- The canonical residual divided by `x²`, formed from three integrable terms. -/
def canonicalLeftNormalizedResidual (x : ℝ) : ℝ :=
  ((deriv (interpolatedVelocity exactSlopes) x -
      deriv (interpolatedVelocity exactSlopes) 0) / x) *
      dslope ((referenceInput exactSlopes).assembledEvaluator referenceMesh) 0 x -
    ((interpolatedVelocity exactSlopes x -
      deriv (interpolatedVelocity exactSlopes) 0 * x) / x ^ 2) *
      deriv ((referenceInput exactSlopes).assembledEvaluator referenceMesh) x +
    (Approximation.normalization exactSlopes + deriv (interpolatedVelocity exactSlopes) 0) *
      canonicalOriginProfileRemainder x

/-- The origin cancellation removes two powers of the coordinate exactly. -/
theorem canonicalResidual_eq_leftNormalized {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    canonicalResidual x = x ^ 2 * canonicalLeftNormalizedResidual x := by
  have hH0 : (referenceInput exactSlopes).assembledEvaluator referenceMesh 0 = 0 := by
    have h := (referenceInput exactSlopes).assembledEvaluator_knot referenceMesh (by norm_num) 0
    rw [referenceMesh_endpoints.1] at h
    exact h.trans (referenceInput_endpoints exactSlopes).1
  have hs := sub_smul_dslope_of_zero hH0 x
  simp only [sub_zero, smul_eq_mul] at hs
  rw [canonicalResidual_eq_assembled hx]
  unfold canonicalAssembledResidual canonicalLeftNormalizedResidual canonicalOriginProfileRemainder
  rw [← hs]
  cas using hx.1.ne'

/-- All three normalized terms are in `L²`; this is an unconditional endpoint domain result. -/
theorem memLp_canonicalLeftNormalizedResidual (L : ℝ) (hL : 0 < L) :
    MemLp canonicalLeftNormalizedResidual 2 (volume.restrict (Ioo 0 L)) := by
  have hH := (referenceInput exactSlopes).contDiff_assembledEvaluator referenceMesh
  have hs : Continuous (dslope ((referenceInput exactSlopes).assembledEvaluator referenceMesh) 0) :=
    continuousOn_univ.mp ((continuousOn_dslope (univ_mem : (univ : Set ℝ) ∈ 𝓝 0)).mpr
      ⟨hH.continuous.continuousOn, hH.differentiable_one 0⟩)
  exact ((memLp_canonicalOriginVelocityGradient.restrict _).fun_mul
    (hs.continuousOn.memLp_of_subset_isCompact
      (s := Icc (0 : ℝ) L) (p := ∞)
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self)).sub
      ((memLp_canonicalOriginVelocityRemainder L hL).fun_mul
        (hH.continuous_deriv_one.continuousOn.memLp_of_subset_isCompact
          (s := Icc (0 : ℝ) L) (p := ∞)
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self)) |>.add
    ((memLp_canonicalOriginProfileRemainder L 2).const_mul _)

/-- The complete IF1 integrand is integrable, including the singular origin cell. -/
theorem intervalIntegrable_canonicalResidual_leftWeighted_sq :
    IntervalIntegrable (fun x ↦ canonicalResidual x ^ 2 / x ^ 4) volume (0 : ℝ) 5 := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 5)).mpr
  apply (memLp_canonicalLeftNormalizedResidual 5 (by norm_num)).integrable_sq.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [canonicalResidual_eq_leftNormalized ⟨hx.1, hx.2.trans (by norm_num)⟩]
  cas using hx.1.ne'

/-- IF1 is exactly the ordinary square integral of the normalized residual. -/
theorem integral_canonicalResidual_leftWeighted_sq_eq_normalized :
    (∫ x in (0 : ℝ)..5, canonicalResidual x ^ 2 / x ^ 4) =
      ∫ x in (0 : ℝ)..5, canonicalLeftNormalizedResidual x ^ 2 := by
  apply intervalIntegral.integral_congr_uIoo
  intro x hx
  rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 5)] at hx
  change canonicalResidual x ^ 2 / x ^ 4 = canonicalLeftNormalizedResidual x ^ 2
  rw [canonicalResidual_eq_leftNormalized ⟨hx.1, hx.2.trans (by norm_num)⟩]
  cas using hx.1.ne'

end DeGregorio.Certificates.Residual
