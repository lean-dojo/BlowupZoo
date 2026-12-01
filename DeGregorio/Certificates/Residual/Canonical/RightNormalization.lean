/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.Transfer
public import DeGregorio.Certificates.Residual.Quadrature.Normalized
public import Mathlib.Analysis.Calculus.DSlope

/-!
# Removing the right endpoint factor from the canonical residual

Use the globally `C¹` assembled Hermite function before compact extension. Its
value at ten is zero, as is the normalized transport. Their divided differences
are continuous at ten. Factoring these two zeros expresses the residual as
`(x-10) G(x)` with a continuous `G`, without differentiating the Hilbert transform
at the support boundary.

This proves ordinary integrability of `F²/(x-10)²` on the entire right half and
identifies it with the integral of `G²`. A numerical enclosure of `G` is still
needed to close that residual budget.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis CAS.Splines CAS.Continuum RationalInterval
open DeGregorio.Profiles
open scoped Topology

namespace DeGregorio.Certificates.Residual

/-- Evaluate the canonical residual using the `C¹` spline with polynomial tails. -/
def canonicalAssembledResidual (x : ℝ) : ℝ :=
  (Approximation.normalization exactSlopes + deriv (interpolatedVelocity exactSlopes) x) *
      (referenceInput exactSlopes).assembledEvaluator referenceMesh x -
    (Approximation.normalization exactSlopes * x + interpolatedVelocity exactSlopes x) *
      deriv ((referenceInput exactSlopes).assembledEvaluator referenceMesh) x

/-- The assembled residual is continuous, including both support endpoints. -/
private theorem continuous_canonicalAssembledResidual : Continuous canonicalAssembledResidual := by
  have hu := contDiff_one_interpolatedVelocity exactSlopes
  have hp := (referenceInput exactSlopes).contDiff_assembledEvaluator referenceMesh
  exact ((continuous_const.add hu.continuous_deriv_one).mul hp.continuous).sub
    (((continuous_const.mul continuous_id).add hu.continuous).mul hp.continuous_deriv_one)

/-- Interior equality also holds at mesh knots: both profiles use the shared first jets. -/
theorem canonicalResidual_eq_assembled {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    canonicalResidual x = canonicalAssembledResidual x := by
  have heq : interpolatedProfile exactSlopes =ᶠ[𝓝 x]
      (referenceInput exactSlopes).assembledEvaluator referenceMesh := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (referenceInput exactSlopes).compactOddProfile_eq_assembled referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
      (by simpa only [referenceMesh_endpoints.2] using Ioo_subset_Icc_self hy)
  unfold canonicalResidual canonicalAssembledResidual
  rw [heq.eq_of_nhds, heq.deriv_eq]

/-- The unweighted canonical residual square is integrable on its complete support half. -/
theorem intervalIntegrable_canonicalResidual_sq :
    IntervalIntegrable (fun x ↦ canonicalResidual x ^ 2) volume (0 : ℝ) 10 := by
  apply ((continuous_canonicalAssembledResidual.pow 2).intervalIntegrable _ _).congr_uIoo
  intro x hx
  rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 10)] at hx
  change canonicalAssembledResidual x ^ 2 = canonicalResidual x ^ 2
  rw [canonicalResidual_eq_assembled hx]

/-- A continuous extension of the right-normalized residual, formed before division. -/
def canonicalRightNormalizedResidual (x : ℝ) : ℝ :=
  (Approximation.normalization exactSlopes + deriv (interpolatedVelocity exactSlopes) x) *
      dslope ((referenceInput exactSlopes).assembledEvaluator referenceMesh) 10 x -
    dslope (fun y ↦ Approximation.normalization exactSlopes * y +
      interpolatedVelocity exactSlopes y) 10 x *
      deriv ((referenceInput exactSlopes).assembledEvaluator referenceMesh) x

/-- Both divided differences extend continuously because their numerators are `C¹`. -/
theorem continuous_canonicalRightNormalizedResidual :
    Continuous canonicalRightNormalizedResidual := by
  have hu := contDiff_one_interpolatedVelocity exactSlopes
  have hp := (referenceInput exactSlopes).contDiff_assembledEvaluator referenceMesh
  have hs {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (dslope g 10) :=
    continuousOn_univ.mp
      ((continuousOn_dslope (univ_mem : (univ : Set ℝ) ∈ 𝓝 10)).mpr
        ⟨hg.continuous.continuousOn, hg.differentiable_one 10⟩)
  exact ((continuous_const.add hu.continuous_deriv_one).mul (hs hp)).sub
    ((hs ((contDiff_const.mul contDiff_id).add hu)).mul hp.continuous_deriv_one)

/-- The support value and transport normalization supply an exact factor at ten. -/
private theorem canonicalAssembledResidual_eq_rightNormalized (x : ℝ) :
    canonicalAssembledResidual x = (x - 10) * canonicalRightNormalizedResidual x := by
  have hp : (referenceInput exactSlopes).assembledEvaluator referenceMesh 10 = 0 := by
    rw [← referenceMesh_endpoints.2,
      HermiteData.assembledEvaluator_knot _ _ (by norm_num)]
    exact (referenceInput_endpoints exactSlopes).2
  have hb : Approximation.normalization exactSlopes * 10 +
      interpolatedVelocity exactSlopes 10 = 0 := by
    unfold Approximation.normalization
    cas
  have hp' := sub_smul_dslope_of_zero hp x
  have hb' := sub_smul_dslope_of_zero
    (f := fun y ↦ Approximation.normalization exactSlopes * y +
      interpolatedVelocity exactSlopes y) (a := 10) hb x
  simp only [smul_eq_mul] at hp' hb'
  unfold canonicalAssembledResidual canonicalRightNormalizedResidual
  rw [← hp', ← hb']
  cas

/-- On the physical support interior, normalization removes exactly one boundary factor. -/
theorem canonicalResidual_eq_rightNormalized {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    canonicalResidual x = (x - 10) * canonicalRightNormalizedResidual x := by
  rw [canonicalResidual_eq_assembled hx, canonicalAssembledResidual_eq_rightNormalized]

/-- The entire IF2 integrand is an ordinary integrable function, including the endpoint cell. -/
theorem intervalIntegrable_canonicalResidual_rightWeighted_sq :
    IntervalIntegrable (fun x ↦ canonicalResidual x ^ 2 / (x - 10) ^ 2)
      volume (5 : ℝ) 10 := by
  have h := intervalIntegrable_normalizedResidualSquare
    (f := canonicalResidual) (g := canonicalRightNormalizedResidual)
    (X := ⟨⟨5, 10⟩, by norm_num⟩) (k := 1) (z := 10)
    (Or.inr (by norm_num)) continuous_canonicalRightNormalizedResidual.continuousOn
    (fun x hx ↦ by
      simpa only [pow_one] using
        canonicalResidual_eq_rightNormalized
          ⟨(by norm_num : (0 : ℝ) < 5).trans hx.1, hx.2⟩)
  simpa only [Rat.cast_ofNat, mul_one] using h

/-- The weighted integral equals the square integral of the continuous normalization. -/
theorem integral_canonicalResidual_rightWeighted_sq_eq_normalized :
    (∫ x in (5 : ℝ)..10, canonicalResidual x ^ 2 / (x - 10) ^ 2) =
      ∫ x in (5 : ℝ)..10, canonicalRightNormalizedResidual x ^ 2 := by
  apply intervalIntegral.integral_congr_uIoo
  intro x hx
  rw [uIoo_of_le (by norm_num : (5 : ℝ) ≤ 10)] at hx
  simpa only [mul_one] using normalizedResidualSquare_eq (k := 1) hx.2.ne
    (by
      simpa only [pow_one] using canonicalResidual_eq_rightNormalized
        ⟨(by norm_num : (0 : ℝ) < 5).trans hx.1, hx.2⟩)

end DeGregorio.Certificates.Residual
