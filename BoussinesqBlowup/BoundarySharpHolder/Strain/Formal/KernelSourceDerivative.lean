import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ShiftedTail
import Upstream.PDEAtlas.Analysis.Calculus.Taylor.OddCauchy
import PDE.Fluid.Incompressible.HalfPlane.OriginTaylor
import PDE.Fluid.Incompressible.HalfPlane.WeightedStreamBounds
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
import Mathlib.Analysis.Complex.OperatorNorm
import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoffBounds

/-!
# Differentiating the physical four-image velocity kernel in the source

## Motivation
Which derivative estimate survives cancellation of the strain at the origin?

## The idea
Use the complex coordinate isometry. Both gradient components are real projections of two
odd Cauchy pairs. Their linear terms are exactly the strain correction; project the derivatives
of the two remaining cubic terms rather than bound derivatives of the individual images.

## Main results
* `hasFDerivAt_originCorrectedKernel_le` (all separated sources in the quadrant): a source
  derivative bound for each undifferentiated component, including evaluation on the wall.

* `exists_smooth_shell_kernel` (same components): a regular representative beyond the poles.

## Relations
Uses `Complex.exists_hasDerivAt_oddCauchyRemainder_le` and the complex four-image identities.

## What stays open
This is not integration by parts against the actual stream, nor a differentiated velocity row.
-/

noncomputable section

open Complex GreenFunction IncompressibleFlow PotentialTheory.Planar SobolevSpace Filter Topology
open scoped ComplexConjugate

namespace Boussinesq.BoundaryBlowup

local notation "coord" => (orthonormalBasisOneI.repr.symm : ℝ^2 ≃ₗᵢ[ℝ] ℂ)

private theorem velocity_complex_forms (x : ℝ^2) {y : ℝ^2} (hy : y ∈ quadrant) :
    let A := oddCauchyRemainder (coord x) (coord y)
    let B := oddCauchyRemainder (conj (coord x)) (coord y)
    originCorrectedKernel .u x y = -(1 / (2 * Real.pi)) * (A + B).im ∧
      originCorrectedKernel .v x y = -(1 / (2 * Real.pi)) * (A - B).re := by
  have hneg : symmetrizedKernel (velocityKernel .u) x y =
      -symmetrizedKernel (gradientKernel 1) x y := by
    simp only [symmetrizedKernel, velocityKernel]; ring
  have hstrain : strainKernel y = -(1 / (2 * coord y ^ 2)).im := by
    rw [← hessianKernel_zero_one_eq_neg_im, hessianKernel_zero_one, strainKernel]
  have hhalf : (1 / (2 * coord y ^ 2)) = ((1 / 2 : ℝ) : ℂ) * (coord y ^ 2)⁻¹ := by
    push_cast; rw [one_div, mul_inv_rev]; ring
  simp only [originCorrectedKernel, truncatedStrainKernel, ite_eq_left (hy.1.le.trans
    (le_max_left ..)), originCoefficient, hneg, show velocityKernel .v = gradientKernel 0 by rfl,
    symmetrizedKernel_gradientKernel_one_eq, symmetrizedKernel_gradientKernel_zero_eq,
    hstrain, hhalf, im_ofReal_mul, oddCauchyRemainder, div_eq_mul_inv]
  simp only [add_im, sub_im, add_re, sub_re, mul_im, mul_re, conj_im,
    conj_re, orthonormalBasisOneI_repr_symm_re, orthonormalBasisOneI_repr_symm_im]
  norm_num; constructor <;> field_simp <;> ring

/-- Differentiating in the source (not in the evaluation point) gains a fifth inverse power
of the radius. The quadrant is open, so no derivative of a square cutoff on an axis is used. -/
theorem hasFDerivAt_originCorrectedKernel_le {f : VelocityComponent} (hf : f = .u ∨ f = .v)
    {x y : ℝ^2} (hy : y ∈ quadrant) (hd : 2 * ‖x‖ ≤ ‖y‖) :
    ∃ L : ℝ^2 →L[ℝ] ℝ, HasFDerivAt (originCorrectedKernel f x) L y ∧
      ‖L‖ ≤ 16 / Real.pi * ‖x‖ ^ 3 / ‖y‖ ^ 5 := by
  have hY : coord y ≠ 0 := norm_pos_iff.mp (by
    simpa only [LinearIsometryEquiv.norm_map] using norm_pos_of_mem_quadrant hy)
  obtain ⟨a, ha, ba⟩ := exists_hasDerivAt_oddCauchyRemainder_le (center := coord x) hY
    (by simpa only [LinearIsometryEquiv.norm_map] using hd)
  obtain ⟨b, hb, bb⟩ := exists_hasDerivAt_oddCauchyRemainder_le (center := conj (coord x)) hY
    (by simpa only [norm_conj, LinearIsometryEquiv.norm_map] using hd)
  simp only [norm_conj, LinearIsometryEquiv.norm_map] at ba bb
  have core (g : ℂ → ℂ) (d : ℂ) (hg : HasDerivAt g d (coord y)) (p : ℂ →L[ℝ] ℝ)
      (hp : ‖p‖ = 1) (hd' : ‖d‖ ≤ 32 * ‖x‖ ^ 3 / ‖y‖ ^ 5)
      (he : originCorrectedKernel f x =ᶠ[𝓝 y] fun z ↦ -(1 / (2 * Real.pi)) * p (g (coord z))) :
      ∃ L : ℝ^2 →L[ℝ] ℝ, HasFDerivAt (originCorrectedKernel f x) L y ∧
        ‖L‖ ≤ 16 / Real.pi * ‖x‖ ^ 3 / ‖y‖ ^ 5 := by
    let D := (ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ
    let C := (coord).toContinuousLinearEquiv.toContinuousLinearMap
    have hD : HasFDerivAt g D (coord y) := hg.hasFDerivAt.restrictScalars ℝ
    have hp' := (p.hasFDerivAt.comp y (hD.comp y C.hasFDerivAt)).const_mul (-(1/(2*Real.pi)))
    refine ⟨_, hp'.congr_of_eventuallyEq he, ?_⟩
    have hC : ‖C‖ = 1 := (coord).toLinearIsometry.norm_toContinuousLinearMap
    have hn : ‖D‖ = ‖d‖ := by simp [D]
    have h := (p.opNorm_comp_le (D.comp C)).trans (mul_le_mul_of_nonneg_left
      (D.opNorm_comp_le C) (norm_nonneg _))
    rw [hp, hC, hn, one_mul, mul_one] at h
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (h.trans hd') (by positivity)).trans_eq (by ring)
  rcases hf with rfl | rfl
  · refine core _ _ (ha.add hb) imCLM imCLM_norm ((norm_add_le ..).trans ?_) ?_
    · exact (add_le_add ba bb).trans_eq (by ring)
    · filter_upwards [isOpen_quadrant.mem_nhds hy] with z hz using (velocity_complex_forms x hz).1
  · refine core _ _ (ha.sub hb) reCLM reCLM_norm ((norm_sub_le ..).trans ?_) ?_
    · exact (add_le_add ba bb).trans_eq (by ring)
    · filter_upwards [isOpen_quadrant.mem_nhds hy] with z hz using (velocity_complex_forms x hz).2

open SobolevSpace.Approximation

private theorem smooth_pair_off {w : ℂ} {y : ℝ^2} (h : ‖w‖ < ‖y‖) :
    ContDiffAt ℝ 1 (fun z : ℝ^2 ↦ oddCauchyRemainder w (coord z)) y := by
  have h' : ‖w‖ < ‖coord y‖ := by simpa only [LinearIsometryEquiv.norm_map] using h
  have h₁ := sub_ne_zero.mpr (fun he : w = coord y ↦ h'.ne (congrArg norm he))
  have h₂ := sub_ne_zero.mpr (fun he : -w = coord y ↦
    h'.ne ((norm_neg _).symm.trans (congrArg norm he)))
  have h₃ := pow_ne_zero 2 (norm_pos_iff.mp ((norm_nonneg _).trans_lt h'))
  have hc : ContDiffAt ℝ 1 (coord : ℝ^2 → ℂ) y :=
    (coord).toContinuousLinearEquiv.contDiff.contDiffAt
  simp only [oddCauchyRemainder, div_eq_mul_inv, one_mul]
  exact (((contDiffAt_const.sub hc).inv h₁).sub ((contDiffAt_const.sub hc).inv h₂)).add
    (contDiffAt_const.mul ((hc.pow 2).inv h₃))

/-- The physical origin-corrected kernel has a global regular representative on any exterior
region separated from the poles. This preserves the source derivative on the shell. -/
theorem exists_smooth_shell_kernel {f : VelocityComponent} (hf : f = .u ∨ f = .v)
    {R : ℝ} {x : ℝ^2} (hR : ‖x‖ < R) :
    ∃ K : ℝ^2 → ℝ, ContDiff ℝ 1 K ∧
      ∀ y ∈ quadrant, 2 * R ≤ ‖y‖ → K y = originCorrectedKernel f x y := by
  have hr : 0 < R := (norm_nonneg x).trans_lt hR
  let expr := fun y ↦ if f = .u then
    (oddCauchyRemainder (coord x) (coord y) + oddCauchyRemainder (conj (coord x)) (coord y)).im
    else (oddCauchyRemainder (coord x) (coord y) - oddCauchyRemainder (conj (coord x)) (coord y)).re
  let K := fun y : ℝ^2 ↦ (1 - radialCutoff R y) * (-(1/(2*Real.pi)) * expr y)
  refine ⟨K, contDiff_iff_contDiffAt.mpr (fun y ↦ ?_), fun y hy hd ↦ ?_⟩
  · by_cases hinner : ‖y‖ < R
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hinner] with z hz
      simp only [K, radialCutoff_eq_one hr hz.le, sub_self, zero_mul]
    · have hlt : ‖x‖ < ‖y‖ := hR.trans_le (le_of_not_gt hinner)
      have ha := smooth_pair_off (w := coord x) (y := y) (by
        simpa only [LinearIsometryEquiv.norm_map] using hlt)
      have hb := smooth_pair_off (w := conj (coord x)) (y := y) (by
        simpa only [norm_conj, LinearIsometryEquiv.norm_map] using hlt)
      have hd : ContDiffAt ℝ 1 expr y := by
        rcases hf with rfl | rfl
        · exact imCLM.contDiff.contDiffAt.comp y (ha.add hb)
        · exact reCLM.contDiff.contDiffAt.comp y (ha.sub hb)
      exact (contDiffAt_const.sub ((radialCutoff_contDiff R).of_le (by simp)).contDiffAt).mul
        (contDiffAt_const.mul hd)
  · have hz := radialCutoff_eq_zero_of_le_norm hr hd
    rcases hf with rfl | rfl
    · simpa [K, hz, expr] using (velocity_complex_forms x hy).1.symm
    · simpa [K, hz, expr] using (velocity_complex_forms x hy).2.symm

end Boussinesq.BoundaryBlowup
