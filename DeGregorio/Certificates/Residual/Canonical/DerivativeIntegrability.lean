/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.Continuous
public import PDE.Analysis.Calculus.Deriv.ProductRules
public import PDE.Analysis.Fourier.HilbertTransform.RealPair.Sobolev.ClassicalDerivative
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalization

/-!
# The canonical residual derivative and its two square integrals

The Hilbert transform commutes with weak differentiation, so `U''` belongs to
`L²` even though the compact profile has slope jumps at its support endpoints.
Differentiating the residual cancels its two first-derivative products:
`F' = U'' H - (c x + U) H''` almost everywhere.

Both `H` and `c x + U` vanish at zero. Divided differences remove the factor
`x` without requiring a pointwise value of `U''` there. This proves integrability
of IF4 on `[0,5]` and IF5 on `[0,10]`, and supplies the almost-everywhere
derivative witness. The numerical upper bounds are proved in
`LeftDerivativeIntegral` and `Convolution.DerivativeIntegral`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis CAS.Splines
open DeGregorio.Profiles
open scoped Topology ENNReal

namespace DeGregorio.Certificates.Residual

/-- Compact Lipschitz vorticity gives a square-integrable second velocity derivative. -/
private theorem memLp_canonicalVelocity_secondDeriv :
    MemLp (deriv (deriv (interpolatedVelocity exactSlopes))) 2 volume :=
  (isHilbertPair_deriv_deriv_hilbertPVVelocity_of_lipschitzWith_compactSupport
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec
    (hasCompactSupport_interpolatedProfile exactSlopes)).memLp_right

/-- The continuous velocity gradient has its classical derivative almost everywhere. -/
private theorem ae_hasDerivAt_canonicalVelocity_deriv :
    ∀ᵐ x ∂volume, HasDerivAt (deriv (interpolatedVelocity exactSlopes))
      (deriv (deriv (interpolatedVelocity exactSlopes)) x) x := by
  have hq := (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec
  have hc := hasCompactSupport_interpolatedProfile exactSlopes
  have hp := isHilbertPair_interpolatedProfile exactSlopes
  obtain ⟨w, _hw, hd⟩ := hp.exists_hasWeakTimeDerivativeOn
    (Calculus.memLp_deriv_of_lipschitzWith_compactSupport hq hc 2)
    (Calculus.hasWeakTimeDerivativeOn_of_lipschitzWith_compactSupport hq hc)
  filter_upwards [hd.ae_hasDerivAt_of_continuous
    (contDiff_one_interpolatedVelocity exactSlopes).continuous_deriv_one] with x hx
  exact hx.differentiableAt.hasDerivAt

/-- The residual derivative after cancellation of the two mixed products. -/
def canonicalResidualDeriv (x : ℝ) : ℝ :=
  deriv (deriv (interpolatedVelocity exactSlopes)) x *
      (referenceInput exactSlopes).assembledEvaluator referenceMesh x -
    (Approximation.normalization exactSlopes * x + interpolatedVelocity exactSlopes x) *
      deriv (deriv ((referenceInput exactSlopes).assembledEvaluator referenceMesh)) x

/-- The cancellation formula differentiates the residual almost everywhere on its support. -/
private theorem ae_hasDerivAt_canonicalResidual :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 10),
      HasDerivAt canonicalResidual (canonicalResidualDeriv x) x := by
  have hH := (referenceInput exactSlopes).contDiff_two_assembledEvaluator
    referenceMesh c2SlopeEquations_exactSlopes
  have hU := contDiff_one_interpolatedVelocity exactSlopes
  filter_upwards [ae_restrict_le ae_hasDerivAt_canonicalVelocity_deriv,
    ae_restrict_mem measurableSet_Ioo] with x hx hxmem
  have heq : canonicalResidual =ᶠ[𝓝 x] canonicalAssembledResidual := by
    filter_upwards [Ioo_mem_nhds hxmem.1 hxmem.2] with y hy
    exact canonicalResidual_eq_assembled hy
  apply HasDerivAt.congr_of_eventuallyEq (f := canonicalAssembledResidual) _ heq
  have hB : HasDerivAt
      (fun y ↦ Approximation.normalization exactSlopes * y + interpolatedVelocity exactSlopes y)
      (Approximation.normalization exactSlopes + deriv (interpolatedVelocity exactSlopes) x) x := by
    convert
      ((hasDerivAt_id x).const_mul (Approximation.normalization exactSlopes)).add
        (hU.differentiable_one x).hasDerivAt using 1
    · rfl
    · simp only [mul_one]
  exact (hx.const_add (Approximation.normalization exactSlopes)).mul_sub_mul_cancel hB
    (hH.differentiable (by norm_num) x).hasDerivAt
    (hH.deriv'.differentiable_one x).hasDerivAt

/-- The cancellation formula is the ordinary derivative almost everywhere. -/
theorem deriv_canonicalResidual_ae :
    deriv canonicalResidual =ᵐ[volume.restrict (Ioo (0 : ℝ) 10)] canonicalResidualDeriv := by
  filter_upwards [ae_hasDerivAt_canonicalResidual] with x hx
  exact hx.deriv

/-- The residual derivative belongs to `L²` on every finite positive interval. -/
theorem memLp_canonicalResidualDeriv (L : ℝ) :
    MemLp canonicalResidualDeriv 2 (volume.restrict (Ioo 0 L)) := by
  have hH := (referenceInput exactSlopes).contDiff_two_assembledEvaluator
    referenceMesh c2SlopeEquations_exactSlopes
  have hU := contDiff_one_interpolatedVelocity exactSlopes
  have hB : Continuous (fun x : ℝ ↦ Approximation.normalization exactSlopes * x +
      interpolatedVelocity exactSlopes x) :=
    (continuous_const.mul continuous_id).add hU.continuous
  exact ((memLp_canonicalVelocity_secondDeriv.restrict _).fun_mul
    (hH.continuous.continuousOn.memLp_of_subset_isCompact
      (s := Icc (0 : ℝ) L) (p := ∞)
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self)).sub
      ((hB.continuousOn.memLp_of_subset_isCompact
        (s := Icc (0 : ℝ) L) (t := Ioo (0 : ℝ) L) (p := 2) (μ := volume)
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self).fun_mul
          (hH.deriv'.continuous_deriv_one.continuousOn.memLp_of_subset_isCompact
            (s := Icc (0 : ℝ) L) (p := ∞)
            isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self))

/-- The origin-normalized derivative uses continuous divided differences as multipliers. -/
def canonicalLeftNormalizedResidualDeriv (x : ℝ) : ℝ :=
  deriv (deriv (interpolatedVelocity exactSlopes)) x *
      dslope ((referenceInput exactSlopes).assembledEvaluator referenceMesh) 0 x -
    dslope (fun y ↦ Approximation.normalization exactSlopes * y +
      interpolatedVelocity exactSlopes y) 0 x *
      deriv (deriv ((referenceInput exactSlopes).assembledEvaluator referenceMesh)) x

/-- Both factors vanish at zero, including at exceptional points of the totalized derivative. -/
theorem canonicalResidualDeriv_eq_leftNormalized (x : ℝ) :
    canonicalResidualDeriv x = x * canonicalLeftNormalizedResidualDeriv x := by
  have hH0 : (referenceInput exactSlopes).assembledEvaluator referenceMesh 0 = 0 := by
    have h := (referenceInput exactSlopes).assembledEvaluator_knot referenceMesh (by norm_num) 0
    rw [referenceMesh_endpoints.1] at h
    exact h.trans (referenceInput_endpoints exactSlopes).1
  have hB0 : Approximation.normalization exactSlopes * 0 +
      interpolatedVelocity exactSlopes 0 = 0 := by
    simp only [mul_zero, interpolatedVelocity_zero, add_zero]
  have hH := sub_smul_dslope_of_zero hH0 x
  have hB := sub_smul_dslope_of_zero
    (f := fun y ↦ Approximation.normalization exactSlopes * y +
      interpolatedVelocity exactSlopes y) hB0 x
  simp only [sub_zero, smul_eq_mul] at hH hB
  unfold canonicalResidualDeriv canonicalLeftNormalizedResidualDeriv
  rw [← hH, ← hB]
  cas

/-- Dividing the residual derivative by one origin factor preserves `L²`. -/
theorem memLp_canonicalLeftNormalizedResidualDeriv (L : ℝ) :
    MemLp canonicalLeftNormalizedResidualDeriv 2 (volume.restrict (Ioo 0 L)) := by
  have hH := (referenceInput exactSlopes).contDiff_two_assembledEvaluator
    referenceMesh c2SlopeEquations_exactSlopes
  have hU := contDiff_one_interpolatedVelocity exactSlopes
  have hs {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (dslope g 0) :=
    continuousOn_univ.mp
      ((continuousOn_dslope (univ_mem : (univ : Set ℝ) ∈ 𝓝 0)).mpr
        ⟨hg.continuous.continuousOn, hg.differentiable_one 0⟩)
  exact ((memLp_canonicalVelocity_secondDeriv.restrict _).fun_mul
    ((hs (hH.of_le (by norm_num))).continuousOn.memLp_of_subset_isCompact
      (s := Icc (0 : ℝ) L) (p := ∞)
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self)).sub
      (((hs ((contDiff_const.mul contDiff_id).add hU)).continuousOn.memLp_of_subset_isCompact
        (s := Icc (0 : ℝ) L) (t := Ioo (0 : ℝ) L) (p := 2) (μ := volume)
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self).fun_mul
          (hH.deriv'.continuous_deriv_one.continuousOn.memLp_of_subset_isCompact
            (s := Icc (0 : ℝ) L) (p := ∞)
            isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self))

/-- IF4 is integrable on the full left half, including the singular origin cell. -/
theorem intervalIntegrable_canonicalResidualDeriv_leftWeighted_sq :
    IntervalIntegrable (fun x ↦ canonicalResidualDeriv x ^ 2 / x ^ 2)
      volume (0 : ℝ) 5 := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 5)).mpr
  apply (memLp_canonicalLeftNormalizedResidualDeriv 5).integrable_sq.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [canonicalResidualDeriv_eq_leftNormalized]
  cas using hx.1.ne'

/-- IF5 is integrable across all mesh knots and both support endpoints. -/
theorem intervalIntegrable_canonicalResidualDeriv_sq :
    IntervalIntegrable (fun x ↦ canonicalResidualDeriv x ^ 2) volume (0 : ℝ) 10 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 10)).mpr
    (memLp_canonicalResidualDeriv 10).integrable_sq

end DeGregorio.Certificates.Residual
