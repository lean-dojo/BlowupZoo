module

public import PDE.Elliptic.PotentialTheory.FundamentalSolution.PlanarHessianRepresentation
public import PDE.Elliptic.PotentialTheory.FundamentalSolution.PlanarSingularKernel
import PDE.Elliptic.PotentialTheory.FundamentalSolution.PlanarGradientVector
import PDE.Elliptic.PotentialTheory.FundamentalSolution.PlanarSingularIntegral
import PDE.FDeriv.Calculus.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Comparing a velocity difference quotient with a truncated Hessian

## Motivation
Can one take a derivative of the Green velocity without differentiating the vorticity?

## The idea
Subtract the Hessian outside the unit disk from a unit difference of the gradient kernel.
The two poles are locally integrable. Away from both poles the mean value theorem reduces
the error to a difference of Hessians, which decays as the inverse cube of the radius.

## Main results
* `integrable_gradientDifferenceDefect` (all): the comparison kernel is absolutely integrable.
* `integral_gradientDifferenceDefect` (all): its mass is the diagonal contact term.
* `hasPrincipalValueAt_hessianKernel_of_velocity_deriv` (all): existence and value of the
  principal value from differentiability of the velocity rather than of its source.

## Relations
Uses `partialDeriv_gradientKernel` and `isSingularKernel_hessianKernel`.

## What stays open
This calculation does not estimate an operator norm or a boundary cell.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace PotentialTheory.Planar

/-- The difference between a unit velocity increment (normalized by π) and the
classical Hessian with its closed unit disk removed. -/
def gradientDifferenceDefect (i j : Fin 2) (z : ℝ^2) : ℝ :=
  Real.pi * (gradientKernel j (z + EuclideanSpace.single i 1) - gradientKernel j z) -
    (if 1 < ‖z‖ then hessianKernel i j z else 0)

private theorem measurable_defect (i j : Fin 2) : Measurable (gradientDifferenceDefect i j) :=
  (measurable_const.mul (((measurable_gradientKernel j).comp
    (measurable_id.add measurable_const)).sub (measurable_gradientKernel j))).sub
    (Measurable.ite (measurableSet_lt measurable_const measurable_norm)
      (measurable_hessianKernel i j) measurable_const)

/-- Outside twice the step length the comparison has gained an inverse power over the
Hessian itself. Apply the singular-kernel difference estimate at a mean-value point. -/
theorem abs_gradientDifferenceDefect_le (i j : Fin 2) {z : ℝ^2} (hz : 2 ≤ ‖z‖) :
    |gradientDifferenceDefect i j z| ≤ 5 / ‖z‖ ^ 3 := by
  let dir : ℝ^2 := EuclideanSpace.single i 1
  have hdir : ‖dir‖ = 1 := by simp [dir]
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ gradientKernel j (z + s • dir))
        (hessianKernel i j (z + t • dir) / Real.pi) t := by
    have hn : z + t • dir ≠ 0 := by
      intro he
      have he' : z = -(t • dir) := eq_neg_of_add_eq_zero_left he
      have h := congrArg norm he'
      simp only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hdir, mul_one] at h
      linarith [ht.2]
    have hg := ((contDiffAt_gradientKernel j hn (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
    have hline := ((hasDerivAt_id t).smul_const dir).const_add z
    simpa [dir, Function.comp_def, ← partialDeriv_gradientKernel i j hn, PDE.partialDeriv] using!
      hg.comp_hasDerivAt t hline
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) (fun t ht ↦ hd t ⟨ht.1.le, ht.2.le⟩)
  simp only [one_smul, zero_smul, add_zero, sub_zero, div_one] at he
  have hdiff : ‖z - (z + t • dir)‖ = t := by
    simp [norm_smul, abs_of_pos ht.1, hdir]
  have hk := (isSingularKernel_hessianKernel i j).abs_sub_le z (z + t • dir) (by
    rw [hdiff]; linarith [ht.2])
  simp only [gradientDifferenceDefect, ite_true, show 1 < ‖z‖ by linarith]
  change |Real.pi * (gradientKernel j (z + dir) - gradientKernel j z) - _| ≤ _
  rw [← he, mul_div_cancel₀ _ Real.pi_ne_zero, abs_sub_comm]
  rw [hdiff] at hk
  exact hk.trans (div_le_div_of_nonneg_right (by linarith [ht.2]) (by positivity))

/-- The unit difference error is in L¹, although neither the velocity increment nor the
truncated Hessian is separately absolutely integrable at infinity. -/
theorem integrable_gradientDifferenceDefect (i j : Fin 2) :
    Integrable (gradientDifferenceDefect i j) := by
  let dir : ℝ^2 := EuclideanSpace.single i 1
  let disk := ball (0 : ℝ^2) 2
  have hm : MeasurableSet disk := measurableSet_ball
  have hloc := locallyIntegrable_gradientKernel j
  have hshift : IntegrableOn (fun y ↦ gradientKernel j (y + dir)) disk := by
    apply IntegrableOn.mono_set (t := (fun y ↦ y + dir) ⁻¹' closedBall dir 2)
    · exact ((measurePreserving_add_right volume dir).integrableOn_comp_preimage
        (measurableEmbedding_addRight dir)).2
        (hloc.integrableOn_isCompact (isCompact_closedBall _ _))
    · intro y hy
      simpa [mem_closedBall, dist_eq_norm] using (mem_ball_zero_iff.mp hy).le
  have hcut : IntegrableOn (fun z : ℝ^2 ↦ if 1 < ‖z‖ then hessianKernel i j z else 0) disk := by
    apply Measure.integrableOn_of_bounded (M := 5) measure_ball_lt_top.ne
      ((Measurable.ite (measurableSet_lt measurable_const measurable_norm)
        (measurable_hessianKernel i j) measurable_const).aestronglyMeasurable)
    apply Eventually.of_forall
    intro z
    split_ifs with h
    · simpa [Real.norm_eq_abs] using (isSingularKernel_hessianKernel i j).abs_le_of_le one_pos h.le
    · norm_num
  have hnear : IntegrableOn (gradientDifferenceDefect i j) disk :=
    ((hshift.sub ((hloc.integrableOn_isCompact (isCompact_closedBall 0 2)).mono_set
      ball_subset_closedBall)).const_mul Real.pi).sub hcut
  have hfar : IntegrableOn (gradientDifferenceDefect i j) diskᶜ := by
    apply integrableOn_of_norm_le_of_lintegral_ne_top hm.compl
      ((measurable_defect i j).aestronglyMeasurable) (g := fun y ↦ 5 * ‖y‖ ^ ((0 : ℝ) - 3))
    · intro y hy
      simpa [Real.norm_eq_abs, Real.rpow_neg (norm_nonneg _), div_eq_mul_inv] using
        abs_gradientDifferenceDefect_le i j (by simpa [disk, not_lt] using hy : 2 ≤ ‖y‖)
    · simpa [disk] using ((lintegral_compl_ball_mul_rpow_sub_three (0 : ℝ^2)
        (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 1)).trans_ne ENNReal.ofReal_ne_top)
  exact integrableOn_univ.mp (by simpa using hnear.union hfar)

private theorem integrable_velocity {W : ℝ^2 → ℝ} {B : ℝ} (hW : Integrable W)
    (hb : ∀ y, ‖W y‖ ≤ B) (j : Fin 2) (p : ℝ^2) :
    Integrable fun y ↦ gradientKernel j (p - y) * W y := by
  have hv := integrable_smul_gradientKernelVector (hW.comp_sub_left p) one_pos
    (Eventually.of_forall fun z ↦ hb (p - z))
  have hj := ((EuclideanSpace.proj j : ℝ^2 →L[ℝ] ℝ).integrable_comp hv).comp_sub_left p
  refine hj.congr (.of_forall fun y ↦ ?_)
  simp only [map_smul, smul_eq_mul, sub_sub_cancel]
  rw [PiLp.proj_apply, gradientKernelVector_apply, mul_comm]

private theorem truncation_integrable (i j : Fin 2) {W : ℝ^2 → ℝ} (hW : Integrable W)
    (x : ℝ^2) {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun y ↦ hessianKernel i j (x - y) * W y) {y | h < ‖x - y‖} := by
  have hm : Measurable fun y : ℝ^2 ↦ x - y := measurable_const.sub measurable_id
  apply hW.integrableOn.bdd_mul (c := 1 / (2 * h ^ 2))
    ((measurable_hessianKernel i j).comp hm).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const hm.norm)] with y hy
  exact abs_hessianKernel_le_of_lt i j hh hy

private theorem defect_pairing (i j : Fin 2) {W : ℝ^2 → ℝ} {B : ℝ} (hW : Integrable W)
    (hb : ∀ y, ‖W y‖ ≤ B) (x : ℝ^2) {h : ℝ} (hh : 0 < h) :
    let vel := fun p ↦ ∫ y, gradientKernel j (p - y) * W y
    Real.pi * h⁻¹ * (vel (x + h • EuclideanSpace.single i 1) - vel x) -
        PDE.Analysis.principalValueTruncation univ (fun p y ↦ hessianKernel i j (p - y)) W x h =
      ∫ z, gradientDifferenceDefect i j z * W (x - h • z) := by
  dsimp only
  let dir : ℝ^2 := EuclideanSpace.single i 1
  let cut := fun z : ℝ^2 ↦ if h < ‖z‖ then hessianKernel i j z else 0
  let err := fun z ↦ Real.pi * h⁻¹ * (gradientKernel j (z + h • dir) - gradientKernel j z) - cut z
  let F := fun z ↦ err z * W (x - z)
  have hscale (z : ℝ^2) : err (h • z) = (h ^ 2)⁻¹ * gradientDifferenceDefect i j z := by
    have hlt : h < h * ‖z‖ ↔ 1 < ‖z‖ := by nth_rw 1 [← mul_one h]; exact mul_lt_mul_iff_right₀ hh
    simp only [err, cut, ← smul_add, gradientKernel_smul j hh, norm_smul, Real.norm_eq_abs,
      abs_of_pos hh, hlt, hessianKernel_smul, gradientDifferenceDefect, dir]
    split_ifs <;> ring
  have hsub : Measurable fun y : ℝ^2 ↦ x - y := measurable_const.sub measurable_id
  have hset := measurableSet_lt (measurable_const (a := h)) hsub.norm
  have hcut (y : ℝ^2) : ({y | h < ‖x - y‖} : Set (ℝ^2)).indicator
      (fun y ↦ hessianKernel i j (x - y) * W y) y = cut (x - y) * W y := by
    by_cases hy : h < ‖x - y‖ <;> simp [cut, indicator, hy]
  have hi := (integrable_indicator_iff hset).mpr (truncation_integrable i j hW x hh)
  have hv := integrable_velocity hW hb j
  have htr := integral_sub_left_eq_self F volume x
  have hdil := Measure.integral_comp_smul_of_nonneg volume F h (hR := hh.le)
  simp only [F, hscale, mul_assoc, integral_const_mul, finrank_euclideanSpace_fin,
    smul_eq_mul] at hdil
  rw [PDE.Analysis.principalValueTruncation, univ_inter, ← integral_indicator hset,
    ← integral_sub (hv _) (hv _), ← integral_const_mul,
    ← integral_sub (f := fun y ↦ Real.pi * h⁻¹ * (gradientKernel j (x + h • dir - y) * W y -
      gradientKernel j (x - y) * W y)) (((hv _).sub (hv _)).const_mul _) hi]
  calc
    _ = ∫ y, F (x - y) := by
      congr 1 with y
      rw [hcut]; simp only [F, err, sub_sub_cancel, dir]
      rw [show x + h • EuclideanSpace.single i 1 - y = x - y + h • EuclideanSpace.single i 1
        by abel]
      ring
    _ = _ := htr.trans ((mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hh.ne')) hdil).symm)

private theorem pv_of_velocity_derivative (i j : Fin 2) {W : ℝ^2 → ℝ} {B d : ℝ} {x : ℝ^2}
    (hm : Measurable W) (hW : Integrable W) (hb : ∀ y, ‖W y‖ ≤ B) (hx : ContinuousAt W x)
    (hd : HasLineDerivAt ℝ (fun p ↦ ∫ y, gradientKernel j (p - y) * W y) d x
      (EuclideanSpace.single i 1)) :
    PDE.Analysis.HasPrincipalValueAt univ (fun p y ↦ hessianKernel i j (p - y)) W x
      (Real.pi * d - (∫ z, gradientDifferenceDefect i j z) * W x) := by
  let D := gradientDifferenceDefect i j
  have hlim : Tendsto (fun h : ℝ ↦ ∫ z, D z * W (x - h • z)) (𝓝[>] 0) (𝓝 ((∫ z, D z) * W x)) := by
    rw [← integral_mul_const]
    apply tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖D z‖ * B)
    · apply Eventually.of_forall
      intro h
      exact ((measurable_defect i j).mul (hm.comp (show Measurable (fun z : ℝ^2 ↦ x - h • z)
        by fun_prop))).aestronglyMeasurable
    · exact .of_forall fun h ↦ .of_forall fun z ↦ (norm_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
    · exact (integrable_gradientDifferenceDefect i j).norm.mul_const _
    · apply Eventually.of_forall
      intro z
      apply tendsto_const_nhds.mul (hx.tendsto.comp _)
      have hc : ContinuousAt (fun h : ℝ ↦ x - h • z) 0 := by fun_prop
      simpa only [zero_smul, sub_zero] using hc.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simpa only [univ_inter] using truncation_integrable i j hW x hh
  · apply Tendsto.congr' _ ((tendsto_const_nhds.mul hd.tendsto_slope_zero_right).sub hlim)
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp only [smul_eq_mul, ← mul_assoc, D]
    linarith [defect_pairing i j hW hb x hh]

open scoped Convolution

private theorem conv_at (j : Fin 2) (W : ℝ^2 → ℝ) (x : ℝ^2) :
    (gradientKernel j ⋆[ContinuousLinearMap.mul ℝ ℝ] W) x =
      ∫ y, gradientKernel j (x - y) * W y := by
  rw [convolution_def]; simp only [ContinuousLinearMap.mul_apply']
  rw [← integral_sub_left_eq_self
    (fun t ↦ gradientKernel j t * W (x - t)) volume x]
  simp only [sub_sub_cancel]

/-- The discrepancy of the forward velocity quotient and spherical Hessian truncation
has mass `−π/2` on the diagonal and zero otherwise. A smooth unit test at the pole
fixes the contact term for this choice of logarithmic potential. -/
theorem integral_gradientDifferenceDefect (i j : Fin 2) :
    ∫ z, gradientDifferenceDefect i j z = if i = j then -Real.pi / 2 else 0 := by
  let W : ℝ^2 → ℝ := fun z ↦ 1 - poleCutoff 1 z
  have hs : ContDiff ℝ 1 W := contDiff_const.sub contDiff_poleCutoff
  have hc : HasCompactSupport W := hasCompactSupport_one_sub_poleCutoff one_pos
  have hzero : W 0 = 1 := by simp [W, poleCutoff_eq_zero one_pos (z := 0) (by norm_num)]
  have hW : Integrable W := hs.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuous hs.continuous
  let der := PDE.partialDeriv i W
  have hdc : HasCompactSupport der := hc.fderiv_apply ℝ _
  have hds : Continuous der := (hs.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨B', hb'⟩ := hdc.exists_bound_of_continuous hds
  have hj := integrable_velocity (hds.integrable_of_hasCompactSupport hdc) hb' j 0
  have hold := hasPrincipalValueAt_hessianKernel_of_hasLineDerivAt i j hW hj
    (fun y ↦ (hs.differentiable one_ne_zero y).hasFDerivAt.hasLineDerivAt _)
    hs.continuous.continuousAt
  have hline := (hc.hasFDerivAt_convolution_right (L := ContinuousLinearMap.mul ℝ ℝ)
    (locallyIntegrable_gradientKernel j) hs 0).differentiableAt.hasFDerivAt.hasLineDerivAt
    (EuclideanSpace.single i (1 : ℝ))
  change HasLineDerivAt ℝ _ (PDE.partialDeriv i _ 0) _ _ at hline
  rw [PDE.partialDeriv_convolution_right i 0 (locallyIntegrable_gradientKernel j) hc hs,
    conv_at, show (gradientKernel j ⋆[ContinuousLinearMap.mul ℝ ℝ] W) = _ from
      funext (conv_at j W)] at hline
  have h := (pv_of_velocity_derivative i j hs.continuous.measurable hW hb
    hs.continuous.continuousAt hline).unique hold
  rw [hzero] at h
  split_ifs at h ⊢ <;> linarith

/-- If the velocity integral has a coordinate derivative, its spherical Hessian principal
value exists with the usual diagonal correction. Only continuity of the bounded, integrable
source at the observation point is needed; the derivative is taken on the velocity itself. -/
theorem hasPrincipalValueAt_hessianKernel_of_velocity_deriv (i j : Fin 2)
    {W : ℝ^2 → ℝ} {B d : ℝ} {x : ℝ^2} (hm : Measurable W) (hW : Integrable W)
    (hb : ∀ y, ‖W y‖ ≤ B) (hx : ContinuousAt W x)
    (hd : HasLineDerivAt ℝ (fun p ↦ ∫ y, gradientKernel j (p - y) * W y) d x
      (EuclideanSpace.single i 1)) :
    PDE.Analysis.HasPrincipalValueAt univ (fun p y ↦ hessianKernel i j (p - y)) W x
      (Real.pi * (d + if i = j then W x / 2 else 0)) := by
  convert pv_of_velocity_derivative i j hm hW hb hx hd using 1
  rw [integral_gradientDifferenceDefect]
  split_ifs <;> ring

end PotentialTheory.Planar
