module

public import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.EllipticPairing
public import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ShiftedTail
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ModeKernelMeasurability
import BoussinesqBlowup.Boundary.Stability.HolderLargeDistance
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
import PDE.Fluid.Incompressible.HalfPlane.WeightedHessian

/-!
# Shifted boundary levels near zero and infinity

## Motivation
Where may the neighboring levels in (4.44) be integrated separately?

## The idea
Near zero a nonzero center keeps the four translated poles a positive distance away.
Only the origin strain remains singular. At infinity use the corrected four-image bounds.

## Main results
* `integrableAtFilter_mul_boundaryLevelKernel` (all): absolute convergence of each normalized
  velocity or strain level near zero and infinity, without a positive-width condition.

## Relations
Uses `abs_le_elliptic_radial_bounds` and `abs_nonsingularKernel_ux_le_tail`.

## What stays open
A shifted Hessian level alone need not be absolutely integrable on the intervening annulus.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter GreenFunction PotentialTheory.Planar IncompressibleFlow
open scoped Topology
namespace Boussinesq.BoundaryBlowup

private theorem bounded_images_near_zero (component : VelocityComponent) {X : ℝ^2} (hX : X ≠ 0)
    (t : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ^2, ‖y‖ < ‖X‖ / 2 →
      |symmetrizedKernel (truncatedVelocityKernel component t) X y| ≤ C := by
  let d := ‖X‖ / 2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr hX)
  let V := 1 / (2 * Real.pi * d)
  let H := 1 / (2 * d ^ 2) / Real.pi
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have bounded (s : ℝ^2) (hs : d ≤ ‖s‖) : |truncatedVelocityKernel component t s| ≤ V + H := by
    have grad (j) := (abs_gradientKernel_le j s).trans (show 1 / (2 * Real.pi * ‖s‖) ≤ V by
      dsimp [V]; gcongr)
    have hess (i j) : |hessianKernel i j s / Real.pi| ≤ H := by
      rw [abs_div, abs_of_pos Real.pi_pos]
      apply div_le_div_of_nonneg_right _ Real.pi_pos.le
      apply (abs_hessianKernel_le i j s).trans
      gcongr
    unfold truncatedVelocityKernel
    split_ifs
    · cases component <;> simp only [velocityKernel, abs_neg] <;> first
        | exact (grad _).trans (le_add_of_nonneg_right hH)
        | exact (hess _ _).trans (le_add_of_nonneg_left hV)
    · simpa using add_nonneg hV hH
  refine ⟨4 * (V + H), by positivity, fun y hy ↦ ?_⟩
  have image (z : ℝ^2) (hz : ‖z‖ = ‖y‖) := bounded (X - z) (by
    dsimp [d]; linarith [norm_sub_norm_le X z])
  have h₁ := abs_le.mp (image y rfl)
  have h₂ := abs_le.mp (image _ (PDE.Common.norm_coordinateReflection 0 y))
  have h₃ := abs_le.mp (image _ (PDE.Common.norm_coordinateReflection 1 y))
  have h₄ := abs_le.mp (image (-y) (norm_neg y))
  rw [sub_neg_eq_add] at h₄
  unfold symmetrizedKernel
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem integrableAtFilter_mul_nonsingularKernel_zero {f : ℝ^2 → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict quadrant))
    (hfin : weightedNorm f ellipticWeight < ⊤) (component : VelocityComponent) {a : ℝ}
    (ha : a ≠ 0) (t : ℝ) : IntegrableAtFilter (fun y ↦ f y * nonsingularKernel component a t y)
      (𝓝 0) (volume.restrict quadrant) := by
  let X : ℝ^2 := !₂[a, 0]
  have hX : X ≠ 0 := fun h ↦ ha (congrArg (fun z : ℝ^2 ↦ z 0) h)
  obtain ⟨C, hC, hbound⟩ := bounded_images_near_zero component hX t
  let radius := min (‖X‖ / 2) 1
  have hradius : 0 < radius := lt_min (half_pos (norm_pos_iff.mpr hX)) zero_lt_one
  refine ⟨ball 0 radius, ball_mem_nhds _ hradius, ?_⟩
  rw [IntegrableOn, Measure.restrict_restrict measurableSet_ball]
  let M := (weightedNorm f ellipticWeight).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let T := |originCoefficient component X| * (4 / Real.pi)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hm := (hf.mul (measurable_nonsingularKernel component a t).aestronglyMeasurable)
  apply IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top)
    (hm.mono_measure (Measure.restrict_mono_set _ inter_subset_right)) (M * C + M * T)
  apply (ae_restrict_iff' (measurableSet_ball.inter isOpen_quadrant.measurableSet)).2
  filter_upwards with y hy
  have hsmall : ‖y‖ < radius := by simpa using hy.1
  have hr := norm_pos_of_mem_quadrant hy.2
  have hr1 := hsmall.le.trans (min_le_right ..)
  have hpow (b : ℝ) (hb : 0 ≤ b) : ‖y‖ ^ b ≤ 1 := Real.rpow_le_one hr.le hr1 hb
  have hsrc := (abs_le_elliptic_radial_bounds hfin hy.2).1
  have hsrc' : |f y| ≤ M := hsrc.trans (mul_le_of_le_one_right hM (hpow _ (by norm_num)))
  have hraw := mul_le_mul hsrc' (hbound _ (hsmall.trans_le (min_le_left ..)))
    (abs_nonneg _) hM
  have hstrain : |f y| * |strainKernel y| ≤ M := by
    apply (mul_le_mul hsrc (abs_strainKernel_le hy.2) (abs_nonneg _) (by positivity)).trans
    rw [show (5/2:ℝ) = 1/2 + 2 by norm_num, Real.rpow_add hr, Real.rpow_two]
    calc _ = M * ‖y‖ ^ (1/2:ℝ) := by dsimp [M]; field_simp [hr.ne']
         _ ≤ M := mul_le_of_le_one_right hM (hpow _ (by norm_num))
  change ‖f y * nonsingularKernel component a t y‖ ≤ _
  rw [Real.norm_eq_abs, nonsingularKernel, mul_sub]
  apply (abs_sub _ _).trans (add_le_add _ _)
  · rwa [abs_mul]
  · simp only [truncatedStrainKernel, ite_eq_left (hy.2.1.le.trans (le_max_left ..)),
      abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ 4 / Real.pi by positivity)]
    calc _ = (|f y| * |strainKernel y|) * T := by dsimp [T, X]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hstrain hT

private theorem integrableAtFilter_mul_nonsingularKernel_infty {f : ℝ^2 → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict quadrant))
    (hfin : weightedNorm f ellipticWeight < ⊤) {component : VelocityComponent}
    (hc : component = .u ∨ component = .ux) (a t : ℝ) :
    IntegrableAtFilter (fun y ↦ f y * nonsingularKernel component a t y)
      (cocompact _) (volume.restrict quadrant) := by
  let X : ℝ^2 := !₂[a, 0]
  let R := max 1 (max (4 * ‖X‖) (√2 * (|a| + t)))
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left ..)
  let C := 32 / Real.pi * ‖X‖ ^ 3 + 8 * ‖X‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let M := (weightedNorm f ellipticWeight).toReal / (3/10)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨(ball 0 R)ᶜ, mem_cocompact_of_closedBall_compl_subset 0
    ⟨R, compl_subset_compl.mpr ball_subset_closedBall⟩, ?_⟩
  rw [IntegrableOn, Measure.restrict_restrict measurableSet_ball.compl]
  have hm : MeasurableSet ((ball (0 : ℝ^2) R)ᶜ ∩ quadrant) :=
    measurableSet_ball.compl.inter isOpen_quadrant.measurableSet
  apply integrableOn_of_abs_le_of_lintegral_le hm Subset.rfl
    ((hf.mul (measurable_nonsingularKernel component a t).aestronglyMeasurable).mono_measure
      (Measure.restrict_mono_set _ inter_subset_right)) (fun _ _ ↦ le_rfl)
  apply setLIntegral_le_of_le_compl_ball hm (mul_nonneg hM hC) hR
    (by norm_num : (1/6:ℝ) < 1) inter_subset_left
  intro y hy
  have hout : R ≤ ‖y‖ := by simpa using hy.1
  have hr1 : 1 ≤ ‖y‖ := (le_max_left ..).trans hout
  have hr := zero_lt_one.trans_le hr1
  have hdist : 4 * ‖X‖ ≤ ‖y‖ := ((le_max_left ..).trans (le_max_right ..)).trans hout
  have hwidth : |a| + t ≤ max (y 0) (y 1) := by
    have hu := norm_le_of_mem_boxRegion (show y ∈ boxRegion (max (y 0) (y 1)) from
      ⟨hy.2, le_max_left .., le_max_right ..⟩)
    have hv : √2 * (|a| + t) ≤ √2 * max (y 0) (y 1) :=
      ((le_max_right ..).trans (le_max_right ..)).trans (hout.trans hu)
    exact le_of_mul_le_mul_left hv (by positivity)
  have hk : |nonsingularKernel component a t y| ≤ C / ‖y‖ ^ 3 := by
    rcases hc with rfl | rfl
    · apply (abs_nonsingularKernel_u_le_tail hy.2 hwidth (by linarith [norm_nonneg X])).trans
      exact div_le_div₀ (by positivity) (le_add_of_nonneg_right (by positivity : 0 ≤ 8 * ‖X‖))
        (pow_pos hr _) (pow_le_pow_right₀ hr1 (by decide : 3 ≤ 4))
    · apply (abs_nonsingularKernel_ux_le_tail hy.2 hwidth hdist).trans
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (pow_nonneg hr.le _)
  rw [Pi.mul_apply, abs_mul, show (1 / 6 - 3 : ℝ) = 1 / 6 - (3 : ℕ) by norm_num,
    Real.rpow_sub_natCast hr.ne']
  exact (mul_le_mul (abs_le_elliptic_radial_bounds hfin hy.2).2 hk (abs_nonneg _)
    (mul_nonneg hM (Real.rpow_nonneg hr.le _))).trans_eq (by ring)

/-- Each normalized boundary level pairs separately near zero and near infinity. The
intermediate annuli, which contain translated poles, are deliberately excluded. -/
theorem integrableAtFilter_mul_boundaryLevelKernel {f : ℝ^2 → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict quadrant))
    (hfin : weightedNorm f ellipticWeight < ⊤) {component : VelocityComponent}
    (hc : component = .u ∨ component = .ux) {n : ℕ} (xs : Fin (n + 2) → ℝ) (ts : Fin n → ℝ)
    (j : Fin (n + 2)) : IntegrableAtFilter (fun y ↦ f y * boundaryLevelKernel component xs ts j y)
      (𝓝 0 ⊔ cocompact _) (volume.restrict quadrant) := by
  cases j using Fin.cases with
  | zero => exact (integrableOn_mul_originKernel_of_elliptic hf hfin).integrableAtFilter _
  | succ j =>
    simp only [boundaryLevelKernel, Fin.cases_succ]
    cases j using Fin.lastCases with
    | last => simp only [Fin.lastCases_last, Pi.zero_apply, mul_zero]; exact integrableAtFilter_zero
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      by_cases hzero : xs i.succ.castSucc = 0
      · rcases hc with rfl | rfl <;> simp only [hzero, taylorCoefficient] <;>
          norm_num <;> exact integrableAtFilter_zero
      · have h := IntegrableAtFilter.sup_iff.mpr
          ⟨integrableAtFilter_mul_nonsingularKernel_zero hf hfin component hzero (ts i),
           integrableAtFilter_mul_nonsingularKernel_infty hf hfin hc _ _⟩
        convert h.smul (taylorCoefficient component !₂[xs i.succ.castSucc, 0])⁻¹ using 1
        ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring

end Boussinesq.BoundaryBlowup
