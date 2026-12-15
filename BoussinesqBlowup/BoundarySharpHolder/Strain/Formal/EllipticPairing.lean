module

public import BoussinesqBlowup.Boundary.Interfaces.VelocityModes
public import BoussinesqBlowup.Boundary.Stability.PoissonError
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ModeKernelMeasurability
import BoussinesqBlowup.Boundary.Analysis.EnergyControl
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
import BoussinesqBlowup.Boundary.Stability.HolderLargeDistance
import PDE.Fluid.Incompressible.HalfPlane.WeightedHessian

/-!
# The quartic and cutoff strain modes on elliptic-weighted sources

## Motivation
Does the elliptic-weighted norm of a Poisson error suffice for the origin and far modes?

## The idea
The source vanishes to order five halves at zero and grows by at most a one-sixth power at
infinity. The quartic kernel is integrable against these powers. Each difference of strain
cutoffs vanishes outside a square, and its product with the source is bounded inside.

## Main results
* `abs_le_elliptic_radial_bounds` (all): two radial bounds from the elliptic weight.
* `integrableOn_mul_originKernel_of_elliptic` (all): absolute convergence for the quartic mode.
* `VelocityModeParameters.integrableOn_mul_farKernel` (all): convergence for each far mode.
* `FrozenProfile.Spec.integrableOn_poissonErrorRemainder_mul_originKernel` (construction).

## Relations
Uses `IncompressibleFlow.abs_quarticKernel_le` and `FrozenResidualChecks.poissonNorm`.

## What stays open
The shifted kernels and the four velocity-remainder bounds are not covered by this pairing.
-/

@[expose] public noncomputable section

open MeasureTheory Set IncompressibleFlow
namespace Boussinesq.BoundaryBlowup

/-- The two powers in (C.2) bound the source independently at zero and at infinity. -/
theorem abs_le_elliptic_radial_bounds {f : ℝ^2 → ℝ} (hfin : weightedNorm f ellipticWeight < ⊤)
    {y : ℝ^2} (hy : y ∈ quadrant) :
    |f y| ≤ (weightedNorm f ellipticWeight).toReal * ‖y‖ ^ (5/2:ℝ) ∧
    |f y| ≤ (weightedNorm f ellipticWeight).toReal / (3/10) * ‖y‖ ^ (1/6:ℝ) := by
  let M := (weightedNorm f ellipticWeight).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hw (y) (hy : y ∈ quadrant) : |f y| * ellipticWeight y ≤ M := by
    have h := (enorm_le_weightedNorm (f := f) (ρ := ellipticWeight) hy).trans
      (ENNReal.ofReal_toReal hfin.ne).ge
    have hn : 0 ≤ ellipticWeight y := by unfold ellipticWeight; positivity
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM, abs_mul, abs_of_nonneg hn] at h
  have hr := norm_pos_of_mem_quadrant hy
  have hx : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
  have hpow := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hy.1.ne') hx (by norm_num : -(1/2:ℝ) ≤ 0)
  have hn : ‖y‖ ^ (-(5/2:ℝ)) ≤ ellipticWeight y := by
    rw [show -(5/2:ℝ) = -(1/2) + -2 by norm_num, Real.rpow_add hr]
    unfold ellipticWeight
    apply le_trans (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (norm_nonneg _) _))
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have ht : 3/10 * ‖y‖ ^ (-(1/6:ℝ)) ≤ ellipticWeight y := by
    unfold ellipticWeight; exact le_add_of_nonneg_left (by positivity)
  have bound {a d : ℝ} (hd : 0 < d) (ha : d * ‖y‖ ^ (-a) ≤ ellipticWeight y) :
      |f y| ≤ M / d * ‖y‖ ^ a := by
    have h := (mul_le_mul_of_nonneg_left ha (abs_nonneg (f y))).trans (hw y hy)
    rw [Real.rpow_neg hr.le, ← mul_assoc, ← div_eq_mul_inv] at h
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hr a)).mp h
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    exact hh
  exact ⟨by simpa using bound (a := 5/2) (d := 1) zero_lt_one (by simpa using hn),
    bound (by norm_num) ht⟩

/-- Every measurable elliptic-weighted source pairs absolutely with the origin kernel. Its
quartic singularity leaves an integrable half-power margin at the origin. -/
theorem integrableOn_mul_originKernel_of_elliptic {f : ℝ^2 → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict quadrant))
    (hfin : weightedNorm f ellipticWeight < ⊤) :
    IntegrableOn (fun y ↦ f y * originKernel y) quadrant := by
  let M := (weightedNorm f ellipticWeight).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hm : Measurable GreenFunction.quarticKernel := by
    unfold GreenFunction.quarticKernel; fun_prop
  have hq : IntegrableOn (fun y ↦ f y * GreenFunction.quarticKernel y) quadrant := by
    apply integrableOn_of_abs_le_of_lintegral_le isOpen_quadrant.measurableSet Subset.rfl
      (hf.mul hm.aestronglyMeasurable) (fun _ _ ↦ le_rfl)
    apply setLIntegral_le_of_le_min isOpen_quadrant.measurableSet (c := 20 * M) (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (-5 / 6 : ℝ) < 1)
    intro y hy
    have hr := norm_pos_of_mem_quadrant hy
    have prod {a d : ℝ} (hd : 0 < d) (ha : |f y| ≤ M / d * ‖y‖ ^ a) :
        |f y * GreenFunction.quarticKernel y| ≤ (6 * M / d) * ‖y‖ ^ (a - 4) := by
      have hp := Real.rpow_sub_natCast hr.ne' a 4
      norm_num only [Nat.cast_ofNat] at hp
      rw [abs_mul, hp]
      calc _ ≤ (M / d * ‖y‖ ^ a) * (6 / ‖y‖ ^ 4) :=
              mul_le_mul ha (abs_quarticKernel_le _) (abs_nonneg _) (by positivity)
           _ = _ := by ring
    rw [mul_min_of_nonneg _ _ (by positivity)]
    apply le_min
    · have h := prod (a := 5/2) (d := 1) zero_lt_one
        (by simpa using (abs_le_elliptic_radial_bounds hfin hy).1)
      norm_num at h ⊢
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · convert prod (a := 1/6) (d := 3/10) (by norm_num)
        (abs_le_elliptic_radial_bounds hfin hy).2 using 1; ring_nf
  apply (hq.mul_const (2 / Real.pi)).congr
  exact Filter.Eventually.of_forall fun y ↦ by dsimp [originKernel]; ring

/-- Differences of truncated strain kernels pair with elliptic-weighted sources. They vanish
beyond both thresholds, even when the two uncut terms are not separately integrable. -/
theorem integrableOn_mul_sub_truncatedStrainKernel {f : ℝ^2 → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict quadrant))
    (hfin : weightedNorm f ellipticWeight < ⊤)
    (R T : ℝ) : IntegrableOn (fun y ↦ f y *
      (truncatedStrainKernel R y - truncatedStrainKernel T y)) quadrant := by
  let M := (weightedNorm f ellipticWeight).toReal
  let L := √2 * max R T + 1
  have hπ : 0 ≤ 4 / Real.pi := by positivity
  apply (integrableOn_indicator_ball_const L (M * (4 / Real.pi) * L ^ (1/2:ℝ))).mono'
    (hf.mul ((measurable_truncatedStrainKernel R).sub
      (measurable_truncatedStrainKernel T)).aestronglyMeasurable)
  apply (ae_restrict_iff' isOpen_quadrant.measurableSet).2
  filter_upwards with y hy
  simp only [Pi.mul_apply, Pi.sub_apply]
  by_cases hout : max R T ≤ max (y 0) (y 1)
  · have hL : 0 ≤ L ^ (1/2:ℝ) := by rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_nonneg _
    simp only [truncatedStrainKernel, ite_eq_left ((le_max_left R T).trans hout),
      ite_eq_left ((le_max_right R T).trans hout), sub_self, mul_zero, norm_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hπ) hL) _
  · have hmax := (not_le.mp hout).le
    have hnorm := norm_le_of_mem_boxRegion (show y ∈ boxRegion (max R T) from
      ⟨hy, (le_max_left ..).trans hmax, (le_max_right ..).trans hmax⟩)
    have hball : ‖y‖ < L := lt_of_le_of_lt hnorm (lt_add_one _)
    rw [Set.indicator_of_mem (by simpa [Metric.mem_ball] using hball : y ∈ Metric.ball 0 L),
      Real.norm_eq_abs, abs_mul]
    have hr := norm_pos_of_mem_quadrant hy
    have hd : |truncatedStrainKernel R y - truncatedStrainKernel T y| ≤
        (4 / Real.pi) * (‖y‖ ^ 2)⁻¹ := by
      have habs : |-(4 / Real.pi) * strainKernel y| ≤ (4 / Real.pi) * (‖y‖ ^ 2)⁻¹ := by
        rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hπ]
        exact mul_le_mul_of_nonneg_left (abs_strainKernel_le hy) hπ
      unfold truncatedStrainKernel
      split_ifs <;> simp only [sub_self, abs_zero, zero_sub, abs_neg, sub_zero] <;>
        first | exact habs | positivity
    have hsrc := (abs_le_elliptic_radial_bounds hfin hy).1
    calc
      _ ≤ (M * ‖y‖ ^ (5/2:ℝ)) * ((4 / Real.pi) * (‖y‖ ^ 2)⁻¹) :=
        mul_le_mul hsrc hd (abs_nonneg _) (by positivity)
      _ = M * (4 / Real.pi) * ‖y‖ ^ (1/2:ℝ) := by
        rw [show (5/2:ℝ) = 1/2 + 2 by norm_num, Real.rpow_add hr, Real.rpow_two]
        field_simp [hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hball.le (by norm_num))
        (mul_nonneg ENNReal.toReal_nonneg hπ)

/-- In particular, every far mode from (4.35) has an absolutely convergent pairing. -/
theorem VelocityModeParameters.integrableOn_mul_farKernel (p : VelocityModeParameters)
    (i : Fin p.farCount) {f : ℝ^2 → ℝ} (hf : AEStronglyMeasurable f (volume.restrict quadrant))
    (hfin : weightedNorm f ellipticWeight < ⊤) : IntegrableOn (fun y ↦ f y * p.farKernel i y)
      quadrant := integrableOn_mul_sub_truncatedStrainKernel hf hfin _ _

/-- The actual frozen Poisson remainder lies in the convergence domain of the quartic mode. -/
theorem FrozenProfile.Spec.integrableOn_poissonErrorRemainder_mul_originKernel {P : FrozenProfile}
    (hP : P.Spec) {A : VelocityApproximation} {b : ResidualBudget}
    (hb : ResidualCertificates P A b) :
    IntegrableOn (fun y ↦ P.poissonErrorRemainder y * originKernel y) quadrant :=
  integrableOn_mul_originKernel_of_elliptic
    ((hP.contDiffOn_poissonErrorRemainder.continuousOn.mono (t := quadrant)
      fun _ hy ↦ hy.2.le).aestronglyMeasurable
      isOpen_quadrant.measurableSet) (hb.poissonNorm.trans_lt ENNReal.ofReal_lt_top)

end Boussinesq.BoundaryBlowup
