import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.LocalizedVelocity
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ControlPairing
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ModeKernelMeasurability
import Upstream.PDEAtlas.Analysis.Integration.RadialCutoffLimit
import PDE.Fluid.Incompressible.HalfPlane.WeightedHessian

/-!
# The cutoff error for the two undifferentiated velocities

## Motivation
Which part of the localized Green integral still needs a limit on the full elliptic domain?

## The idea
Inside a fixed ball use the compact stream; outside use the cubic cancellation of the gradient
kernel. This makes the true source product integrable. Subtract its cutoff from the compact
identity and remove the cutoff from this one term by dominated convergence.

## Main results
* `IsHalfPlaneStream.integrableOn_mul_originCorrectedKernel` (all streams of finite elliptic norm).
* `IsHalfPlaneStream.tendsto_cutoffShell` (same class): the exact outstanding difference.

## Relations
Uses `strainFreeVelocity_eq_cutoffIntegral`, `abs_originCorrectedKernel_le` and
`PDE.Analysis.tendsto_integral_radialCutoff_smul`.

## What stays open
The theorem identifies the limit. It does not assert that the limit is zero.
-/

noncomputable section

open MeasureTheory Filter Topology Set Metric IncompressibleFlow GreenFunction SobolevSpace
open SobolevSpace.Approximation

namespace Boussinesq.BoundaryBlowup

/-- On the full elliptic domain the physical source times the combined velocity kernel
is absolutely integrable, including when the separate strain moment diverges. -/
theorem IsHalfPlaneStream.integrableOn_mul_originCorrectedKernel {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    {x : ℝ^2} (hx : 0 ≤ x 1) {f : VelocityComponent} (hf : f = .u ∨ f = .v) :
    IntegrableOn (fun y ↦ ω y * originCorrectedKernel f x y) quadrant := by
  let R := 1 + 2 * ‖x‖
  have hin : ‖x‖ < R := by dsimp [R]; linarith [norm_nonneg x]
  have hR := (norm_nonneg _).trans_lt hin
  have hloc := (hψ.strainFreeVelocity_eq_cutoffIntegral hω hin hx hf).1
  rw [← inter_union_compl quadrant (ball 0 R), integrableOn_union]
  constructor
  · refine (hloc.mono_set inter_subset_left).congr_fun (fun y hy ↦ ?_)
      (isOpen_quadrant.measurableSet.inter measurableSet_ball)
    have h : radialCutoff R * ψ =ᶠ[𝓝 y] ψ := by
      filter_upwards [isOpen_ball.mem_nhds hy.2] with z hz
      rw [Pi.mul_apply, radialCutoff_eq_one hR (by simpa using (ball_subset_closedBall hz)),
        one_mul]
    exact congrArg (· * _) ((congrArg Neg.neg (EuclideanLaplacian.laplacian_congr_nhds h)).trans
      (hψ.poisson y hy.1.2))
  · have hm := isOpen_quadrant.measurableSet.inter (measurableSet_ball (x := (0 : ℝ^2))
      (ε := R)).compl
    have hk : Measurable (originCorrectedKernel f x) := by
      have refl (j : Fin 2) := (PDE.Common.contDiff_coordinateReflection j 0).continuous.measurable
      unfold originCorrectedKernel symmetrizedKernel
      fun_prop (disch := assumption)
    let C := (weightedNorm ω ellipticWeight).toReal / (3 / 10) * (32 / Real.pi * ‖x‖ ^ 3)
    apply integrableOn_of_abs_le_of_lintegral_le hm Subset.rfl
      ((hψ.continuousOn_source.aestronglyMeasurable isOpen_quadrant.measurableSet).mul
        hk.aestronglyMeasurable |>.mono_measure (Measure.restrict_mono_set _ inter_subset_left))
      (fun _ _ ↦ le_rfl)
    apply setLIntegral_le_of_le_compl_ball hm (c := C) (by dsimp [C]; positivity) hR
      (by norm_num : -(5/6:ℝ) < 1) inter_subset_right
    intro y hy
    have hout : R ≤ ‖y‖ := by simpa using hy.2
    have hd : 2 * ‖x‖ ≤ ‖y‖ := by dsimp [R] at hout; linarith
    have hr := norm_pos_of_mem_quadrant hy.1
    rw [Pi.mul_apply, abs_mul, show -(5/6:ℝ) - 3 = 1/6 - (4 : ℕ) by norm_num,
      Real.rpow_sub_natCast hr.ne']
    exact (mul_le_mul (abs_le_elliptic_radial_bounds hω hy.1).2
      (abs_originCorrectedKernel_le hf hy.1 hd) (abs_nonneg _) (by positivity)).trans_eq
      (by dsimp [C]; ring)

/-- The shell integral converges to the discrepancy between the actual strain-free velocity
and the absolutely convergent source integral. Only the vanishing of this shell, not separate
convergence of the two uncorrected moments, is needed for the uncut representation. -/
theorem IsHalfPlaneStream.tendsto_cutoffShell {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    {x : ℝ^2} (hx : 0 ≤ x 1) {f : VelocityComponent} (hf : f = .u ∨ f = .v) :
    Tendsto (fun R : ℝ ↦ ∫ y in quadrant,
      (-PDE.laplacian (radialCutoff R * ψ) y - radialCutoff R y * ω y) *
        originCorrectedKernel f x y) atTop
      (𝓝 (strainFreeVelocity ψ f x - ∫ y in quadrant, ω y * originCorrectedKernel f x y)) := by
  have hi := hψ.integrableOn_mul_originCorrectedKernel hω hx hf
  have ht := PDE.Analysis.tendsto_integral_radialCutoff_smul hi
  apply (tendsto_const_nhds.sub ht).congr'
  filter_upwards [eventually_gt_atTop ‖x‖] with R hR
  obtain ⟨hL, hV⟩ := hψ.strainFreeVelocity_eq_cutoffIntegral hω hR hx hf
  have hcut := hi.bdd_mul (c := 1) (radialCutoff_contDiff R).continuous.aestronglyMeasurable
    (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (radialCutoff_mem_Icc R y).1];
                           exact (radialCutoff_mem_Icc R y).2)
  simp only [smul_eq_mul] at *
  rw [hV, ← integral_sub hL hcut]
  apply setIntegral_congr_fun isOpen_quadrant.measurableSet
  intro y _; dsimp; ring

end Boussinesq.BoundaryBlowup
