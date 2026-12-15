import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ShellLimit
import Upstream.PDEAtlas.Elliptic.HalfPlane.InteriorHessian
import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.SymmetrizedLogKernelTaylor

/-!
# The interior pole and the exterior tail of the strain

## Motivation
Can the actual second derivative be identified without taking a derivative of the vorticity?

## The idea
Cut off the stream rather than its source. Inside the cutoff its second derivatives and
its Poisson source are unchanged. For the remote sources subtract the Hessian at the origin
before estimating the product with the vorticity.

## Main results
* `IsHalfPlaneStream.hasPrincipalValueAt_cutoffHessian` (all): the compact part gives the
  actual second derivative and its diagonal correction, even for merely continuous vorticity.
* `exists_uniform_elliptic_hessian_tail_majorant` (all finite elliptic norms): one integrable
  function bounds the folded Hessian difference for all nearby evaluation points.

## Relations
Uses `GreenFunction.hasPrincipalValueAt_hessian_of_compactStream`,
`abs_symmetrizedKernel_hessianKernel_sub_le` and `abs_le_elliptic_radial_bounds`.

## What stays open
The source in the principal value is the Laplacian of the cutoff stream. Neither the
uncut principal value on the entire class nor any of the four operator estimates follows here.
-/

noncomputable section

open MeasureTheory Set Metric PotentialTheory.Planar GreenFunction IncompressibleFlow Filter
open SobolevSpace SobolevSpace.Approximation Topology

namespace Boussinesq.BoundaryBlowup

/-- At every interior point inside the cutoff, its compact Green source recovers the actual
Hessian of the uncut stream. In particular the off-diagonal formula has no contact term.
The source of the cutoff is its full negative Laplacian, not the cutoff times vorticity. -/
theorem IsHalfPlaneStream.hasPrincipalValueAt_cutoffHessian {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) {x : ℝ^2} (hx : x ∈ upperHalfPlane) {R : ℝ} (hin : ‖x‖ < R)
    (i j : Fin 2) :
    PDE.Analysis.HasPrincipalValueAt univ (fun p y ↦ hessianKernel i j (p - y))
      (oddHalfSpaceExtension (fun y ↦ -PDE.laplacian (radialCutoff R * ψ) y)) x
      (Real.pi * (PDE.partialDeriv i (PDE.partialDeriv j ψ) x + if i = j then ω x / 2 else 0)) := by
  have hR := (norm_nonneg x).trans_lt hin
  let u := radialCutoff R * ψ
  have hg : u =ᶠ[𝓝 x] ψ := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hin] with y hy
    exact show radialCutoff R y * ψ y = ψ y by rw [radialCutoff_eq_one hR hy.le, one_mul]
  have hreg : ContDiffOn ℝ 2 u (closure (HalfSpace.upper 2)) := by
    rw [HalfSpace.closure_upper_two]
    exact ((radialCutoff_contDiff R).of_le (by simp)).contDiffOn.mul hψ.contDiffOn
  have hc : HasCompactSupport u := (radialCutoff_hasCompactSupport hR).mul_right
  have hb (y : ℝ^2) (hy : y ∈ HalfSpace.boundary 2) : u y = 0 := by
    change y 1 = 0 at hy
    have he : y = horizontalBoundaryPoint (y 0) := by ext k; fin_cases k <;> simp [hy]
    change radialCutoff R y * ψ y = 0
    rw [he, hψ.boundary, mul_zero]
  have h := hasPrincipalValueAt_hessian_of_compactStream i j hreg hc hb (Set.eqOn_refl ..)
    (show x ∈ HalfSpace.upper 2 from hx)
  rwa [((hg.partialDeriv j).partialDeriv i).eq_of_nhds,
    EuclideanLaplacian.laplacian_congr_nhds hg, hψ.poisson x hx] at h

/-- After subtracting the folded Hessian at the origin, the same integrable tail majorizes
all four entries throughout the evaluation disk. The source need not decay at infinity. -/
theorem exists_uniform_elliptic_hessian_tail_majorant {ω : ℝ^2 → ℝ}
    (hω : weightedNorm ω ellipticWeight < ⊤) {radius : ℝ} (hR : 0 < radius) :
    ∃ majorant : ℝ^2 → ℝ, IntegrableOn majorant (ball 0 (4 * radius))ᶜ ∧
      ∀ x : ℝ^2, ‖x‖ ≤ radius → ∀ i j : Fin 2, ∀ y ∈ quadrant,
        4 * radius ≤ ‖y‖ → |ω y * (symmetrizedKernel (hessianKernel i j) x y -
          symmetrizedKernel (hessianKernel i j) 0 y)| ≤ majorant y := by
  let C := (weightedNorm ω ellipticWeight).toReal / (3 / 10) * (8 * Real.pi * radius)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let bound (y : ℝ^2) := C * ‖y‖ ^ ((1/6 : ℝ) - 3)
  refine ⟨bound, ?_, ?_⟩
  · apply integrableOn_of_abs_le_of_lintegral_le measurableSet_ball.compl Subset.rfl
      (g := bound) (show Measurable bound by dsimp [bound]; fun_prop).aestronglyMeasurable
      (fun y _ ↦ (abs_of_nonneg (show 0 ≤ bound y by dsimp [bound]; positivity)).le)
    exact (lintegral_compl_ball_zero_rpow hC (by positivity) (by norm_num : (1/6 : ℝ) < 1)).le
  · intro x hx i j y hy hfar
    have hxy : 4 * ‖x‖ ≤ ‖y‖ := (by gcongr : 4 * ‖x‖ ≤ 4 * radius).trans hfar
    have hk := abs_symmetrizedKernel_hessianKernel_sub_le i j (b := 0)
      (ne_zero_of_mem_quadrant hy) hxy (by simp)
    rw [sub_zero] at hk
    have hu := (abs_le_elliptic_radial_bounds hω hy).2
    have hr := norm_pos_of_mem_quadrant hy
    rw [abs_mul]
    calc _ ≤ ((weightedNorm ω ellipticWeight).toReal / (3 / 10) * ‖y‖ ^ (1/6 : ℝ)) *
            (8 * Real.pi * radius / ‖y‖ ^ 3) := by
              exact mul_le_mul hu (hk.trans (by gcongr)) (abs_nonneg _) (by positivity)
         _ = _ := by
           dsimp [bound, C]
           rw [show (1/6 : ℝ) - 3 = 1/6 - (3 : ℕ) by norm_num, Real.rpow_sub_natCast hr.ne']
           ring

end Boussinesq.BoundaryBlowup
