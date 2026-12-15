module

public import Upstream.PDEAtlas.Analysis.Approximation.StoppedRay
public import BoussinesqBlowup.Boundary.Interfaces.NonlinearTables
public import BoussinesqBlowup.Boundary.Stability.NonlinearDecomposition
import BoussinesqBlowup.Boundary.Stability.NonlinearVanishing
import PDE.FDeriv.PartialDeriv.Slices

/-!
# Averaging the mixed derivative of a planar stream

## Motivation
Can a row of slopes bound the velocity divided by its own coordinate at a fixed observation?

## The idea
Fix the transverse coordinate. Up to sign, both numerators are the transverse derivative
of the stream plus the chosen affine strain times the varying coordinate. The boundary
trace makes the initial value vanish. The two mixed derivatives agree, so both directions
use the same component of the Hessian, sampled along their own rays.

## Main results
* `abs_strainFreeRatio_le_rayAverage` (all): a stopped row controls either component,
  for arbitrary subtracted strain, including zero for the full velocity.

## Relations
Uses `RayAverageBound.abs_div_le` and `partialDerivWithin_partialDerivWithin_comm`.

## What stays open
The upper bound for the exact mixed derivative on each source cell is an input.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE PDE.Analysis.Approximation

/-- Along a fixed transverse slice, average the strain-free mixed derivative on the mesh
instead of requiring its largest value to fit the ratio price. Set `strain = 0` for the
full velocity. The observation is in the open quadrant, even on the first mesh cell. -/
theorem abs_strainFreeRatio_le_rayAverage {stream : ℝ^2 → ℝ} (axis : Fin 2) {point : ℝ^2}
    (hp : point ∈ quadrant) (regular : ContDiffOn ℝ 2 stream {y | 0 ≤ y 1})
    (trace : ∀ y : ℝ^2, y axis = 0 → 0 < y axis.rev → stream y = 0)
    {strain price : ℝ} {cost : ℝ → ℝ} (test : RayAverageBound cost (point axis) price)
    (height : ∀ t, 0 < t → |streamVelocity stream .ux (coordinateLine axis point t) - strain| ≤
      cost t) :
    |strainFreePart (streamVelocity stream) strain (planarComponent axis) point / point axis| ≤
      price := by
  let ray := coordinateLine axis point
  let half : Set (ℝ^2) := {y | 0 ≤ y 1}
  let transverse := partialDerivWithin axis.rev stream half
  have pos : ∀ j : Fin 2, 0 < point j := by
    intro j
    fin_cases j
    · exact hp.1
    · exact hp.2
  have other : ∀ t, ray t axis.rev = point axis.rev := by
    intro t
    fin_cases axis <;> simp [ray, coordinateLine, Fin.rev]
  have mem : ∀ t, 0 ≤ t → ray t ∈ half := by
    intro t ht
    change 0 ≤ (ray t) 1
    fin_cases axis <;> simp [ray, coordinateLine, ht, (pos 1).le]
  have inside : ∀ t, 0 < t → ray t ∈ upperHalfPlane := by
    intro t ht
    change 0 < (ray t) 1
    fin_cases axis <;> simp [ray, coordinateLine, ht, pos 1]
  have reg : ContDiffOn ℝ 1 transverse half := regular.partialDerivWithin (m := 1) axis.rev
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1) (by norm_num)
  have zero : transverse (ray 0) = 0 := by
    apply partialDerivWithin_eq_zero_of_ray axis.rev (mem 0 le_rfl)
      (regular.differentiableOn (by norm_num) _ (mem 0 le_rfl))
    intro t ht
    apply trace
    · fin_cases axis <;> simp [ray, coordinateLine, Fin.rev]
    · simpa [other] using add_pos_of_pos_of_nonneg (pos axis.rev) ht
  have diff (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s ↦ transverse (ray s) + strain * s)
      (partialDerivWithin axis transverse half (ray t) + strain) t := by
    have nh := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (inside t ht)
    have hd := hasDerivAt_comp_coordinateLine axis point t
      ((reg.differentiableOn one_ne_zero _ (mem t ht.le)).differentiableAt nh)
    rw [partialDerivWithin_of_mem_nhds axis nh]
    exact hd.add (hasDerivAt_const_mul (x := t) strain)
  have bound (t : ℝ) (ht : 0 < t) :
      |partialDerivWithin axis transverse half (ray t) + strain| ≤ cost t := by
    have compare := height t ht
    change |-partialDerivWithin 0 (partialDerivWithin 1 stream half) half (ray t) - strain| ≤
      cost t at compare
    rw [show ∀ a b : ℝ, -a - b = -(a + b) by intros; ring, abs_neg] at compare
    fin_cases axis
    · exact compare
    · change |partialDerivWithin 1 (partialDerivWithin 0 stream half) half (ray t) + strain| ≤ _
      rw [partialDerivWithin_partialDerivWithin_comm regular (mem t ht.le)]
      exact compare
  have cont : ContinuousOn (transverse ∘ ray) (Ici 0) :=
    reg.continuousOn.comp (contDiff_coordinateLine axis point).continuous.continuousOn
      (fun _ ht ↦ mem _ ht)
  have result := test.abs_div_le (pos axis) (by simpa using zero : transverse (ray 0) +
    strain * 0 = 0) (cont.add (continuous_const.mul continuous_id).continuousOn) diff bound
  change |(transverse (coordinateLine axis point (point axis)) + strain * point axis) /
    point axis| ≤ price at result
  rw [coordinateLine_self] at result
  fin_cases axis
  · change |(-transverse point - strain * point 0) / point 0| ≤ price
    rwa [show ∀ a b : ℝ, -a - b = -(a + b) by intros; ring, neg_div, abs_neg]
  · exact result

end Boussinesq.BoundaryBlowup
