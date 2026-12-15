module

public import Upstream.PDEAtlas.Elliptic.HalfPlane.CompactStream
public import PDE.Fluid.Incompressible.HalfPlane.MixedCoefficientDifference
import PDE.FDeriv.Calculus
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Laplacian.Regularity

/-!
# The interior trace of the mixed derivative of a compact half-plane stream

## Motivation
Does the mixed jet at the wall equal the quadrant moment when the source is only continuous
in the physical interior and vanishes there to positive order at the origin?

## The idea
Use a compact global representative of the stream. Its continuous Poisson source agrees with
the given one in the interior. The weighted Green estimate identifies the mixed derivative of
its potential at the origin; agreement on the closed half-plane identifies the same derivative
of the representative. Its continuous second derivatives give the interior trace.

## Main results
* `IncompressibleFlow.tendsto_mixedDeriv_compactStream` (all): the interior mixed derivative
  tends to the explicit quadrant coefficient for tangentially odd, power-bounded sources.

## Relations
Uses `GreenFunction.greenRepresentation_of_contDiffOn_halfPlane`,
`IncompressibleFlow.mixedDeriv_greenPotential_zero` and
`IncompressibleFlow.mixedDeriv_eq_of_eqOn_closedUpperHalfPlane`.

## What stays open
Removing the compact cutoff from the combined velocity and strain requires a tail estimate.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set GreenFunction SobolevSpace

namespace IncompressibleFlow

/-- For a compact Dirichlet stream with a tangentially odd source satisfying the two power
bounds of Lemma 6.5, its interior mixed derivative tends to the quadrant moment at the origin.
The limit uses the continuous second derivative of a representative of the stream, not any
derivative of the source. -/
theorem tendsto_mixedDeriv_compactStream {u f : ℝ^2 → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure (HalfSpace.upper 2))) (hc : HasCompactSupport u)
    (hb : ∀ x ∈ HalfSpace.boundary 2, u x = 0)
    (hf : EqOn (fun y ↦ -PDE.laplacian u y) f (HalfSpace.upper 2))
    (hodd : ∀ y : ℝ^2, 0 < y 1 → f (PDE.Common.coordinateReflection 0 y) = -f y)
    {a b M : ℝ} (ha : 0 < a) (hbpos : 0 < b)
    (hM : ∀ y : ℝ^2, 0 < y 1 → |f y| * (‖y‖ ^ (-a) + ‖y‖ ^ b) ≤ M) :
    Tendsto (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] u)) (𝓝[HalfSpace.upper 2] 0)
      (𝓝 (mixedCoefficient f)) := by
  obtain ⟨ext, hreg, hsupp, heq, hsrc⟩ := exists_compact_extension_with_laplacian hu hc hf
  let src := fun y ↦ -PDE.laplacian ext y
  change EqOn src f _ at hsrc
  have hcont : Continuous src := (hreg.coordinate_laplacian (k := 0) (by norm_num)).continuous.neg
  have hcomp : HasCompactSupport src := hsupp.coordinate_laplacian.neg
  have hodd' (y : ℝ^2) (hy : 0 < y 1) : src (PDE.Common.coordinateReflection 0 y) = -src y := by
    have hr : 0 < (PDE.Common.coordinateReflection 0 y) 1 := by
      rwa [PDE.Common.coordinateReflection_apply_of_ne 0 1 (by decide)]
    rw [hsrc hr, hsrc hy, hodd y hy]
  have hM' (y : ℝ^2) (hy : 0 < y 1) : |src y| * (‖y‖ ^ (-a) + ‖y‖ ^ b) ≤ M := by
    rw [hsrc hy]; exact hM y hy
  have hrepr := (greenRepresentation_of_contDiffOn_halfPlane hu hc hb hf).1
  rw [← halfSpaceGreenPotential_congr hsrc] at hrepr
  have hclosed := heq.trans hrepr.symm
  rw [HalfSpace.closure_upper_two] at hclosed
  have hr1 : ContDiff ℝ 1 (∂[(1 : Fin 2)] ext) := hreg.partialDeriv 1
  have hD := hasFDerivAt_fderiv_greenPotential_zero hcont hcomp hodd' ha hbpos hM'
  have hentry := mixedDeriv_eq_of_eqOn_closedUpperHalfPlane hclosed
    (fun _ _ ↦ (hreg.differentiable (by norm_num)).differentiableAt)
    (fun y _ ↦ (hasFDerivAt_halfSpaceGreenPotential hcont hcomp y).differentiableAt)
    ((hr1.differentiable (by norm_num)).differentiableAt)
    (hD.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0)).differentiableAt
  rw [(mixedDeriv_greenPotential_zero hcont hcomp hodd' ha hbpos hM').1] at hentry
  have hcEq : mixedCoefficient src = mixedCoefficient f := by
    unfold mixedCoefficient
    congr 1
    exact setIntegral_congr_fun measurableSet_quadrant fun y hy ↦ by rw [hsrc hy.2]
  have hlim := (hr1.continuous_partialDeriv 0).continuousAt (x := 0) |>.tendsto
  rw [← hcEq, ← hentry]
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hg : ext =ᶠ[𝓝 x] u := eventually_of_mem ((HalfSpace.isOpen_upper 2).mem_nhds hx)
    (fun _ hz ↦ heq (subset_closure hz))
  exact ((hg.partialDeriv 1).partialDeriv 0).eq_of_nhds

end IncompressibleFlow
