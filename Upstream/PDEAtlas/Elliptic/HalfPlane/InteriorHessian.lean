module

public import Upstream.PDEAtlas.Elliptic.HalfPlane.CompactStream
public import Upstream.PDEAtlas.Elliptic.Planar.VelocityDifference
import PDE.FDeriv.Laplacian.Regularity
import PDE.FDeriv.Laplacian.Congruence
import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.GradientBounds
import PDE.FDeriv.Calculus

/-!
# Interior Hessian of a compact Dirichlet stream

## Motivation
Does the Green integral recover the actual second derivatives when the Poisson source
is only continuous in the interior?

## The idea
Extend the stream smoothly, retaining its interior source. The odd wall extension of
that source is integrable and bounded, even if it jumps at the wall. At an interior
point the Green velocity equals the stream derivative on a neighborhood. Differentiate
this velocity rather than the source and test the spherical truncations there.

## Main results
* `hasPrincipalValueAt_hessian_of_compactStream` (all): every interior Hessian entry,
  with the diagonal contact term, for compact streams twice differentiable up to the wall.

## Relations
Uses `greenRepresentation_of_contDiffOn_halfPlane` and
`PotentialTheory.Planar.hasPrincipalValueAt_hessianKernel_of_velocity_deriv`.

## What stays open
No derivative on the wall or estimate of a noncompact stream follows directly.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology PotentialTheory.Planar SobolevSpace

namespace GreenFunction

/-- For a compact Dirichlet stream, integrating the disk-truncated Hessian against its
oddly reflected interior source gives the actual Hessian at every interior point, up to
the diagonal half-density. No continuation of the physical source through the wall is assumed. -/
theorem hasPrincipalValueAt_hessian_of_compactStream {u f : ℝ^2 → ℝ} (i j : Fin 2)
    (hu : ContDiffOn ℝ 2 u (closure (HalfSpace.upper 2))) (hc : HasCompactSupport u)
    (hb : ∀ y ∈ HalfSpace.boundary 2, u y = 0)
    (hf : EqOn (fun y ↦ -PDE.laplacian u y) f (HalfSpace.upper 2))
    {x : ℝ^2} (hx : x ∈ HalfSpace.upper 2) :
    PDE.Analysis.HasPrincipalValueAt univ (fun p y ↦ hessianKernel i j (p - y))
      (oddHalfSpaceExtension f) x
      (Real.pi * (PDE.partialDeriv i (PDE.partialDeriv j u) x +
        if i = j then f x / 2 else 0)) := by
  have hnh {y : ℝ^2} (hy : y ∈ HalfSpace.upper 2) : closure (HalfSpace.upper 2) ∈ 𝓝 y :=
    mem_of_superset ((HalfSpace.isOpen_upper 2).mem_nhds hy) subset_closure
  have hd := ((PDE.contDiffAt_partialDeriv 1 ((hu x (subset_closure hx)).contDiffAt (hnh hx)) j
    ).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt (EuclideanSpace.single i (1 : ℝ))
  have hvel := (greenRepresentation_of_contDiffOn_halfPlane hu hc hb hf).2
  have heq : (fun p ↦ ∫ y, gradientKernel j (p - y) * oddHalfSpaceExtension f y) =ᶠ[𝓝 x]
      PDE.partialDeriv j u := by
    filter_upwards [(HalfSpace.isOpen_upper 2).mem_nhds hx] with y hy
    exact (hvel j y (subset_closure hy)).2.symm.trans
      (PDE.partialDerivWithin_of_mem_nhds j (hnh hy))
  have hg := hd.congr_of_eventuallyEq heq
  obtain ⟨rep, hreg, hsupp, _, hsrc⟩ := exists_compact_extension_with_laplacian hu hc hf
  let src := fun y ↦ -PDE.laplacian rep y
  have hcont : Continuous src := (hreg.coordinate_laplacian (k := 0) (by norm_num)).continuous.neg
  have hcomp : HasCompactSupport src := hsupp.coordinate_laplacian.neg
  have hodd := oddHalfSpaceExtension_congr (show EqOn src f _ from hsrc)
  rw [← hodd] at hg ⊢
  have hagree : oddHalfSpaceExtension src =ᶠ[𝓝 x] src :=
    (oddHalfSpaceExtension_eqOn src).eventuallyEq_of_mem ((HalfSpace.isOpen_upper 2).mem_nhds hx)
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuous hcont
  have hm : Measurable (oddHalfSpaceExtension src) :=
    (hcont.measurable.indicator (HalfSpace.measurableSet_upper 2)).sub
      ((hcont.measurable.comp
        (HalfSpace.reflectLinearIsometryEquiv 2).continuous.measurable).indicator
        (HalfSpace.measurableSet_lower 2))
  rw [← (show src x = f x from hsrc hx), ← hagree.eq_of_nhds]
  exact hasPrincipalValueAt_hessianKernel_of_velocity_deriv i j hm
    (integrable_oddHalfSpaceExtension hcont hcomp)
    (norm_oddHalfSpaceExtension_le ((norm_nonneg _).trans (hB 0)) (fun y _ ↦ hB y))
    (hcont.continuousAt.congr hagree.symm) hg

end GreenFunction
