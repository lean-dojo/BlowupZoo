module

public import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.BiotSavart
import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.GreenRepresentation
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Laplacian.Regularity
public import PDE.FDeriv.PartialDeriv.Within
import PDE.Spaces.Sobolev.Extension.HalfSpace.Reflection.HigherOrder.ClassicalExtension

/-!
# Green representation of a stream smooth only on the physical half-plane

## Motivation
Can a compact stream be recovered from its interior source without prescribing a smooth
continuation of either one across the wall?

## The idea
Extend the stream, not its odd reflection, to a compact twice differentiable function.
Its Laplacian agrees with the source in the open half-plane, which is all that the Green
potential and the odd source extension see. Agreement up to the wall gives the within derivative.

## Main results
* `GreenFunction.exists_compact_extension_with_laplacian` (all): a globally smooth-enough
  representative preserves the prescribed interior source.
* `GreenFunction.greenRepresentation_of_contDiffOn_halfPlane` (all): the potential agrees with
  the stream on the closed half-plane, and its first derivatives there have absolute integrals.

## Relations
Uses `PDE.Analysis.exists_contDiff_compact_extension_halfSpace`,
`GreenFunction.eqOn_halfSpaceGreenPotential_neg_laplacian` and
`GreenFunction.partialDeriv_halfSpaceGreenPotential_eq_integral`.

## What stays open
This first-order result does not identify the mixed second derivative of a stream at the wall.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace PotentialTheory.Planar

namespace GreenFunction

/-- A compact `C²` stream on the closed half-plane admits a compact `C²` representative with
the same interior Poisson source. The Laplacian is local on the open half-plane. -/
theorem exists_compact_extension_with_laplacian {u f : ℝ^2 → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure (HalfSpace.upper 2))) (hc : HasCompactSupport u)
    (hf : EqOn (fun y ↦ -PDE.laplacian u y) f (HalfSpace.upper 2)) :
    ∃ ext : ℝ^2 → ℝ, ContDiff ℝ 2 ext ∧ HasCompactSupport ext ∧
      EqOn ext u (closure (HalfSpace.upper 2)) ∧
      EqOn (fun y ↦ -PDE.laplacian ext y) f (HalfSpace.upper 2) := by
  rw [HalfSpace.closure_upper_two] at hu
  obtain ⟨ext, hreg, hsupp, heq⟩ := PDE.Analysis.exists_contDiff_compact_extension_halfSpace
    (1 : Fin 2) 2 hu hc
  rw [← HalfSpace.closure_upper_two] at heq
  refine ⟨ext, hreg, hsupp, heq, fun y hy ↦ ?_⟩
  have hg : ext =ᶠ[𝓝 y] u := eventually_of_mem ((HalfSpace.isOpen_upper 2).mem_nhds hy)
    (fun _ hz ↦ heq (subset_closure hz))
  exact (congrArg Neg.neg (EuclideanLaplacian.laplacian_congr_nhds hg)).trans (hf hy)

/-- A compact stream, twice differentiable up to the wall and zero there, is the Green
potential of its interior source. Its derivatives from the physical side, including on the
wall, are absolutely convergent kernel integrals. Use a smooth extension only to apply the
whole-plane regularity results; its values on the other side cannot enter the answer. -/
theorem greenRepresentation_of_contDiffOn_halfPlane {u f : ℝ^2 → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure (HalfSpace.upper 2))) (hc : HasCompactSupport u)
    (hb : ∀ x ∈ HalfSpace.boundary 2, u x = 0)
    (hf : EqOn (fun y ↦ -PDE.laplacian u y) f (HalfSpace.upper 2)) :
    EqOn (halfSpaceGreenPotential f) u (closure (HalfSpace.upper 2)) ∧
    ∀ (j : Fin 2) (x : ℝ^2), x ∈ closure (HalfSpace.upper 2) →
      Integrable (fun y ↦ gradientKernel j (x - y) * oddHalfSpaceExtension f y) ∧
      PDE.partialDerivWithin j u (closure (HalfSpace.upper 2)) x =
        ∫ y, gradientKernel j (x - y) * oddHalfSpaceExtension f y := by
  obtain ⟨ext, hreg, hsupp, heq, hsrc⟩ := exists_compact_extension_with_laplacian hu hc hf
  let src := fun y ↦ -PDE.laplacian ext y
  change EqOn src f _ at hsrc
  have hwall : ∀ x ∈ HalfSpace.boundary 2, ext x = 0 := fun x hx ↦
    (heq (frontier_subset_closure (by rwa [HalfSpace.frontier_upper]))).trans (hb x hx)
  have hreps := eqOn_halfSpaceGreenPotential_neg_laplacian hreg hsupp hwall
  have hrep : EqOn (halfSpaceGreenPotential src) u (closure (HalfSpace.upper 2)) := hreps.trans heq
  have hcont : Continuous src := (hreg.coordinate_laplacian (k := 0) (by norm_num)).continuous.neg
  have hcomp : HasCompactSupport src := hsupp.coordinate_laplacian.neg
  refine ⟨(halfSpaceGreenPotential_congr hsrc ▸ hrep), fun j x hx ↦ ?_⟩
  rw [← oddHalfSpaceExtension_congr hsrc]
  refine ⟨integrable_gradientKernel_sub_mul_oddHalfSpaceExtension hcont hcomp j x, ?_⟩
  rw [← partialDeriv_halfSpaceGreenPotential_eq_integral hcont hcomp]
  have huniq : UniqueDiffWithinAt ℝ (closure (HalfSpace.upper 2)) x := by
    rw [HalfSpace.closure_upper_two] at hx ⊢
    exact PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1 x hx
  unfold PDE.partialDerivWithin PDE.partialDeriv
  rw [fderivWithin_congr hrep.symm (hrep hx).symm,
    (hasFDerivAt_halfSpaceGreenPotential hcont hcomp x).differentiableAt.fderivWithin huniq]

end GreenFunction
