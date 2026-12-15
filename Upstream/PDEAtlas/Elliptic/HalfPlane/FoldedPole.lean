import PDE.Fluid.Incompressible.HalfPlane.SignedImageKernel
import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.QuadrantSymmetrization
import Upstream.PDEAtlas.Elliptic.HalfPlane.InteriorHessian

/-!
# Disk truncation and differentiation of a signed image kernel

## Motivation
How does a planar principal value restrict to the quadrant for a doubly odd source?

## The idea
Remove the disk in the translation kernel before taking the four images. Reflection preserves
measure, so each image is integrable at the same radii. Away from the images, differentiate
the four smooth gradients separately; their Hessians at the origin cancel on the diagonal.

## Main results
* `GreenFunction.folded_principalValue` (all): the folded truncations have the planar limit.
* `GreenFunction.hasDerivAt_symmetrizedGradient_line` (all): differentiation away from the poles.

## Relations
Uses `integral_mul_eq_setIntegral_quadrant_symmetrizedKernel` and `partialDeriv_gradientKernel`.

## What stays open
Folding by itself neither supplies a principal value nor bounds it.
-/

noncomputable section

open Set MeasureTheory Filter Topology PDE.Common PotentialTheory.Planar IncompressibleFlow

namespace GreenFunction

/-- At a separated evaluation point the directional derivative commutes with the four images. -/
theorem hasDerivAt_symmetrizedGradient_line (i j : Fin 2) (x y : ℝ^2) (t : ℝ)
    (hfar : ‖x + t • EuclideanSpace.single i 1‖ < ‖y‖) :
    let p := fun s : ℝ ↦ x + s • EuclideanSpace.single i 1
    HasDerivAt (fun s ↦ symmetrizedKernel (gradientKernel j) (p s) y)
      (symmetrizedKernel (hessianKernel i j) (p t) y / Real.pi) t := by
  intro p
  have hp := ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have trans (v : ℝ^2) (hv : ‖v‖ = ‖y‖) : HasDerivAt
      (fun s ↦ gradientKernel j (p s - v)) (hessianKernel i j (p t - v) / Real.pi) t := by
    have hn : p t - v ≠ 0 :=
      sub_ne_zero.mpr (fun he ↦ (ne_of_lt hfar) ((congrArg norm he).trans hv))
    have hg := ((contDiffAt_gradientKernel j hn (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
    simpa [Function.comp_def, p, ← partialDeriv_gradientKernel i j hn, PDE.partialDeriv] using!
      hg.comp_hasDerivAt t (hp.sub_const v)
  have h := (((trans y rfl).sub (trans _ (PDE.Common.norm_coordinateReflection 0 y))).sub
    (trans _ (PDE.Common.norm_coordinateReflection 1 y))).add (trans (-y) (norm_neg _))
  simpa only [symmetrizedKernel, sub_neg_eq_add, sub_div, add_div, Pi.sub_def, Pi.add_def] using h

/-- The signed origin kernel vanishes on the diagonal and quadruples the mixed moment. -/
theorem symmetrizedHessian_zero (i j : Fin 2) (y : ℝ^2) :
    symmetrizedKernel (hessianKernel i j) 0 y =
      if i = j then 0 else 4 * (y 0 * y 1 / ‖y‖ ^ 4) := by
  rw [symmetrizedKernel_eq_signedImageKernel, signedImageKernel_zero_left
    (hessianKernel_coordinateReflection i j 0) (hessianKernel_coordinateReflection i j 1)]
  fin_cases i <;> fin_cases j <;> norm_num [hessianKernel_zero_one, hessianKernel_one_zero]

/-- Remove a disk about the pole in the translation kernel before taking its images. -/
def diskTruncatedKernel (k : ℝ^2 → ℝ) (ε : ℝ) (z : ℝ^2) : ℝ := if ε < ‖z‖ then k z else 0

/-- A doubly odd source folds onto the quadrant with a separate disk for each image.
Reflection preserves absolute integrability at each admissible truncation radius. -/
theorem folded_principalValue {k W : ℝ^2 → ℝ} {x : ℝ^2} {v : ℝ}
    (ho : ∀ i y, W (coordinateReflection i y) = -W y)
    (hpv : PDE.Analysis.HasPrincipalValueAt univ (fun p y ↦ k (p - y)) W x v) :
    let row := fun ε y ↦ symmetrizedKernel (diskTruncatedKernel k ε) x y * W y
    (∀ᶠ ε in 𝓝[>] 0, IntegrableOn (row ε) quadrant) ∧
      Tendsto (fun ε ↦ ∫ y in quadrant, row ε y) (𝓝[>] 0) (𝓝 v) := by
  intro row
  suffices h : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (row ε) quadrant ∧
    PDE.Analysis.principalValueTruncation univ (fun p y ↦ k (p - y)) W x ε =
        ∫ y in quadrant, row ε y from
    ⟨h.mono fun _ ha ↦ ha.1, hpv.2.congr' (h.mono fun _ ha ↦ ha.2)⟩
  filter_upwards [hpv.1] with ε hε
  let S := {y : ℝ^2 | ε < ‖x - y‖}
  let g := fun y ↦ diskTruncatedKernel k ε (x - y) * W y
  have hm : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_id).norm
  have he : g = S.indicator (fun y ↦ k (x - y) * W y) := by
    funext y
    simp only [g, S, diskTruncatedKernel, Set.indicator, mem_ofPred_eq]; split <;> simp_all
  have hg : Integrable g := by
    rw [he, integrable_indicator_iff hm]
    simpa only [univ_inter] using hε
  have ht (i : Fin 2) := (measurePreserving_coordinateReflection i).integrable_comp_of_integrable hg
  have ht₂ :=
    (measurePreserving_coordinateReflection (n := 2) 1).integrable_comp_of_integrable (ht 0)
  have hi := (((hg.add (ht 0)).add (ht 1)).add ht₂).integrableOn (s := quadrant)
  constructor
  · apply hi.congr_fun _ measurableSet_quadrant
    intro y _
    simp only [Function.comp_def, Pi.add_apply, g, row, symmetrizedKernel, ho, neg_neg,
      coordinateReflection_zero_one, sub_neg_eq_add, mul_neg]
    ring
  · have hf := integral_mul_eq_setIntegral_quadrant_symmetrizedKernel x (ho 0) (ho 1) hg
    change (∫ y, g y) = _ at hf
    rw [he, integral_indicator hm] at hf
    simpa only [PDE.Analysis.principalValueTruncation, univ_inter, S] using hf

/-- No image is truncated when the radial gap exceeds the disk radius. -/
theorem symmetrizedKernel_diskTruncatedKernel_of_far (k : ℝ^2 → ℝ) {ε : ℝ} {x y : ℝ^2}
    (h : ε < ‖y‖ - ‖x‖) :
    symmetrizedKernel (diskTruncatedKernel k ε) x y = symmetrizedKernel k x y := by
  have sub (z : ℝ^2) (hz : ‖z‖ = ‖y‖) : ε < ‖x - z‖ := by
    have ht := norm_sub_norm_le z x
    rw [norm_sub_rev z x, hz] at ht
    linarith
  have hn := sub (-y) (norm_neg _)
  rw [sub_neg_eq_add] at hn
  simp only [symmetrizedKernel, diskTruncatedKernel, ite_eq_left (sub y rfl),
    ite_eq_left (sub _ (norm_coordinateReflection 0 y)),
    ite_eq_left (sub _ (norm_coordinateReflection 1 y)),
    ite_eq_left hn]

end GreenFunction
