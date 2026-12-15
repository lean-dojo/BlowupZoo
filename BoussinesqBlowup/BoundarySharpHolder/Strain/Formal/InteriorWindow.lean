import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.UncutHessian
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.SingularIntegral
import Upstream.PDEAtlas.Elliptic.HalfPlane.InteriorWindow

/-!
# The physical weighted strain on an interior window

## Motivation
Where does the reflected singular integral enter the actual mixed velocity remainder?

## The idea
Localize the corrected folded Hessian. Freeze the weight on the window and reflect the
weighted density there. Local continuity makes the other images and commutator integrable.

## Main results
* `weighted_remainder_ux_eq_of_elliptic` (all): the identity at finite elliptic norm.

## Relations
Uses `IsHalfPlaneStream.foldedHessian_principalValue` and `weighted_local_strain_eq_reflected`.

## What stays open
This window does not meet either wall; no numerical row is estimated here.
-/

noncomputable section

open Metric MeasureTheory Set Filter Topology PDE.Common
open IncompressibleFlow.SharpHolder IncompressibleFlow GreenFunction PotentialTheory.Planar
open scoped ENNReal NNReal

namespace Boussinesq.BoundaryBlowup

/-- In an interior symmetric window the actual weighted mixed strain splits into the reflected
singular term, the integrable change of weight, the regular images and the corrected exterior.
No continuation or integrability of the vorticity outside the physical quadrant is required. -/
theorem weighted_remainder_ux_eq_of_elliptic (A : VelocityApproximation) {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    {S : Set (ℝ^2)} (hS : IsCompact S) (hs : S ⊆ quadrant) {x : ℝ^2} {r : ℝ} (hr : 0 < r)
    (hb : ball x r ⊆ S) (href : ∀ y ∈ S, verticalReflection (x 0) y ∈ S) {C : ℝ≥0}
    (hC : HolderSpace.directionalSeminorm 0 (1 / 2) S (fun y ↦ ω y * holderWeight 0 y) ≤ C) :
    let w := holderWeight 0
    let k := hessianKernel 0 1
    let H := fun y ↦ symmetrizedKernel k x y - symmetrizedKernel k 0 y
    let B := fun y ↦ (H y - k (x - y)) * ω y
    let G := fun y ↦ k (x - y) * (w x - w y) * ω y
    IntegrableOn B S ∧ IntegrableOn G S ∧ IntegrableOn (fun y ↦ H y * ω y) (quadrant \ S) ∧
      w x * A.remainder ω ψ .ux x = -(singularStrain ω S x + (∫ y in S, G y) +
        w x * ((∫ y in S, B y) + ∫ y in quadrant \ S, H y * ω y)) / Real.pi -
        w x * A.approx ω .ux x := by
  intro w k H B G
  have hx := hs (hb (mem_ball_self hr))
  have hw : ContinuousOn w S := fun y hy ↦
    (differentiableAt_holderWeight 0 (ne_zero_of_mem_quadrant (hs hy))).continuousAt
      |>.continuousWithinAt
  have hm : Measurable w := by change Measurable (holderWeight 0); unfold holderWeight; fun_prop
  have hW := hψ.continuousOn_source.mono hs
  have hG : IntegrableOn G S := integrableOn_hessianKernel_weight_difference hS 0 1 x hm hw
    (differentiableAt_holderWeight 0 (ne_zero_of_mem_quadrant hx)) hW
  have hi := continuousOn_symmetrizedKernel_sub_translate (k := k)
    (fun z hz ↦ (contDiffAt_hessianKernel 0 1 hz (n := 1)).continuousAt) hx
  have hO : ContinuousOn (symmetrizedKernel k 0) quadrant := by
    change ContinuousOn (fun y ↦ symmetrizedKernel (hessianKernel 0 1) 0 y) quadrant
    simp_rw [symmetrizedHessian_zero, ite_eq_right Fin.zero_ne_one]
    intro y hy
    fun_prop (disch := exact pow_ne_zero _ (norm_ne_zero_iff.mpr (ne_zero_of_mem_quadrant hy)))
  have hB : IntegrableOn B S := (((hi.sub hO).mono hs).mul hW).integrableOn_compact hS |>.congr_fun
    (fun y _ ↦ by dsimp [B, H]; ring) hS.measurableSet
  obtain ⟨hcut, hlim⟩ := hψ.foldedHessian_principalValue hω (show x ∈ upperHalfPlane from hx.2) 0 1
  simp only [Fin.zero_ne_one, ite_false] at hlim
  obtain ⟨he, hpv⟩ := hasPrincipalValueAt_local_of_folded hx hS.measurableSet hs hr hb hB hcut hlim
  let F := S.indicator (fun y ↦ ω y * w y)
  have heq : EqOn F (fun y ↦ ω y * w y) S := fun _ hy ↦ indicator_of_mem hy _
  have hF : Integrable F := ((hW.mul hw).integrableOn_compact hS).integrable_indicator
    hS.measurableSet
  have hl := weighted_local_strain_eq_reflected hessianKernel_zero_one hS.measurableSet href
    hS.isBounded hpv heq hF.aestronglyMeasurable hF.integrableOn
    ((HolderSpace.directionalSeminorm_congr heq).le.trans hC) hG
  have hreflect : reflectedIntegral k F S x = singularStrain ω S x := by
    apply setIntegral_congr_fun (hS.measurableSet.inter (measurableSet_lt_coord _))
    intro y hy
    dsimp only
    rw [heq hy.1, heq (href y hy.1), show k (x - y) = _ from hessianKernel_zero_one _]
  rw [hreflect] at hl
  change w x * (Real.pi * (PDE.partialDeriv 0 (PDE.partialDeriv 1 ψ) x + streamStrain ψ) -
    (∫ y in quadrant \ S, H y * ω y) - ∫ y in S, B y) = singularStrain ω S x + ∫ y in S, G y at hl
  refine ⟨hB, hG, he, ?_⟩
  change w x * (-PDE.partialDerivWithin 0 (PDE.partialDerivWithin 1 ψ {y | 0 ≤ y 1})
    {y | 0 ≤ y 1} x - streamStrain ψ - A.approx ω .ux x) = _
  rw [PDE.eqOn_partialDerivWithin_partialDerivWithin isOpen_upperHalfPlane
    Boussinesq.upperHalfPlane_subset_closed 1 0 hx.2]
  field_simp [Real.pi_ne_zero]
  linear_combination -hl

end Boussinesq.BoundaryBlowup
