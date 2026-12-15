import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.SingularIntegral
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.UncutHessian
import Upstream.PDEAtlas.Elliptic.HalfPlane.FoldedWindow

/-!
# The physical Hessian on a wall-crossing window

## Motivation
What does the strain become when the window leaves the quadrant?

## The idea
Transfer local integrability from a compact representative, without changing the source
at infinity. Freeze the weight and subtract the commutator before reflecting.

## Main results
* `IsHalfPlaneStream.hasPrincipalValueAt_hessianWindow` (all): the local Hessian and both contacts.
* `weighted_remainder_ux_eq_on_window` (all): mixed strain, commutator and corrected exterior.

## Relations
Uses `hasPrincipalValueAt_window_of_folded`; supplies `windowStrain_eq_integral`.

## What stays open
The center lies strictly above the Dirichlet wall; the weighted window avoids the origin.
-/

noncomputable section

open Metric MeasureTheory Set Filter Topology PDE.Common
open IncompressibleFlow GreenFunction PotentialTheory.Planar PDE.Analysis
open SobolevSpace SobolevSpace.Approximation
open scoped ENNReal
namespace Boussinesq.BoundaryBlowup

open Classical in
/-- A compact continuous source represents the odd extension on any bounded window. The
cutoff radius can be chosen strictly beyond the observation point. -/
theorem IsHalfPlaneStream.exists_windowRepresentative {ω ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream ω ψ)
    (hω : weightedNorm ω ellipticWeight < ⊤) {x : ℝ^2} {S : Set (ℝ^2)} (hx : x ∈ S)
    (hbounded : Bornology.IsBounded S) :
    ∃ R : ℝ, ∃ F : ℝ^2 → ℝ, ‖x‖ < R ∧ Continuous F ∧ HasCompactSupport F ∧
      oddHalfSpaceExtension (fun y ↦ -PDE.laplacian (radialCutoff R * ψ) y) =
        oddHalfSpaceExtension F ∧
      EqOn (oddHalfSpaceExtension F) (oddHalfSpaceExtension ω) S := by
  let W := oddHalfSpaceExtension ω
  obtain ⟨R, hR⟩ := hbounded.subset_ball (0 : ℝ^2)
  have hin : ‖x‖ < R := by simpa using hR hx
  let f := fun y ↦ -PDE.laplacian (radialCutoff R * ψ) y
  have same {y : ℝ^2} (hy : ‖y‖ < R) (hu : y ∈ HalfSpace.upper 2) : f y = ω y := by
    have he : radialCutoff R * ψ =ᶠ[𝓝 y] ψ := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
      rw [Pi.mul_apply, radialCutoff_eq_one ((norm_nonneg x).trans_lt hin) hz.le, one_mul]
    exact (congrArg Neg.neg (EuclideanLaplacian.laplacian_congr_nhds he)).trans (hψ.poisson y hu)
  have hext {y : ℝ^2} (hy : y ∈ S) : oddHalfSpaceExtension f y = W y := by
    have hn : ‖y‖ < R := by simpa using hR hy
    have hn' : ‖HalfSpace.reflect 2 y‖ < R := (HalfSpace.norm_reflect (n := 2) y).trans_lt hn
    simp only [W, oddHalfSpaceExtension, Pi.sub_apply]
    congr 1
    · by_cases hu : y ∈ HalfSpace.upper 2 <;> simp [hu, same hn]
    · by_cases hl : y ∈ HalfSpace.lower 2
      · simpa [hl] using same hn' ((HalfSpace.mem_upper_reflect_iff (n := 2) (x := y)).mpr hl)
      · simp [hl]
  obtain ⟨F, hFc, hFs, _, hFeq, _⟩ :=
    hψ.exists_cutoff_source_and_jet hω ((norm_nonneg x).trans_lt hin)
  have hFe := oddHalfSpaceExtension_congr hFeq
  exact ⟨R, F, hin, hFc, hFs, hFe.symm, fun y hy ↦ (congrFun hFe y).trans (hext hy)⟩

open Classical in
/-- The local principal value on a bounded wall-crossing window is that of the odd
extension of the physical source. The fixed folded exterior already includes the origin
subtraction. The mixed strain and both diagonal contacts use the same localization. -/
theorem IsHalfPlaneStream.hasPrincipalValueAt_hessianWindow {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    (hodd : ∀ y, 0 ≤ y 1 → ω (coordinateReflection 0 y) = -ω y)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) {S : Set (ℝ^2)} (hS : MeasurableSet S)
    (hbounded : Bornology.IsBounded S) {r : ℝ} (hr : 0 < r) (hb : ball x r ⊆ S) (i j : Fin 2) :
    let k := hessianKernel i j
    let far := fun d ↦ if x - d ∈ S then 0 else k d
    let F := fun y ↦ (symmetrizedKernel far x y - symmetrizedKernel k 0 y) * ω y
    IntegrableOn F quadrant ∧ HasPrincipalValueAt S (fun p y ↦ k (p-y)) (oddHalfSpaceExtension ω) x
      (Real.pi * (PDE.partialDeriv i (PDE.partialDeriv j ψ) x +
        if i = j then ω x / 2 else streamStrain ψ) - ∫ y in quadrant, F y) := by
  intro k far F
  let W := oddHalfSpaceExtension ω
  have heW : EqOn W ω quadrant := fun _ hy ↦ oddHalfSpaceExtension_eqOn ω hy.2
  have ho (l : Fin 2) (y : ℝ^2) : W (coordinateReflection l y) = -W y := by
    fin_cases l
    · exact oddHalfSpaceExtension_reflect_zero hodd y
    · exact oddHalfSpaceExtension_reflect_one ω y
  obtain ⟨R, F', hin, _, _, he, hext⟩ :=
    hψ.exists_windowRepresentative hω (hb (mem_ball_self hr)) hbounded
  have hp := hψ.hasPrincipalValueAt_cutoffHessian hx hin i j
  rw [he] at hp
  obtain ⟨hcut, ht⟩ := hψ.foldedHessian_principalValue hω hx i j
  have rowEq (a : ℝ^2 → ℝ) : EqOn (fun y ↦ a y * ω y) (fun y ↦ a y * W y) quadrant :=
    fun y hy ↦ congrArg (a y * ·) (heW hy).symm
  obtain ⟨hi, hlim⟩ := hasPrincipalValueAt_window_of_folded (k := k) (J := symmetrizedKernel k 0)
    hS hr hb ho (hp.1.mono fun ε h ↦
      (h.mono_set (inter_subset_inter_left _ (subset_univ S))).congr_fun
      (fun y hy ↦ congrArg (k (x-y) * ·) (hext hy.1)) (hS.inter
        (measurableSet_lt measurable_const (measurable_const.sub measurable_id).norm)))
    (hcut.mono fun ε h ↦ h.congr_fun (rowEq _) GreenFunction.measurableSet_quadrant)
    (ht.congr fun ε ↦ setIntegral_congr_fun GreenFunction.measurableSet_quadrant (rowEq _))
  exact ⟨hi.congr_fun (rowEq _).symm GreenFunction.measurableSet_quadrant,
    (setIntegral_congr_fun GreenFunction.measurableSet_quadrant (rowEq _)).symm ▸ hlim⟩

open IncompressibleFlow.SharpHolder
open scoped NNReal

open Classical in
/-- For a window crossing the wall, freeze the weight only after localizing the physical
source. The commutator and the combined, counterterm-corrected exterior are integrable. -/
theorem weighted_remainder_ux_eq_on_window (A : VelocityApproximation) {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    (hodd : ∀ y, 0 ≤ y 1 → ω (coordinateReflection 0 y) = -ω y)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) {S : Set (ℝ^2)} (hS : IsCompact S) (hQ : 0 ∉ S)
    {r : ℝ} (hr : 0 < r) (hb : ball x r ⊆ S)
    (href : ∀ y ∈ S, verticalReflection (x 0) y ∈ S) {C : ℝ≥0}
    (hC : HolderSpace.directionalSeminorm 0 (1 / 2) S
      (fun y ↦ oddHalfSpaceExtension ω y * holderWeight 0 y) ≤ C) :
    let w := holderWeight 0
    let k := hessianKernel 0 1
    let W := oddHalfSpaceExtension ω
    let far := fun d ↦ if x - d ∈ S then 0 else k d
    let E := fun y ↦ (symmetrizedKernel far x y - symmetrizedKernel k 0 y) * ω y
    let G := fun y ↦ k (x - y) * (w x - w y) * W y
    IntegrableOn G S ∧ IntegrableOn E quadrant ∧ w x * A.remainder ω ψ .ux x =
      -(singularStrain W S x + (∫ y in S, G y) + w x * ∫ y in quadrant, E y) / Real.pi -
        w x * A.approx ω .ux x := by
  intro w k W far E G
  obtain ⟨_, F, _, hFc, hFs, _, heq⟩ := hψ.exists_windowRepresentative hω (hb (mem_ball_self hr))
    hS.isBounded
  have hW := integrable_oddHalfSpaceExtension hFc hFs
  obtain ⟨M, hM⟩ := hFc.bounded_above_of_compact_support hFs
  have hB := norm_oddHalfSpaceExtension_le ((norm_nonneg _).trans (hM 0)) (fun y _ ↦ hM y)
  have hw : ContinuousOn w S := fun y hy ↦
    (differentiableAt_holderWeight 0 (fun he ↦ hQ (he ▸ hy))).continuousAt.continuousWithinAt
  have hm : Measurable w := by change Measurable (holderWeight 0); unfold holderWeight; fun_prop
  have hi : IntegrableOn (fun y ↦ oddHalfSpaceExtension F y * w y) S :=
    (hw.integrableOn_compact hS).bdd_mul hW.aestronglyMeasurable.restrict (.of_forall hB)
  let D := fun y ↦ w x - w y
  have hn : x ≠ 0 := fun he ↦ hQ (he ▸ hb (mem_ball_self hr))
  have hd : DifferentiableAt ℝ D x :=
    (differentiableAt_const _).sub (differentiableAt_holderWeight 0 hn)
  have hg := integrableOn_hessianKernel_mul_of_isBigO hS 0 1 x (F := D)
    (measurable_const.sub hm) (continuousOn_const.sub hw) (by simpa [D] using hd.isBigO_sub)
  have hGF : IntegrableOn (fun y ↦ k (x - y) * D y * oddHalfSpaceExtension F y) S :=
    hg.mul_bdd hW.aestronglyMeasurable.restrict (.of_forall hB)
  have hG : IntegrableOn G S :=
    hGF.congr_fun (fun y hy ↦ congrArg (_ * ·) (heq hy)) hS.measurableSet
  have hwEq : EqOn (fun y ↦ oddHalfSpaceExtension F y * w y) (fun y ↦ W y * w y) S :=
    fun y hy ↦ congrArg (· * w y) (heq hy)
  obtain ⟨hE, hp⟩ := hψ.hasPrincipalValueAt_hessianWindow hω hodd hx hS.measurableSet hS.isBounded
    hr hb 0 1
  simp only [Fin.zero_ne_one, ite_false] at hp
  have hl := weighted_local_strain_eq_reflected hessianKernel_zero_one hS.measurableSet href
    hS.isBounded hp hwEq (hW.aestronglyMeasurable.mul hm.aestronglyMeasurable) hi
    ((HolderSpace.directionalSeminorm_congr hwEq).le.trans hC) hG
  have hR : reflectedIntegral k (fun y ↦ oddHalfSpaceExtension F y * w y) S x =
      singularStrain W S x := by
    apply setIntegral_congr_fun (hS.measurableSet.inter (measurableSet_lt_coord _))
    intro y hy
    dsimp only
    rw [heq hy.1, heq (href y hy.1), show k (x - y) = _ from hessianKernel_zero_one _]
  rw [hR] at hl
  change w x * (Real.pi * (PDE.partialDeriv 0 (PDE.partialDeriv 1 ψ) x + streamStrain ψ) -
    ∫ y in quadrant, E y) = singularStrain W S x + ∫ y in S, G y at hl
  refine ⟨hG, hE, ?_⟩
  change w x * (-PDE.partialDerivWithin 0 (PDE.partialDerivWithin 1 ψ {y | 0 ≤ y 1})
    {y | 0 ≤ y 1} x - streamStrain ψ - A.approx ω .ux x) = _
  rw [PDE.eqOn_partialDerivWithin_partialDerivWithin isOpen_upperHalfPlane
    Boussinesq.upperHalfPlane_subset_closed 1 0 hx]
  field_simp [Real.pi_ne_zero]
  linear_combination -hl

open Classical in
/-- On any bounded neighborhood the odd extension agrees with an integrable compact-source
representative. No integrability at infinity is needed for its measurability. -/
theorem IsHalfPlaneStream.locallyIntegrable_wallSource {ω ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream ω ψ)
    (hω : weightedNorm ω ellipticWeight < ⊤) : LocallyIntegrable (oddHalfSpaceExtension ω) := by
  intro x
  obtain ⟨_, F, _, hFc, hFs, _, he⟩ := hψ.exists_windowRepresentative hω
    (mem_ball_self (x := x) one_pos) isBounded_ball
  exact ⟨ball x 1, ball_mem_nhds x one_pos,
    (integrable_oddHalfSpaceExtension hFc hFs).integrableOn.congr_fun he measurableSet_ball⟩

end Boussinesq.BoundaryBlowup
