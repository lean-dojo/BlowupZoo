import BoussinesqBlowup.BoundarySharpHolder.Bounds
import BoussinesqBlowup.Boundary.Interfaces.Certificates
import BoussinesqBlowup.Boundary.Stream.HalfPlaneStream
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
import PDE.Spaces.Holder.DirectionalReflection
import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.WeightedStrain

/-!
# The singular strain integral in Part II's velocity norm

## Motivation

What does the gradient control in Part II, Lemma 2.3 give for the singular strain term?

## The idea

The control bounds the weighted vorticity's directional seminorm on every subregion. Apply
Part I, Lemmas 3.1 and 3.3 to the two rectangles, then insert the verified sharp constants.

## Main results

* `singularStrain_horizontal_le` and `singularStrain_vertical_le` (all): the normalized
  differences of the reflected strain integrals for boxes contained in the control region.
* `weighted_remainder_ux_eq` (family): that same integral in the actual strain remainder of a
  compactly supported smooth source, including rectangles crossing the wall away from the origin.

## Relations

Uses `velocityControl`, `sharpHolderConstantBounds` and PDEAtlas's
`abs_sub_div_le_strainConstant` and `abs_sub_div_le_vertical`.

## What stays open

The identity alone does not bound the exterior or the commutator, handle general sources and
the weight singularity at the origin, or assemble the remainder tables.
-/

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set IncompressibleFlow.SharpHolder
open scoped ENNReal NNReal

variable {γ : Fin 2 → ℝ} {φ ω : ℝ^2 → ℝ} {D₀ D₁ S : Set (ℝ^2)} {x z : ℝ^2}

/-- Restriction of the directional seminorm entering the gradient control to a smaller region. -/
theorem directionalSeminorm_le_velocityControl_div {j : Fin 2} (hγ : 0 < γ j) (hS : S ⊆ D₁) :
    HolderSpace.directionalSeminorm j (1 / 2) S (fun y ↦ ω y * holderWeight 0 y) ≤
      velocityControl γ 1 φ ω D₀ D₁ / ENNReal.ofReal (γ j) := by
  refine (HolderSpace.directionalSeminorm_mono hS).trans ?_
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hγ).ne')
    (Or.inl ENNReal.ofReal_ne_top)).2
  rw [mul_comm, velocityControl, one_mul]
  exact (le_iSup (fun i : Fin 2 ↦ ENNReal.ofReal (γ i) *
    HolderSpace.directionalSeminorm i (1 / 2) D₁ (fun y ↦ ω y * holderWeight 0 y)) j).trans
      (le_max_right _ _)

private theorem exists_box_seminorm_bound {j : Fin 2} (hγ : 0 < γ j) (hS : S ⊆ D₁)
    (hV : velocityControl γ 1 φ ω D₀ D₁ < ⊤) :
    ∃ C : ℝ≥0, (C : ℝ≥0∞) ≤ velocityControl γ 1 φ ω D₀ D₁ / ENNReal.ofReal (γ j) ∧
      HolderSpace.directionalSeminorm j (1 / 2) S (fun y ↦ ω y * holderWeight 0 y) ≤ C := by
  have hfin := ENNReal.div_lt_top hV.ne (ENNReal.ofReal_pos.mpr hγ).ne'
  refine ⟨_, (ENNReal.coe_toNNReal hfin.ne).le, ?_⟩
  rw [ENNReal.coe_toNNReal hfin.ne]
  exact directionalSeminorm_le_velocityControl_div hγ hS

/-- The reflected strain integral of the weighted vorticity on a rectangle, before division by π. -/
noncomputable def singularStrain (ω : ℝ^2 → ℝ) : Set (ℝ^2) → ℝ^2 → ℝ :=
  reflectedIntegral (fun y ↦ y 0 * y 1 / ‖y‖ ^ 4) (fun y ↦ ω y * holderWeight 0 y)

/-- For horizontal pairs, Lemma 3.1 and its certified constant bound the rectangular singular
strain term by the finite gradient control divided by its horizontal direction weight. -/
theorem singularStrain_horizontal_le {a b₁ b₂ : ℝ} (hxz : x 1 = z 1) (hne : x 0 ≠ z 0)
    (ha : |x 0 - z 0| / 2 ≤ a) (hS : box a b₁ b₂ x ∪ box a b₁ b₂ z ⊆ D₁)
    (hW : AEStronglyMeasurable (fun y ↦ ω y * holderWeight 0 y)) (hγ : 0 < γ 0)
    (hV : velocityControl γ 1 φ ω D₀ D₁ < ⊤) :
    ENNReal.ofReal (|singularStrain ω (box a b₁ b₂ x) x - singularStrain ω (box a b₁ b₂ z) z| /
      (Real.pi * |x 0 - z 0| ^ (1 / 2 : ℝ))) ≤ ENNReal.ofReal (HolderConstants.uxX : ℝ) *
        (velocityControl γ 1 φ ω D₀ D₁ / ENNReal.ofReal (γ 0)) := by
  obtain ⟨C, hC, hbox⟩ := exists_box_seminorm_bound hγ hS hV
  exact (abs_sub_div_le_strainConstant (fun _ ↦ rfl) hxz hne ha hW hbox).trans
    (mul_le_mul' (sharpHolderConstantBounds.strain _) hC)

/-- For vertical pairs, Lemma 3.3 uses the vertical seminorm above the midpoint and the horizontal
seminorm on both boxes. The two certified constants give the bound in the gradient control. -/
theorem singularStrain_vertical_le {a b : ℝ} (hxz : x 0 = z 0) (hne : x 1 ≠ z 1)
    (hb : |x 1 - z 1| / 2 ≤ b) (hS : box a b b x ∪ box a b b z ⊆ D₁)
    (hW : AEStronglyMeasurable (fun y ↦ ω y * holderWeight 0 y)) (hγ : ∀ j, 0 < γ j)
    (hV : velocityControl γ 1 φ ω D₀ D₁ < ⊤) :
    ENNReal.ofReal (|singularStrain ω (box a b b x) x - singularStrain ω (box a b b z) z| /
      (Real.pi * |x 1 - z 1| ^ (1 / 2 : ℝ))) ≤ ENNReal.ofReal (HolderConstants.uxX : ℝ) / 2 *
        (velocityControl γ 1 φ ω D₀ D₁ / ENNReal.ofReal (γ 1)) +
      ENNReal.ofReal ((HolderConstants.uxY : ℝ) / Real.pi) *
        (velocityControl γ 1 φ ω D₀ D₁ / ENNReal.ofReal (γ 0)) := by
  obtain ⟨Cx, hCx, hbox⟩ := exists_box_seminorm_bound (hγ 0) hS hV
  obtain ⟨Cy, hCy, hmid⟩ := exists_box_seminorm_bound (hγ 1)
    (inter_subset_left (t := {y | (x 1 + z 1) / 2 ≤ y 1}) |>.trans hS) hV
  exact (abs_sub_div_le_vertical (fun _ ↦ rfl) hxz hne hb hW hbox hmid).trans <|
    add_le_add (mul_le_mul' (ENNReal.div_le_div_right (sharpHolderConstantBounds.strain _) _) hCy)
      (mul_le_mul' (sharpHolderConstantBounds.strainCross _) hCx)

open GreenFunction PotentialTheory.Planar IncompressibleFlow

/-- Horizontal reflection in the wall preserves the horizontal seminorm of the radially weighted
odd extension. It is enough to control the upper half of a symmetric envelope of the boxes. -/
theorem wall_horizontal_seminorm {S H : Set (ℝ^2)} (hs : S ⊆ H)
    (hr : ∀ y ∈ H, PDE.Common.coordinateReflection 1 y ∈ H) (hH : H ∩ upperHalfPlane ⊆ D₁) :
    HolderSpace.directionalSeminorm 0 (1 / 2) S
      (fun y ↦ oddHalfSpaceExtension ω y * holderWeight 0 y) ≤
      HolderSpace.directionalSeminorm 0 (1 / 2) D₁ (fun y ↦ ω y * holderWeight 0 y) := by
  refine (HolderSpace.directionalSeminorm_mono hs).trans ?_
  rw [HolderSpace.directionalSeminorm_eq_of_odd_of_ne (i := 1) (by decide) hr
    (fun y ↦ by simp only [oddHalfSpaceExtension_reflect_one, holderWeight,
      PDE.Common.norm_coordinateReflection, neg_mul])]
  exact (HolderSpace.directionalSeminorm_congr (D := H ∩ upperHalfPlane)
    (g := fun y ↦ ω y * holderWeight 0 y)
    (fun y hy ↦ congrArg (· * _) (oddHalfSpaceExtension_eqOn ω hy.2))).le.trans
      (HolderSpace.directionalSeminorm_mono hH)

/-- Above the midpoint of two upper centers the extended density agrees with the original one,
even if the boxes themselves cross the wall. This is the vertical seminorm in Lemma 3.3. -/
theorem wall_midpoint_seminorm {S : Set (ℝ^2)} (hx : x ∈ upperHalfPlane) (hz : z ∈ upperHalfPlane)
    (hs : S ∩ upperHalfPlane ⊆ D₁) :
    HolderSpace.directionalSeminorm 1 (1 / 2) (S ∩ {y | (x 1 + z 1) / 2 ≤ y 1})
      (fun y ↦ oddHalfSpaceExtension ω y * holderWeight 0 y) ≤
      HolderSpace.directionalSeminorm 1 (1 / 2) D₁ (fun y ↦ ω y * holderWeight 0 y) := by
  have h y (hy : (x 1 + z 1) / 2 ≤ y 1) : y ∈ upperHalfPlane := by
    change 0 < y 1
    linarith [show 0 < x 1 from hx, show 0 < z 1 from hz]
  exact (HolderSpace.directionalSeminorm_congr (D := S ∩ {y | (x 1 + z 1) / 2 ≤ y 1})
    (g := fun y ↦ ω y * holderWeight 0 y)
    (fun y hy ↦ congrArg (· * _) (oddHalfSpaceExtension_eqOn ω (h y hy.2)))).le.trans
      (HolderSpace.directionalSeminorm_mono (fun _ hy ↦ hs ⟨hy.1, h _ hy.2⟩))

/-- The approximation kernel in (4.50), in quadrant coordinates, is the sum of the functional
kernels times their velocity modes. Only the integral representation of the individual
functionals is needed, not any of the four velocity estimates. -/
theorem VelocityApproximation.approx_eq_integral_kernel (A : VelocityApproximation)
    (hf : ∀ i, A.functional i ω = ∫ y in quadrant, ω y * A.kernel i y)
    (hi : ∀ i, IntegrableOn (fun y ↦ ω y * A.kernel i y) quadrant) (f : VelocityComponent) :
    A.approx ω f x = ∫ y in quadrant, ω y * ∑ i, A.kernel i y * A.mode i f x := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun i _ ↦ (hi i).mul_const (A.mode i f x)]
  simp [VelocityApproximation.approx, hf, integral_mul_const]

/-- On a rectangle away from the origin the weighted strain remainder consists of the reflected
integral controlled by the two directional estimates, its weight commutator, the exterior,
and the origin and finite-rank subtractions. Green uniqueness identifies the actual stream;
the localization is performed before any estimate is taken. -/
theorem weighted_remainder_ux_eq (A : VelocityApproximation) {ψ : ℝ^2 → ℝ}
    (hω : ContDiff ℝ 2 ω) (hc : HasCompactSupport ω) (ho : IsTangentiallyOdd ω)
    (hψ : IsHalfPlaneStream ω ψ) {a b₁ b₂ : ℝ} (hr : 0 < min a (min b₁ b₂))
    (hx : x ∈ upperHalfPlane) {R T H : Set (ℝ^2)} (hR : IsCompact R) (hQ : 0 ∉ R)
    (hsr : box a b₁ b₂ x ⊆ R) (hT : MeasurableSet T) (htr : T ⊆ R)
    (hS : box a b₁ b₂ x ⊆ H) (href : ∀ y ∈ H, PDE.Common.coordinateReflection 1 y ∈ H)
    (hH : H ∩ upperHalfPlane ⊆ D₁) (hγ : 0 < γ 0) (hV : velocityControl γ 1 φ ω D₀ D₁ < ⊤) :
    holderWeight 0 x * A.remainder ω ψ .ux x =
      -(holderWeight 0 x * (∫ y in univ \ R, hessianKernel 0 1 (x - y) *
          oddHalfSpaceExtension ω y) + singularStrain (oddHalfSpaceExtension ω) (box a b₁ b₂ x) x +
        (∫ y in R \ box a b₁ b₂ x, hessianKernel 0 1 (x - y) *
          (oddHalfSpaceExtension ω y * holderWeight 0 y)) +
        (∫ y in R \ T, hessianKernel 0 1 (x - y) * (holderWeight 0 x - holderWeight 0 y) *
          oddHalfSpaceExtension ω y) + ∫ y in T, hessianKernel 0 1 (x - y) *
          (holderWeight 0 x - holderWeight 0 y) * oddHalfSpaceExtension ω y) /
        Real.pi -
        holderWeight 0 x * (streamStrain ψ + A.approx ω .ux x) := by
  have hbox := box_eq_velocityBox (a := a) (b₁ := b₁) (b₂ := b₂) x
  obtain ⟨C, _, h₀⟩ := exists_box_seminorm_bound hγ (Subset.rfl : D₁ ⊆ D₁) hV
  have hbound := (wall_horizontal_seminorm hS href hH).trans h₀
  have hm : Measurable (holderWeight 0) := by unfold holderWeight; fun_prop
  have hW := integrable_oddHalfSpaceExtension hω.continuous hc
  obtain ⟨M, hM⟩ := hω.continuous.bounded_above_of_compact_support hc
  have hB := norm_oddHalfSpaceExtension_le ((norm_nonneg _).trans (hM 0)) (fun y _ ↦ hM y)
  have hn : x ≠ 0 := fun he ↦ by simpa [he] using (show 0 < x 1 from hx)
  have hw : ContinuousOn (holderWeight 0) R := fun y hy ↦
    (differentiableAt_holderWeight 0 (fun he ↦ hQ (he ▸ hy))).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun y ↦ oddHalfSpaceExtension ω y * holderWeight 0 y) R :=
    (hw.integrableOn_compact hR).bdd_mul hW.aestronglyMeasurable.restrict (.of_forall hB)
  let G := fun y ↦ holderWeight 0 x - holderWeight 0 y
  have hd : DifferentiableAt ℝ G x :=
      (differentiableAt_const _).sub (differentiableAt_holderWeight 0 hn)
  have hg := integrableOn_hessianKernel_mul_of_isBigO hR 0 1 x (F := G)
    (measurable_const.sub hm) (continuousOn_const.sub hw) (by simpa [G] using hd.isBigO_sub)
  have hcomm : IntegrableOn
      (fun y ↦ hessianKernel 0 1 (x - y) * G y * oddHalfSpaceExtension ω y) R :=
    hg.mul_bdd hW.aestronglyMeasurable.restrict (.of_forall hB)
  have hfar := hbox ▸ integrableOn_hessianKernel_compl_velocityBox 0 1
    (integrable_oddHalfSpaceExtension hω.continuous hc) x hr
  have h := weighted_strain_eq_reflected_add_integrals hessianKernel_zero_one (measurableSet_box x)
    (fun _ hy ↦ verticalReflection_mem_box hy) (isBounded_box x) hr
    (hbox ▸ ball_subset_velocityBox x)
    (hasPrincipalValueAt_halfPlaneVelocity_zero_dx hω hc hx)
    hfar (fun _ _ ↦ rfl) (hW.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (hi.mono_set hsr) hbound (hcomm.mono_set hsr)
  have hparts := regroup_frozen_exterior (measurableSet_box x)
      hR.measurableSet hT hsr htr hfar hcomm
    (weighted := fun y ↦ hessianKernel 0 1 (x - y) * (oddHalfSpaceExtension ω y * holderWeight 0 y))
    (c := holderWeight 0 x) (fun y _ ↦ by dsimp [G]; ring)
  dsimp only [G] at hparts
  have hder := ((hψ.eventuallyEq_halfSpaceGreenPotential hω hc ho hx).partialDeriv 1).partialDeriv 0
  rw [halfPlaneVelocity_zero, PDE.partialDeriv_neg] at h
  change holderWeight 0 x * (-PDE.partialDerivWithin 0 (PDE.partialDerivWithin 1 ψ
    {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x - streamStrain ψ - A.approx ω .ux x) = _
  rw [PDE.eqOn_partialDerivWithin_partialDerivWithin isOpen_upperHalfPlane
    Boussinesq.upperHalfPlane_subset_closed 1 0 hx, hder.eq_of_nhds]
  simp only [singularStrain, ← funext hessianKernel_zero_one]
  field_simp [Real.pi_ne_zero]
  simp only [← mul_assoc] at hparts
  linear_combination -h - hparts

/-- The two diagonal shears have the same whole-plane principal value but opposite half-density
corrections. This is (4.68) for the actual remainder before estimating the commutator. -/
theorem weighted_remainder_shears (A : VelocityApproximation) {ψ w : ℝ^2 → ℝ}
    (hω : ContDiff ℝ 2 ω) (hc : HasCompactSupport ω) (ho : IsTangentiallyOdd ω)
    (hψ : IsHalfPlaneStream ω ψ) (hx : x ∈ upperHalfPlane) {T : Set (ℝ^2)} (hT : MeasurableSet T)
    (hi : Integrable (fun y ↦ hessianKernel 0 0 (x - y)
      * ((w x - w y) * oddHalfSpaceExtension ω y))) :
    let pv := PDE.Analysis.principalValue univ (fun p y ↦ hessianKernel 0 0 (p - y))
      (fun y ↦ w y * oddHalfSpaceExtension ω y) x
    let comm := fun y ↦ hessianKernel 0 0 (x - y) * ((w x - w y) * oddHalfSpaceExtension ω y)
    let total := pv + (∫ y in Tᶜ, comm y) + ∫ y in T, comm y
    w x * Real.pi * (A.remainder ω ψ .uy x + A.approx ω .uy x - ω x / 2) = total ∧
      w x * Real.pi * (A.remainder ω ψ .vx x + A.approx ω .vx x + ω x / 2) = total := by
  have hu := (hasPrincipalValueAt_weighted_split hT (hasPrincipalValueAt_halfPlaneVelocity_zero_dy
    hω hc hx) hi).principalValue_eq
  have hv := (hasPrincipalValueAt_weighted_split hT (hasPrincipalValueAt_halfPlaneVelocity_one_dx
    hω hc hx) hi).principalValue_eq
  have hd := hψ.eventuallyEq_halfSpaceGreenPotential hω hc ho hx
  rw [halfPlaneVelocity_zero, PDE.partialDeriv_neg] at hu
  rw [halfPlaneVelocity_one] at hv
  dsimp only
  simp only [VelocityApproximation.remainder, sub_add_cancel, strainFreeVelocity,
    PDE.eqOn_partialDerivWithin_partialDerivWithin isOpen_upperHalfPlane
      Boussinesq.upperHalfPlane_subset_closed _ _ hx,
    ((hd.partialDeriv 1).partialDeriv 1).eq_of_nhds,
      ((hd.partialDeriv 0).partialDeriv 0).eq_of_nhds]
  constructor <;> first | linear_combination -hu | linear_combination -hv

end Boussinesq.BoundaryBlowup
