import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.InteriorCells

/-!
# The aspect-dependent reflected cost in a physical strain increment

## Motivation
Which sharp constant pays the singular part of an actual interior mixed strain increment?

## The idea
Restrict to the union of the two boxes. There a measurable zero extension agrees with the
physical source, so the directional strain inequalities apply at the actual aspect ratio.
The finite control also bounds the raw source on each cell of the ordinary pairing.

## Main results
* `interiorStrain_directional_le_of_cells` (all): the physical pair bound in either direction.
* `interiorStrainReflectedCost_le` (all): the certified uniform bounds on the reflected cost.

## Relations
Uses `interiorStrain_pair_le_of_cells`, `abs_sub_div_le_vertical` and `sharpHolderConstantBounds`.

## What stays open
Ordinary cell charges, shear windows and far-field rows are still required.
`windowStrain_directional_le_of_cells` treats wall crossings away from the origin.
-/

noncomputable section

open Metric MeasureTheory Set Filter Topology PDE.Common
open IncompressibleFlow.SharpHolder IncompressibleFlow GreenFunction PotentialTheory.Planar
open scoped ENNReal NNReal

namespace Boussinesq.BoundaryBlowup.VelocityModeParameters

/-- The reflected cost before replacing the rectangle's aspect by a uniform bound. -/
def interiorStrainReflectedCost (j : Fin 2) (aspect : ℝ) (γ : Fin 2 → ℝ) : ℝ≥0∞ :=
  if j = 0 then strainConstant aspect / ENNReal.ofReal (γ 0) else
    strainConstant aspect / 2 / ENNReal.ofReal (γ 1) +
      strainCrossConstant aspect / ENNReal.ofReal (γ 0)

/-- The verified sharp scalar bounds also bound every individual rectangle cost. The cross
constant, unlike the horizontal one, is certified after dividing its tabulated value by π. -/
theorem interiorStrainReflectedCost_le (j : Fin 2) (aspect : ℝ) (γ : Fin 2 → ℝ) :
    interiorStrainReflectedCost j aspect γ ≤ if j = 0 then
      ENNReal.ofReal (HolderConstants.uxX : ℝ) / ENNReal.ofReal (γ 0) else
      ENNReal.ofReal (HolderConstants.uxX : ℝ) / 2 / ENNReal.ofReal (γ 1) +
      ENNReal.ofReal ((HolderConstants.uxY : ℝ) / Real.pi) / ENNReal.ofReal (γ 0) := by
  unfold interiorStrainReflectedCost
  split
  · exact ENNReal.div_le_div_right (sharpHolderConstantBounds.strain _) _
  · exact add_le_add (ENNReal.div_le_div_right
      (ENNReal.div_le_div_right (sharpHolderConstantBounds.strain _) _) _)
      (ENNReal.div_le_div_right (sharpHolderConstantBounds.strainCross _) _)

/-- The sharp cost in either direction uses the vertical seminorm only above the midpoint.
The same estimate applies to the physical source or a reflected representative. -/
theorem singularStrain_le_of_directional_caps (j : Fin 2) {x z : ℝ^2} {ω : ℝ^2 → ℝ}
    {γ : Fin 2 → ℝ} {V : ℝ≥0∞} {cap : Fin 2 → ℝ≥0} {a b₁ b₂ : ℝ}
    (hcap : ∀ i, (cap i : ℝ≥0∞) = V / ENNReal.ofReal (γ i))
    (hline : ∀ i ≠ j, x i = z i) (hne : x j ≠ z j) (hsym : j = 1 → b₁ = b₂)
    (hsep : |x j - z j| / 2 ≤ if j = 0 then a else b₁)
    (hF : AEStronglyMeasurable (fun y ↦ ω y * holderWeight 0 y) volume)
    (hhoriz : HolderSpace.directionalSeminorm 0 (1 / 2) (box a b₁ b₂ x ∪ box a b₁ b₂ z)
      (fun y ↦ ω y * holderWeight 0 y) ≤ cap 0)
    (hvert : HolderSpace.directionalSeminorm 1 (1 / 2)
      ((box a b₁ b₂ x ∪ box a b₁ b₂ z) ∩ {y | (x 1 + z 1) / 2 ≤ y 1})
      (fun y ↦ ω y * holderWeight 0 y) ≤ cap 1) :
    let aspect := (if j = 0 then max b₁ b₂ else a) / |x j - z j|
    ENNReal.ofReal (|singularStrain ω (box a b₁ b₂ x) x - singularStrain ω (box a b₁ b₂ z) z| /
      (Real.pi * |x j - z j| ^ (1 / 2 : ℝ))) ≤ interiorStrainReflectedCost j aspect γ * V := by
  intro aspect
  fin_cases j
  · have hh := abs_sub_div_le_strainConstant (fun _ ↦ rfl) (hline 1 (by decide)) hne hsep hF
      hhoriz
    rw [hcap] at hh
    exact hh.trans_eq (by change strainConstant aspect * (V / _) = strainConstant aspect / _ * V
                          simp only [ENNReal.div_eq_inv_mul]; ac_rfl)
  · obtain rfl := hsym rfl
    have hv := abs_sub_div_le_vertical (fun _ ↦ rfl) (hline 0 (by decide)) hne hsep hF hhoriz
      hvert
    rw [hcap, hcap] at hv
    apply hv.trans_eq
    change _ = (strainConstant aspect / 2 / _ + strainCrossConstant aspect / _) * V
    rw [add_mul]; simp only [ENNReal.div_eq_inv_mul]; ac_rfl

/-- The normalized interior mixed strain increment in either axial direction. The singular cost
retains the actual aspect ratio; the cell rows pay only for the ordinary difference kernel. -/
theorem interiorStrain_directional_le_of_cells (p : VelocityModeParameters) {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) {k : Fin 3} {γ : Fin 2 → ℝ} (hγ : ∀ j, 0 < γ j)
    {D : Set (ℝ^2)} (hV : velocityControl γ 1 (velocityNormWeight k) ω quadrant D < ⊤)
    {c : Fin p.rank → ℝ} (hm : ∀ i, ∫⁻ y in quadrant, ENNReal.ofReal
      (|p.kernel i y| / functionalWeight y) ≤ ENNReal.ofReal (c i))
    (j : Fin 2) {x z : ℝ^2} (hline : ∀ i ≠ j, x i = z i) (hne : x j ≠ z j)
    {a b₁ b₂ : ℝ} (hr : 0 < min a (min b₁ b₂)) (hsym : j = 1 → b₁ = b₂)
    (hsep : ‖x - z‖ / 2 ≤ if j = 0 then a else b₁)
    (hQ : box a b₁ b₂ x ∪ box a b₁ b₂ z ⊆ quadrant)
    (hD : box a b₁ b₂ x ∪ box a b₁ b₂ z ⊆ D)
    {ι : Type*} [Fintype ι] (cell : ι → Set (ℝ^2)) (cover : quadrant ⊆ ⋃ i, cell i)
    {budget : ι → ℝ} (hb : ∀ i, ∫⁻ y in quadrant ∩ cell i, ENNReal.ofReal
      (|(p.interiorStrainKernel (box a b₁ b₂ x) x y - p.interiorStrainKernel (box a b₁ b₂ z) z y) /
        ‖x - z‖ ^ (1 / 2 : ℝ)| / velocityNormWeight k y) ≤ ENNReal.ofReal (budget i)) :
    let V := velocityControl γ 1 (velocityNormWeight k) ω quadrant D
    let aspect := (if j = 0 then max b₁ b₂ else a) / ‖x - z‖
    ENNReal.ofReal (|holderWeight 0 x * p.integralApproximation.remainder ω ψ .ux x -
      holderWeight 0 z * p.integralApproximation.remainder ω ψ .ux z| / ‖x - z‖ ^ (1 / 2 : ℝ)) ≤
      (interiorStrainReflectedCost j aspect γ + ∑ i, ENNReal.ofReal (budget i)) * V := by
  have hn : ‖x - z‖ = |x j - z j| := by
    rw [← dist_eq_norm, HolderSpace.dist_eq_dist_apply hline, Real.dist_eq]
  rw [hn] at hsep; simp only [hn] at hb ⊢
  let V := velocityControl γ 1 (velocityNormWeight k) ω quadrant D
  let aspect := (if j = 0 then max b₁ b₂ else a) / |x j - z j|
  let U := box a b₁ b₂ x ∪ box a b₁ b₂ z
  let W := quadrant.indicator ω
  have hW : EqOn W ω quadrant := fun _ hy ↦ indicator_of_mem hy _
  have hmeas : AEStronglyMeasurable W := (aestronglyMeasurable_indicator_iff
    measurableSet_quadrant).2 (hψ.continuousOn_source.aestronglyMeasurable measurableSet_quadrant)
  have hweight : Measurable (holderWeight 0) := by unfold holderWeight; fun_prop
  have hF := hmeas.mul hweight.aestronglyMeasurable
  have hsub (u : ℝ^2) (hu : u ∈ ({x, z} : Set _)) : box a b₁ b₂ u ⊆ U := by
    rcases hu with rfl | hz
    · exact subset_union_left
    · obtain rfl := mem_singleton_iff.mp hz; exact subset_union_right
  have hs (u : ℝ^2) (hu : u ∈ ({x, z} : Set _)) :
      singularStrain W (box a b₁ b₂ u) u = singularStrain ω (box a b₁ b₂ u) u := by
    apply setIntegral_congr_fun ((measurableSet_box u).inter (measurableSet_lt_coord _))
    intro y hy; dsimp only
    rw [hW (hQ (hsub u hu hy.1)), hW (hQ (hsub u hu (verticalReflection_mem_box hy.1)))]
  have hC (i : Fin 2) := directionalSeminorm_le_velocityControl_div (φ := velocityNormWeight k)
    (ω := ω) (D₀ := quadrant) (hγ i) hD
  have hfin (i : Fin 2) : V / ENNReal.ofReal (γ i) < ⊤ :=
    ENNReal.div_lt_top hV.ne (ENNReal.ofReal_pos.mpr (hγ i)).ne'
  let cap (i : Fin 2) := (V / ENNReal.ofReal (γ i)).toNNReal
  have hcap (i : Fin 2) : (cap i : ℝ≥0∞) = V / ENNReal.ofReal (γ i) :=
    ENNReal.coe_toNNReal (hfin i).ne
  have hlocal (i : Fin 2) : HolderSpace.directionalSeminorm i (1 / 2) U
      (fun y ↦ W y * holderWeight 0 y) ≤ cap i := by
    rw [hcap, HolderSpace.directionalSeminorm_congr (D := U) (fun y hy ↦
      congrArg (· * holderWeight 0 y) (hW (hQ hy)))]
    exact hC i
  have hgeom (u : ℝ^2) (hu : u ∈ ({x, z} : Set _)) :=
    (HolderSpace.directionalSeminorm_mono (i := 0) (hsub u hu)).trans (hC 0)
  let cost := interiorStrainReflectedCost j aspect γ
  have sharp : ENNReal.ofReal (|singularStrain ω (box a b₁ b₂ x) x -
      singularStrain ω (box a b₁ b₂ z) z| / (Real.pi * |x j - z j| ^ (1 / 2 : ℝ))) ≤ cost * V := by
    rw [← hs x (by simp), ← hs z (by simp)]
    exact singularStrain_le_of_directional_caps j hcap hline hne hsym hsep hF (hlocal 0)
      ((HolderSpace.directionalSeminorm_mono inter_subset_left).trans (hlocal 1))
  have hw (i : ι) : ∀ᵐ y ∂volume.restrict (quadrant ∩ cell i), 0 < velocityNormWeight k y ∧
      |ω y| * velocityNormWeight k y ≤ V.toReal := by
    apply ae_restrict_of_ae_restrict_of_subset inter_subset_left
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_quadrant] with y hy
    have hp := velocityNormWeight_pos k hy
    refine ⟨hp, ?_⟩
    simpa only [abs_mul, abs_of_pos hp] using abs_mul_le_velocityControl hy hV
  have hc : quadrant ⊆ ⋃ i, quadrant ∩ cell i := by simp [← inter_iUnion, inter_eq_left.mpr cover]
  have row := p.interiorStrain_pair_le_of_cells hψ
    (weightedNorm_elliptic_lt_top_of_velocityControl hV)
    (fun i ↦ p.integrableOn_mul_kernel_of_control i hψ hV (hm i)) (box a b₁ b₂) x z hr
    (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) _) (C := cap 0)
    (fun u hu ↦ ⟨isCompact_box u, (hsub u hu).trans hQ,
      box_eq_velocityBox u ▸ ball_subset_velocityBox u, fun _ hy ↦ verticalReflection_mem_box hy,
      by rw [hcap]; exact hgeom u hu⟩)
    sharp _ hc (fun _ ↦ velocityNormWeight k) (fun _ ↦ ENNReal.toReal_nonneg) hw hb
  have hvt : V ≠ ⊤ := hV.ne
  simpa only [ENNReal.ofReal_toReal hvt, add_mul, Finset.sum_mul, mul_comm V] using row

end Boussinesq.BoundaryBlowup.VelocityModeParameters
