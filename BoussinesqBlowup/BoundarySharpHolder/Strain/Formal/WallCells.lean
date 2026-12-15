import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.WallWindow
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.InteriorDirectional

/-!
# The mixed strain increment on a pair of wall-crossing boxes

## Motivation
Which cell prices control the actual mixed strain when a box crosses the wall?

## The idea
Fold the commutator and combine it with the exterior and all mode subtractions.
Use the sharp rectangle estimate on the reflected part and cell prices on the difference.

## Main results
* `windowStrain_eq_integral` (all): the ordinary remainder is a single convergent pairing.
* `windowStrain_directional_le_of_cells` (all): the physical increment at its true aspect ratio.

## Relations
Uses `weighted_remainder_ux_eq_on_window` and `singularStrain_le_of_directional_caps`.

## What stays open
Shear, boxes meeting the origin, remote pairs and the numerical cell prices are not certified.
-/

noncomputable section

open Metric MeasureTheory Set Filter Topology PDE.Common PDE.Analysis
open IncompressibleFlow GreenFunction PotentialTheory.Planar IncompressibleFlow.SharpHolder
open scoped ENNReal NNReal

namespace Boussinesq.BoundaryBlowup

namespace VelocityModeParameters

open Classical in
/-- The ordinary kernel of a mixed wall-window strain. Its two folded terms retain
the four individual window masks, and the origin and mode subtractions keep their signs. -/
def windowStrainKernel (p : VelocityModeParameters) (S : Set (ℝ^2)) (x y : ℝ^2) : ℝ :=
  let k := hessianKernel 0 1
  let w := holderWeight 0
  let near := fun d ↦ if x - d ∈ S then k d * (w x - w (x-d)) else 0
  let far := fun d ↦ if x - d ∈ S then 0 else k d;
  -(symmetrizedKernel near x y + w x * (symmetrizedKernel far x y - symmetrizedKernel k 0 y)) /
    Real.pi - w x * ∑ i, p.kernel i y * p.mode i .ux x

open Classical in
/-- The canonical physical strain left after the reflected singular term is one absolutely
convergent pairing on the quadrant, including both the wall commutator and all modes. -/
theorem windowStrain_eq_integral (p : VelocityModeParameters) {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    (hodd : ∀ y, 0 ≤ y 1 → ω (coordinateReflection 0 y) = -ω y)
    (hm : ∀ i, IntegrableOn (fun y ↦ ω y * p.kernel i y) quadrant)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) {S : Set (ℝ^2)} (hS : IsCompact S) (hQ : 0 ∉ S)
    {r : ℝ} (hr : 0 < r) (hb : ball x r ⊆ S)
    (href : ∀ y ∈ S, verticalReflection (x 0) y ∈ S) {C : ℝ≥0}
    (hC : HolderSpace.directionalSeminorm 0 (1 / 2) S
      (fun y ↦ oddHalfSpaceExtension ω y * holderWeight 0 y) ≤ C) :
    IntegrableOn (fun y ↦ ω y * p.windowStrainKernel S x y) quadrant ∧
      holderWeight 0 x * p.integralApproximation.remainder ω ψ .ux x +
        singularStrain (oddHalfSpaceExtension ω) S x / Real.pi =
          ∫ y in quadrant, ω y * p.windowStrainKernel S x y := by
  let w := holderWeight 0
  let k := hessianKernel 0 1
  let W := oddHalfSpaceExtension ω
  let comm := fun d ↦ k d * (w x - w (x - d))
  let near := fun d ↦ if x - d ∈ S then comm d else 0
  let far := fun d ↦ if x - d ∈ S then 0 else k d
  let G := fun y ↦ k (x-y) * (w x - w y) * W y
  let E := fun y ↦ (symmetrizedKernel far x y - symmetrizedKernel k 0 y) * ω y
  let N := fun y ↦ symmetrizedKernel near x y * ω y
  let M := fun y ↦ ω y * ∑ i, p.kernel i y * p.mode i .ux x
  have hM : IntegrableOn M quadrant := p.integrableOn_modeSum hm .ux x
  have ho (i : Fin 2) (y : ℝ^2) : W (coordinateReflection i y) = -W y := by
    fin_cases i
    · exact oddHalfSpaceExtension_reflect_zero hodd y
    · exact oddHalfSpaceExtension_reflect_one ω y
  obtain ⟨hG, hE, hl⟩ := weighted_remainder_ux_eq_on_window p.integralApproximation hψ hω hodd
    hx hS hQ hr hb href hC
  change IntegrableOn G S at hG
  change IntegrableOn E quadrant at hE
  have hc : (fun y ↦ comm (x - y) * W y) = G := by ext y; simp [comm, G]
  obtain ⟨hN', he⟩ := integral_window_eq_folded hS.measurableSet ho (hc.symm ▸ hG)
  have heq : EqOn (fun y ↦ symmetrizedKernel near x y * W y) N quadrant :=
    fun y hy ↦ congrArg (_ * ·) (oddHalfSpaceExtension_eqOn ω hy.2)
  have hN : IntegrableOn N quadrant := hN'.congr_fun heq measurableSet_quadrant
  rw [hc, setIntegral_congr_fun measurableSet_quadrant heq] at he
  change (∫ y in S, G y) = ∫ y in quadrant, N y at he
  have hK : (fun y ↦ ω y * p.windowStrainKernel S x y) =
      (fun y ↦ (N y + w x * E y) * (-(1 / Real.pi))) - fun y ↦ w x * M y := by
    funext y; dsimp only [windowStrainKernel, M, N, E, Pi.sub_apply, w, k, far, near, comm]; ring
  have hi := (hN.add (hE.const_mul (w x))).mul_const (-(1 / Real.pi))
  rw [hK, Pi.sub_def]
  refine ⟨hi.sub (hM.const_mul _), ?_⟩
  rw [integral_sub (f := fun y ↦ (N y + w x * E y) * (-(1 / Real.pi))) hi
    (g := fun y ↦ w x * M y) (hM.const_mul _), integral_mul_const,
    integral_add (f := N) (g := fun y ↦ w x * E y) hN (hE.const_mul _),
    integral_const_mul, integral_const_mul]
  rw [p.integralApproximation_apply hm] at hl
  change w x * p.integralApproximation.remainder ω ψ .ux x =
    -(singularStrain W S x + (∫ y in S, G y) + w x * ∫ y in quadrant, E y) / Real.pi -
       w x * ∫ y in quadrant, M y at hl
  rw [he] at hl
  change w x * p.integralApproximation.remainder ω ψ .ux x + _ = _
  rw [hl]; ring

open Classical in
/-- On interior windows the wall formula gives exactly the ordinary kernel used by
the interior cell tests, pointwise before integration or bounding. -/
theorem windowStrainKernel_eq_interior (p : VelocityModeParameters) {S : Set (ℝ^2)}
    (hs : S ⊆ quadrant) (x : ℝ^2) {y : ℝ^2} (hy : y ∈ quadrant) :
    p.windowStrainKernel S x y = p.interiorStrainKernel S x y := by
  let k := hessianKernel 0 1
  let w := holderWeight 0
  have h := symmetrizedKernel_window_split k w S x y
  dsimp only at h
  rw [symmetrizedKernel_masked_inside k w hs x hy] at h
  unfold windowStrainKernel interiorStrainKernel
  dsimp only
  congr 2
  dsimp [k, w] at h
  linarith

open Classical in
/-- For upper centers even when their boxes cross a wall, the actual canonical strain
increment costs the sharp aspect term plus the folded ordinary cell prices. -/
theorem windowStrain_directional_le_of_cells (p : VelocityModeParameters) {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) {k : Fin 3} {γ : Fin 2 → ℝ} (hγ : ∀ j, 0 < γ j)
    {D : Set (ℝ^2)} (hV : velocityControl γ 1 (velocityNormWeight k) ω quadrant D < ⊤)
    (hodd : ∀ y, 0 ≤ y 1 → ω (coordinateReflection 0 y) = -ω y)
    {c : Fin p.rank → ℝ} (hm : ∀ i, ∫⁻ y in quadrant, ENNReal.ofReal
      (|p.kernel i y| / functionalWeight y) ≤ ENNReal.ofReal (c i))
    (j : Fin 2) {x z : ℝ^2} (hline : ∀ i ≠ j, x i = z i) (hne : x j ≠ z j)
    {a b₁ b₂ : ℝ} (hr : 0 < min a (min b₁ b₂)) (hsym : j = 1 → b₁ = b₂)
    (hsep : ‖x - z‖ / 2 ≤ if j = 0 then a else b₁)
    (hx : x ∈ upperHalfPlane) (hz : z ∈ upperHalfPlane) (hQ : 0 ∉ box a b₁ b₂ x ∪ box a b₁ b₂ z)
    {H : Set (ℝ^2)} (hU : box a b₁ b₂ x ∪ box a b₁ b₂ z ⊆ H)
    (href : ∀ y ∈ H, coordinateReflection 1 y ∈ H) (hH : H ∩ upperHalfPlane ⊆ D)
    {ι : Type*} [Fintype ι] (cell : ι → Set (ℝ^2)) (cover : quadrant ⊆ ⋃ i, cell i)
    {budget : ι → ℝ} (hb : ∀ i, ∫⁻ y in quadrant ∩ cell i, ENNReal.ofReal
      (|(p.windowStrainKernel (box a b₁ b₂ x) x y - p.windowStrainKernel (box a b₁ b₂ z) z y) /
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
  let W := oddHalfSpaceExtension ω
  have hω := weightedNorm_elliptic_lt_top_of_velocityControl hV
  have hmW := (hψ.locallyIntegrable_wallSource hω).aestronglyMeasurable
  have hmweight : Measurable (holderWeight 0) := by unfold holderWeight; fun_prop
  have hfin (i : Fin 2) : V / ENNReal.ofReal (γ i) < ⊤ :=
    ENNReal.div_lt_top hV.ne (ENNReal.ofReal_pos.mpr (hγ i)).ne'
  let cap (i : Fin 2) := (V / ENNReal.ofReal (γ i)).toNNReal
  have hcap (i : Fin 2) : (cap i : ℝ≥0∞) = V / ENNReal.ofReal (γ i) :=
    ENNReal.coe_toNNReal (hfin i).ne
  have hb₀ : HolderSpace.directionalSeminorm 0 (1 / 2) U (fun y ↦ W y * holderWeight 0 y) ≤
      cap 0 := by
    rw [hcap]
    exact (wall_horizontal_seminorm hU href hH).trans (directionalSeminorm_le_velocityControl_div
      (φ := velocityNormWeight k) (D₀ := quadrant) (hγ 0) (Subset.rfl : D ⊆ D))
  have hb₁ : HolderSpace.directionalSeminorm 1 (1 / 2) (U ∩ {y | (x 1 + z 1) / 2 ≤ y 1})
      (fun y ↦ W y * holderWeight 0 y) ≤ cap 1 := by
    rw [hcap]
    exact (wall_midpoint_seminorm hx hz ((inter_subset_inter_left _ hU).trans hH)).trans
      (directionalSeminorm_le_velocityControl_div (φ := velocityNormWeight k) (D₀ := quadrant)
        (hγ 1) (Subset.rfl : D ⊆ D))
  have sharp := singularStrain_le_of_directional_caps j hcap hline hne hsym hsep
    (hmW.mul hmweight.aestronglyMeasurable) hb₀ hb₁
  have hw (i : ι) : ∀ᵐ y ∂volume.restrict (quadrant ∩ cell i), 0 < velocityNormWeight k y ∧
      |ω y| * velocityNormWeight k y ≤ V.toReal := by
    apply ae_restrict_of_ae_restrict_of_subset inter_subset_left
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_quadrant] with y hy
    have hp := velocityNormWeight_pos k hy
    refine ⟨hp, ?_⟩
    simpa only [abs_mul, abs_of_pos hp] using abs_mul_le_velocityControl hy hV
  have hc : quadrant ⊆ ⋃ i, quadrant ∩ cell i := by simp [← inter_iUnion, inter_eq_left.mpr cover]
  have rep (u : ℝ^2) (hu : u ∈ upperHalfPlane) (hsub : box a b₁ b₂ u ⊆ U) :=
    p.windowStrain_eq_integral hψ hω hodd
      (fun i ↦ p.integrableOn_mul_kernel_of_control i hψ hV (hm i)) hu (isCompact_box u)
      (fun h ↦ hQ (hsub h)) hr
      (box_eq_velocityBox u ▸ ball_subset_velocityBox u)
      (fun _ hy ↦ verticalReflection_mem_box hy)
      ((HolderSpace.directionalSeminorm_mono hsub).trans hb₀)
  obtain ⟨ix, rx⟩ := rep x hx subset_union_left
  obtain ⟨iz, rz⟩ := rep z hz subset_union_right
  have row := PDE.Analysis.normalized_pair_le_of_corrected_pairings volume Real.pi_pos
    (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) _) ix iz rx rz sharp _ hc
    (fun _ ↦ velocityNormWeight k) (fun _ ↦ ENNReal.toReal_nonneg) hw hb
  have hvt : V ≠ ⊤ := hV.ne
  simpa only [ENNReal.ofReal_toReal hvt, add_mul, Finset.sum_mul, mul_comm V] using row

end VelocityModeParameters

end Boussinesq.BoundaryBlowup
