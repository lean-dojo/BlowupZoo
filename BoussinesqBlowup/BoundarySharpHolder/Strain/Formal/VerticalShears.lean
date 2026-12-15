import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.WallWindow
import Upstream.PDEAtlas.Analysis.Integration.PuncturedWindow

/-!
# Corrected horizontal and vertical shear increments

## Motivation
Do the two physical contacts carry the signs used by the certified shear bounds?

## The idea
Freeze the weight at each center and remove the integrable ordinary correction.
The two remaining increments use the middle-region or residual price according to the contact sign.

## Main results
* `horizontal_corrected_shears` (family): equal-height square windows, without compact support.
* `vertical_shears_on_windows` (family): both vertical prices with a decaying weighted density.

## Relations
Uses `IsHalfPlaneStream.hasPrincipalValueAt_hessianWindow` and `sharpHolderConstantBounds`.

## What stays open
The ordinary corrections, the true table entries and the distant pairs remain to be priced.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric PDE.Common PDE.Analysis
open GreenFunction PotentialTheory.Planar IncompressibleFlow IncompressibleFlow.SharpHolder
open scoped ENNReal NNReal

namespace Boussinesq.BoundaryBlowup

/-- The physical aspect weight is positive. -/
theorem sharpHolderAnisotropy_pos : 0 < sharpHolderAnisotropy := by
  rw [sharpHolderAnisotropy_eq]
  have hq (j : Fin 3) : 0 < (holderGapCoeff 0 j : ℝ) := by
    fin_cases j <;> norm_num [holderGapCoeff]
  positivity [hq 0, hq 1, hq 2]

private theorem cancelShearNormalization (a b t : ℝ) :
    |Real.pi * a - Real.pi * b| / (Real.pi * t) = |a - b| / t := by
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos, mul_div_mul_left _ _ Real.pi_ne_zero]

open Classical in
/-- Ordinary part of a weighted diagonal shear: local commutator, corrected folded exterior
and the actual approximation. The two signs have the same exterior and commutator. -/
def shearWindowOrdinary (A : VelocityApproximation) (w ω : ℝ^2 → ℝ) (S : Set (ℝ^2))
    (j : VelocityComponent) (u : ℝ^2) : ℝ :=
  let k := hessianKernel 0 0
  let far := fun d ↦ if u - d ∈ S then 0 else k d
  ((∫ y in S, k (u - y) * ((w u - w y) * oddHalfSpaceExtension ω y)) +
    w u * ∫ y in quadrant, (symmetrizedKernel far u y - symmetrizedKernel k 0 y) * ω y) /
    Real.pi - w u * A.approx ω j u

open Classical in
/-- The two physical shear contacts are opposite even on a window crossing the wall. -/
theorem shear_contacts_on_window (A : VelocityApproximation) {w ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    (ho : ∀ y, 0 ≤ y 1 → ω (coordinateReflection 0 y) = -ω y) {u : ℝ^2} (hu : u ∈ upperHalfPlane)
    {S : Set (ℝ^2)} (hS : MeasurableSet S) (hb : Bornology.IsBounded S) {r : ℝ}
    (hr : 0 < r) (hs : ball u r ⊆ S)
    (hg : IntegrableOn (fun y ↦
      hessianKernel 0 0 (u - y) * ((w u - w y) * oddHalfSpaceExtension ω y)) S) :
    let F := fun y ↦ w y * oddHalfSpaceExtension ω y
    let D := fun j ↦ w u * A.remainder ω ψ j u - shearWindowOrdinary A w ω S j u
    ∃ V, HasPrincipalValueAt S (fun p y ↦ hessianKernel 0 0 (p - y)) F u V ∧
      V + Real.pi / 2 * F u = Real.pi * D .uy ∧ V - Real.pi / 2 * F u = Real.pi * D .vx := by
  intro F D
  obtain ⟨_, hp⟩ := hψ.hasPrincipalValueAt_hessianWindow hω ho hu hS hb hr hs 0 0
  simp only [ite_true] at hp
  refine ⟨_, hp.weighted_window hS hg, ?_⟩
  have hP := hψ.poisson u hu
  simp only [PDE.laplacian, Fin.sum_univ_two] at hP
  have e : F u = w u * ω u := by dsimp only [F]; rw [oddHalfSpaceExtension_eqOn ω hu]
  rw [e]
  dsimp only [D, shearWindowOrdinary, VelocityApproximation.remainder, strainFreeVelocity]
  rw [PDE.eqOn_partialDerivWithin_partialDerivWithin isOpen_upperHalfPlane
    Boussinesq.upperHalfPlane_subset_closed 1 1 hu,
    PDE.eqOn_partialDerivWithin_partialDerivWithin isOpen_upperHalfPlane
    Boussinesq.upperHalfPlane_subset_closed 0 0 hu]
  generalize (∫ y in S, hessianKernel 0 0 (u - y) * ((w u - w y) * oddHalfSpaceExtension ω y)) = C
  generalize (∫ y in quadrant, (symmetrizedKernel
    (fun d ↦ if u - d ∈ S then 0 else hessianKernel 0 0 d) u y -
    symmetrizedKernel (hessianKernel 0 0) 0 y) * ω y) = E
  constructor
  · field_simp [Real.pi_ne_zero]; linear_combination -2 * w u * Real.pi * hP
  · field_simp [Real.pi_ne_zero]; ring

open Classical in
/-- On equal-height squares the two physical shear increments, after removal of their
ordinary terms, satisfy the certified horizontal estimates without assuming compact vorticity. -/
theorem horizontal_corrected_shears (A : VelocityApproximation) {w ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    (ho : ∀ y, 0 ≤ y 1 → ω (coordinateReflection 0 y) = -ω y) {x z : ℝ^2}
    (hx : x ∈ upperHalfPlane) (hp : x 1 = z 1) (hne : x 0 ≠ z 0) {a : ℝ}
    (ha : 2 * |x 0 - z 0| ≤ a) :
    let F := fun y ↦ w y * oddHalfSpaceExtension ω y
    let Q := box a a a
    let U := Q x ∪ Q z
    let D := fun j u ↦ w u * A.remainder ω ψ j u - shearWindowOrdinary A w ω (Q u) j u
    let G := fun u y ↦ hessianKernel 0 0 (u - y) * ((w u - w y) * oddHalfSpaceExtension ω y)
    ∀ {X Y : ℝ≥0} {L : ℝ}, AEStronglyMeasurable F → (∀ y ∈ U, |F y| ≤ L) →
      (∀ y : ℝ^2, y 1 < 0 → F y = -F !₂[y 0, -y 1]) →
      HolderSpace.directionalSeminorm 0 (1 / 2) U F ≤ X →
      HolderSpace.directionalSeminorm 1 (1 / 2) (U ∩ {y | 0 ≤ y 1}) F ≤ Y →
      IntegrableOn (G x) (Q x) → IntegrableOn (G z) (Q z) →
      let M := max (X : ℝ≥0∞) (ENNReal.ofReal (1 / sharpHolderAnisotropy) * Y)
      ENNReal.ofReal (|D .uy x - D .uy z| / |x 0 - z 0| ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal HolderConstants.uyX * M ∧
      ENNReal.ofReal (|D .vx x - D .vx z| / |x 0 - z 0| ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal HolderConstants.vxX * M := by
  intro F Q U D G X Y L hm hL hoF hX hY hGx hGz M
  have hgap := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hrad : 0 < a := by linarith
  have hz : z ∈ upperHalfPlane := show 0 < z 1 from hp ▸ (show 0 < x 1 from hx)
  have hball (u : ℝ^2) : ball u (min a (min a a)) ⊆ Q u := by
    change _ ⊆ box a a a u
    rw [box_eq_velocityBox]
    exact ball_subset_velocityBox u
  have hrep u (hu : u ∈ upperHalfPlane) (hG : IntegrableOn (G u) (Q u)) :
      ∃ V, HasPrincipalValueAt (Q u) (fun p y ↦ hessianKernel 0 0 (p - y)) F u V ∧
        V + Real.pi / 2 * F u = Real.pi * D .uy u ∧ V - Real.pi / 2 * F u = Real.pi * D .vx u :=
    shear_contacts_on_window A hψ hω ho hu (isCompact_box u).measurableSet
      (isCompact_box u).isBounded (show 0 < min a (min a a) by simpa using hrad) (hball u) hG
  obtain ⟨vx,px,sx,tx⟩ := hrep x hx hGx
  obtain ⟨vz,pz,sz,tz⟩ := hrep z hz hGz
  have plus := abs_sub_div_le_shear hessianKernel_zero_zero hp hne hx ha hm hL hoF hX hY
    px.tendsto_diff_ball pz.tendsto_diff_ball
  have minus := abs_sub_div_le_shear_residual hessianKernel_zero_zero hp hne hx ha hm hL hoF hX hY
    px.tendsto_diff_ball pz.tendsto_diff_ball
  have ht := sharpHolderAnisotropy_pos
  have hheight : 0 < 2 * x 1 / |x 0 - z 0| := div_pos (mul_pos two_pos hx) hgap
  have hwidth : 4 ≤ 2 * a / |x 0 - z 0| := (le_div_iff₀ hgap).2 (by linarith)
  rw [sx, sz, cancelShearNormalization] at plus
  rw [tx, tz, cancelShearNormalization] at minus
  exact ⟨plus.trans ((div_le_div_mul_max ht (le_shearConstant hheight hwidth)).trans
    (mul_le_mul_of_nonneg_right sharpHolderConstantBounds.shear (by positivity))),
    minus.trans ((div_le_div_mul_max ht (le_shearResidualConstant hheight hwidth)).trans
    (mul_le_mul_of_nonneg_right sharpHolderConstantBounds.shearResidual (by positivity)))⟩

/-- Weighted decay allows the missing exterior to be restored before pricing vertical pairs. -/
theorem vertical_shears_on_windows (A : VelocityApproximation) {w ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    (ho : ∀ y, 0 ≤ y 1 → ω (coordinateReflection 0 y) = -ω y) {x z : ℝ^2}
    (hx : x ∈ upperHalfPlane) (hz : z ∈ upperHalfPlane) (hp : x 0 = z 0) (hne : x 1 ≠ z 1)
    {S : ℝ^2 → Set (ℝ^2)} (hS : ∀ u, MeasurableSet (S u)) (hb : ∀ u, Bornology.IsBounded (S u))
    {r : ℝ} (hr : 0 < r) (hs : ∀ u, ball u r ⊆ S u) :
    let F := fun y ↦ w y * oddHalfSpaceExtension ω y
    let T := fun u ↦ ∫ y in univ \ S u, hessianKernel 0 0 (u - y) * F y
    let D := fun j u ↦ w u * A.remainder ω ψ j u -
      (shearWindowOrdinary A w ω (S u) j u - T u / Real.pi)
    let G := fun u y ↦ hessianKernel 0 0 (u - y) * ((w u - w y) * oddHalfSpaceExtension ω y)
    ∀ {C ε₀ : ℝ} {X Y : ℝ≥0}, AEStronglyMeasurable F → 0 < ε₀ →
      (∀ y, |F y| ≤ C * (1 + ‖y‖) ^ (-ε₀)) →
      HolderSpace.directionalSeminorm 0 (1 / 2) univ F ≤ X →
      HolderSpace.directionalSeminorm 1 (1 / 2) {y | 0 ≤ y 1} F ≤ Y →
      IntegrableOn (G x) (S x) → IntegrableOn (G z) (S z) →
      let M := max (X : ℝ≥0∞) (ENNReal.ofReal (1 / sharpHolderAnisotropy) * Y)
      ENNReal.ofReal (|D .uy x - D .uy z| / |x 1 - z 1| ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal HolderConstants.uyY * M ∧
      ENNReal.ofReal (|D .vx x - D .vx z| / |x 1 - z 1| ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal HolderConstants.vxY * M := by
  intro F T D G C ε₀ X Y hm he hd hX hY hGx hGz M
  have rep u (hu : u ∈ upperHalfPlane) (hg : IntegrableOn (G u) (S u)) :
      ∃ V, HasPrincipalValueAt univ (fun p y ↦ hessianKernel 0 0 (p - y)) F u V ∧
        V + Real.pi / 2 * F u = Real.pi * D .uy u ∧
        V - Real.pi / 2 * F u = Real.pi * D .vx u := by
    obtain ⟨v,pv,h₁,h₂⟩ := shear_contacts_on_window A hψ hω ho hu (hS u) (hb u) hr (hs u) hg
    have hi := (integrableOn_shearKernel_mul_of_decay hessianKernel_zero_zero hm he hd u hr)
    have hext : IntegrableOn (fun y ↦ hessianKernel 0 0 (u - y) * F y) (univ \ S u) := by
      apply hi.mono_set
      intro y hy
      exact le_of_not_gt fun h ↦ hy.2 (hs u (by simpa only [mem_ball, dist_eq_norm] using h))
    refine ⟨v + T u, (hasPrincipalValueAt_iff_of_ball_subset (hS u) MeasurableSet.univ
      (subset_univ _) hr (hs u) hext).1 pv, ?_⟩
    dsimp only [D]
    have hpi : Real.pi * (T u / Real.pi) = T u := by field_simp
    constructor
    · rw [mul_sub, mul_sub, hpi]
      linarith only [h₁, mul_sub Real.pi (w u * A.remainder ω ψ .uy u)
        (shearWindowOrdinary A w ω (S u) .uy u)]
    · rw [mul_sub, mul_sub, hpi]
      linarith only [h₂, mul_sub Real.pi (w u * A.remainder ω ψ .vx u)
        (shearWindowOrdinary A w ω (S u) .vx u)]
  obtain ⟨_,px,ix,jx⟩ := rep x hx hGx
  obtain ⟨_,pz,iz,jz⟩ := rep z hz hGz
  have ht := sharpHolderAnisotropy_pos
  have hx' : 0 < x 1 := hx
  have hz' : 0 < z 1 := hz
  have hratio : 1 < (x 1 + z 1) / |x 1 - z 1| := by
    rw [lt_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne)), one_mul, abs_lt]
    constructor <;> linarith
  have plus := abs_sub_div_le_shear_vertical_mid hessianKernel_zero_zero hm he hd hX hY hp hne
    hx' hz' px.tendsto_diff_ball pz.tendsto_diff_ball
  have minus := abs_sub_div_le_shear_vertical hessianKernel_zero_zero hm he hd hX hY hp hne
    hx' hz' px.tendsto_diff_ball pz.tendsto_diff_ball (s := -1) (by norm_num)
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at minus
  rw [ix, iz, cancelShearNormalization] at plus
  rw [jx, jz, cancelShearNormalization] at minus
  exact ⟨plus.trans ((div_le_shearVerticalConstant_mul ht hratio X Y).trans
    (mul_le_mul_of_nonneg_right sharpHolderConstantBounds.shearVertical (by positivity))),
    minus.trans ((div_le_shearVerticalResidualConstant_mul ht X Y).trans
    (mul_le_mul_of_nonneg_right sharpHolderConstantBounds.shearVerticalResidual (by positivity)))⟩

end Boussinesq.BoundaryBlowup
