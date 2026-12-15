import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.InteriorCells

/-!
# Pricing the inner commutator separately in an interior strain increment

## Motivation
How can the inner weight commutator be charged without including it in the cell price?

## The idea
Add its signed kernel back to the ordinary pairing. For each center the new pairing equals
the weighted remainder plus the reflected and inner terms divided by π. Normalize their
differences only after this identity, using the same source throughout.

## Main results
* `interiorStrain_eq_integral_without_commutator` (all): the corrected convergent pairing.
* `interiorStrainKernel_inner` (all): on the common window the physical image cancels pointwise.
* `interiorStrain_split_pair_le_of_cells` (all): reflected, inner and remaining cell costs.

## Relations
Uses `interiorStrain_eq_integral` and `normalized_pair_le_of_corrected_pairings`.

## What stays open
The individual numerical row budgets and the moving-window collar remain to be estimated.
-/

noncomputable section

open Metric MeasureTheory Set Filter Topology PDE.Common
open IncompressibleFlow.SharpHolder IncompressibleFlow GreenFunction PotentialTheory.Planar
open scoped ENNReal NNReal

namespace Boussinesq.BoundaryBlowup.VelocityModeParameters

/-- On the intersection of the two windows the remaining pairing has only the regular images,
the origin subtraction and the mode kernels. No estimate of the commutator is counted here. -/
theorem interiorStrainKernel_inner (p : VelocityModeParameters) {S T : Set (ℝ^2)}
    (x : ℝ^2) {y : ℝ^2} (hy : y ∈ T ∩ S) :
    let k := hessianKernel 0 1
    let w := holderWeight 0
    p.interiorStrainKernel S x y + T.indicator (fun v ↦ k (x - v) * (w x - w v)) y / Real.pi =
      -(w x * (symmetrizedKernel k x y - symmetrizedKernel k 0 y - k (x - y))) / Real.pi -
        w x * ∑ i, p.kernel i y * p.mode i .ux x := by
  dsimp only [interiorStrainKernel]; rw [indicator_of_mem hy.1, indicator_of_mem hy.2]; ring

/-- Remove the inner weight commutator from the ordinary strain kernel before pricing its
translated source increment. The reflected and commutator windows need not coincide. -/
theorem interiorStrain_eq_integral_without_commutator (p : VelocityModeParameters)
    {ω ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    (hm : ∀ i, IntegrableOn (fun y ↦ ω y * p.kernel i y) quadrant) {S T : Set (ℝ^2)}
    (hS : IsCompact S) (hs : S ⊆ quadrant) (hT : IsCompact T) (ht : T ⊆ quadrant)
    {x : ℝ^2} {r : ℝ} (hr : 0 < r) (hb : ball x r ⊆ S)
    (href : ∀ y ∈ S, verticalReflection (x 0) y ∈ S) {C : ℝ≥0}
    (hC : HolderSpace.directionalSeminorm 0 (1 / 2) S (fun y ↦ ω y * holderWeight 0 y) ≤ C) :
    let w := holderWeight 0
    let A := fun y ↦ hessianKernel 0 1 (x - y) * (w x - w y)
    let rest := fun y ↦ p.interiorStrainKernel S x y + T.indicator A y / Real.pi
    IntegrableOn (fun y ↦ ω y * rest y) quadrant ∧ w x * p.integralApproximation.remainder ω ψ
      .ux x + (singularStrain ω S x + ∫ y in T, A y * ω y) / Real.pi =
        ∫ y in quadrant, ω y * rest y := by
  intro w A rest
  obtain ⟨hi, he⟩ := p.interiorStrain_eq_integral hψ hω hm hS hs hr hb href hC
  have hx := ne_zero_of_mem_quadrant (hs (hb (mem_ball_self hr)))
  have hw : Measurable w := by unfold w holderWeight; fun_prop
  have hg := integrableOn_hessianKernel_weight_difference hT 0 1 x hw
    (fun y hy ↦ (differentiableAt_holderWeight 0 (ne_zero_of_mem_quadrant (ht hy))).continuousAt
      |>.continuousWithinAt) (differentiableAt_holderWeight 0 hx) (hψ.continuousOn_source.mono ht)
  let G := fun y ↦ A y * ω y
  have hiG : IntegrableOn (T.indicator G) quadrant := by
    rw [integrableOn_indicator_iff hT.measurableSet.nullMeasurableSet, inter_eq_left.mpr ht]
    exact hg
  have hsplit : (fun y ↦ ω y * rest y) = (fun y ↦ ω y * p.interiorStrainKernel S x y) +
      (fun y ↦ T.indicator G y * (1 / Real.pi)) := by
    funext y; dsimp only [rest, Pi.add_apply, G]; by_cases hy : y ∈ T
    · simp only [indicator_of_mem hy]; ring
    · simp [indicator_of_notMem hy]
  have hh := hi.add (hiG.mul_const (1 / Real.pi))
  rw [hsplit]
  refine ⟨hh, ?_⟩
  rw [Pi.add_def, integral_add hi (hiG.mul_const _), integral_mul_const,
    setIntegral_indicator hT.measurableSet, inter_eq_right.mpr ht, ← he]
  dsimp only [G, w]; ring

/-- Pay the reflected difference and inner translated commutator separately, then charge only
the remaining physical difference kernel on the cover. All three use the same vorticity. -/
theorem interiorStrain_split_pair_le_of_cells (p : VelocityModeParameters) {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    (hm : ∀ i, IntegrableOn (fun y ↦ ω y * p.kernel i y) quadrant)
    (S T : ℝ^2 → Set (ℝ^2)) (x z : ℝ^2) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) {C : ℝ≥0}
    (hgeom : ∀ u ∈ ({x, z} : Set _), IsCompact (S u) ∧ S u ⊆ quadrant ∧ ball u r ⊆ S u ∧
      (∀ y ∈ S u, verticalReflection (u 0) y ∈ S u) ∧ HolderSpace.directionalSeminorm 0 (1 / 2)
        (S u) (fun y ↦ ω y * holderWeight 0 y) ≤ C ∧ IsCompact (T u) ∧ T u ⊆ quadrant)
    {ι : Type*} [Fintype ι] (cell : ι → Set (ℝ^2)) (cover : quadrant ⊆ ⋃ i, cell i)
    (weight : ι → ℝ^2 → ℝ) {energy budget : ι → ℝ} (he : ∀ i, 0 ≤ energy i)
    (hw : ∀ i, ∀ᵐ y ∂volume.restrict (cell i), 0 < weight i y ∧ |ω y| * weight i y ≤ energy i)
    (sharp comm : ℝ≥0∞) :
    let w := holderWeight 0
    let A := fun u y ↦ hessianKernel 0 1 (u - y) * (w u - w y)
    let rest := fun u y ↦ p.interiorStrainKernel (S u) u y + (T u).indicator (A u) y / Real.pi
    let G := fun u ↦ ∫ y in T u, A u y * ω y
    ENNReal.ofReal (|singularStrain ω (S x) x - singularStrain ω (S z) z| / (Real.pi * d)) ≤
        sharp → ENNReal.ofReal (|G x - G z| / (Real.pi * d)) ≤ comm →
    (∀ i, ∫⁻ y in cell i, ENNReal.ofReal (|(rest x y - rest z y) / d| / weight i y) ≤
      ENNReal.ofReal (budget i)) →
    ENNReal.ofReal (|w x * p.integralApproximation.remainder ω ψ .ux x -
      w z * p.integralApproximation.remainder ω ψ .ux z| / d) ≤
      (sharp + comm) + ∑ i, ENNReal.ofReal (energy i) * ENNReal.ofReal (budget i) := by
  intro w A rest G hs hg hb
  have rep (u : ℝ^2) (hu : u ∈ ({x, z} : Set _)) := by
    obtain ⟨hS, hQ, hball, href, hC, hT, ht⟩ := hgeom u hu
    exact p.interiorStrain_eq_integral_without_commutator hψ hω hm hS hQ hT ht hr hball href hC
  obtain ⟨ix, rx⟩ := rep x (by simp)
  obtain ⟨iz, rz⟩ := rep z (by simp)
  refine PDE.Analysis.normalized_pair_le_of_corrected_pairings volume Real.pi_pos hd ix iz rx rz
    ?_ cell cover weight he hw hb
  let J := fun u ↦ singularStrain ω (S u) u
  change ENNReal.ofReal (|(J x + G x) - (J z + G z)| / (Real.pi * d)) ≤ sharp + comm
  have hp := mul_pos Real.pi_pos hd
  rw [show J x + G x - (J z + G z) = (J x - J z) + (G x - G z) by ring]
  apply (ENNReal.ofReal_le_ofReal ((div_le_div_iff_of_pos_right hp).2 (abs_add_le ..))).trans
  rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hs hg

end Boussinesq.BoundaryBlowup.VelocityModeParameters
