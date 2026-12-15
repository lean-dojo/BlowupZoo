import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.InteriorWindow

/-!
# The ordinary kernel in an interior mixed strain row

## Motivation
Which difference kernel must a cell table bound after the reflected term is estimated?

## The idea
Keep the origin correction and the mode kernels in a single pairing. Inside the window
its integrability follows from the regular image and weight-difference integrals; subtract the
two complete pairings before applying the cell budgets.

## Main results
* `interiorStrain_eq_integral` (all): the canonical remainder plus the reflected term.
* `interiorStrain_pair_le_of_cells` (all): a normalized pair row from weighted cell bounds.

## Relations
Uses `weighted_remainder_ux_eq_of_elliptic` and `PDE.Analysis.integral_pair_le_of_cell_bounds`.

## What stays open
The finite cell budgets and the wall-crossing and shear estimates are not furnished here.
-/

noncomputable section

open Metric MeasureTheory Set Filter Topology PDE.Common
open IncompressibleFlow.SharpHolder IncompressibleFlow GreenFunction PotentialTheory.Planar
open scoped ENNReal NNReal

namespace Boussinesq.BoundaryBlowup.VelocityModeParameters

/-- The ordinary kernel for the weighted mixed strain after removing the window's reflected
singularity. The origin subtraction and finite rank modes are kept inside the same kernel. -/
def interiorStrainKernel (p : VelocityModeParameters) (S : Set (ℝ^2)) (x y : ℝ^2) : ℝ :=
  let k := hessianKernel 0 1
  let w := holderWeight 0;
  -(w x * (symmetrizedKernel k x y - symmetrizedKernel k 0 y) -
    S.indicator (fun z ↦ k (x - z) * w z) y) / Real.pi - w x * ∑ i, p.kernel i y * p.mode i .ux x

/-- For the canonical approximation the ordinary part of the actual strain is one convergent
pairing, not the difference of a principal value and a claimed total table bound. -/
theorem interiorStrain_eq_integral (p : VelocityModeParameters) {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    (hm : ∀ i, IntegrableOn (fun y ↦ ω y * p.kernel i y) quadrant)
    {S : Set (ℝ^2)} (hS : IsCompact S) (hs : S ⊆ quadrant) {x : ℝ^2} {r : ℝ} (hr : 0 < r)
    (hb : ball x r ⊆ S) (href : ∀ y ∈ S, verticalReflection (x 0) y ∈ S) {C : ℝ≥0}
    (hC : HolderSpace.directionalSeminorm 0 (1 / 2) S (fun y ↦ ω y * holderWeight 0 y) ≤ C) :
    IntegrableOn (fun y ↦ ω y * p.interiorStrainKernel S x y) quadrant ∧
      holderWeight 0 x * p.integralApproximation.remainder ω ψ .ux x + singularStrain ω S x /
        Real.pi = ∫ y in quadrant, ω y * p.interiorStrainKernel S x y := by
  let w := holderWeight 0
  let k := hessianKernel 0 1
  let H := fun y ↦ symmetrizedKernel k x y - symmetrizedKernel k 0 y
  let B := fun y ↦ (H y - k (x - y)) * ω y
  let G := fun y ↦ k (x - y) * (w x - w y) * ω y
  let L := fun y ↦ ω y * (w x * H y - S.indicator (fun z ↦ k (x - z) * w z) y)
  obtain ⟨hiB, hiG, hiE, he⟩ := weighted_remainder_ux_eq_of_elliptic p.integralApproximation
    hψ hω hS hs hr hb href hC
  have localEq : EqOn L (fun y ↦ w x * B y + G y) S := by
    intro y hy; dsimp [L, B, G]; rw [indicator_of_mem hy]; ring
  have farEq : EqOn L (fun y ↦ w x * (H y * ω y)) (quadrant \ S) := by
    intro y hy; dsimp [L]; rw [indicator_of_notMem hy.2]; ring
  have hL := IntegrableOn.congr_fun ((hiB.const_mul (w x)).add hiG) localEq.symm hS.measurableSet
  have hQm : MeasurableSet quadrant := measurableSet_quadrant
  have hE := IntegrableOn.congr_fun (hiE.const_mul (w x)) farEq.symm (hQm.diff hS.measurableSet)
  have hiL : IntegrableOn L quadrant := union_sdiff_cancel hs ▸ hL.union hE
  have hInt := integral_inter_add_sdiff (μ := volume) (s := quadrant) hS.measurableSet hiL
  rw [inter_eq_right.mpr hs, setIntegral_congr_fun hS.measurableSet localEq,
    integral_add (hiB.const_mul _) hiG, integral_const_mul,
    setIntegral_congr_fun (hQm.diff hS.measurableSet) farEq,
    integral_const_mul] at hInt
  let M := fun y ↦ ω y * ∑ i, p.kernel i y * p.mode i .ux x
  have hiM : IntegrableOn M quadrant := p.integrableOn_modeSum hm .ux x
  have hK : (fun y ↦ ω y * p.interiorStrainKernel S x y) =
      (fun y ↦ L y * (-(1 / Real.pi))) - fun y ↦ w x * M y := by
    funext y; dsimp [L, H, k, w, M, interiorStrainKernel]; ring
  rw [hK, Pi.sub_def, integral_sub (hiL.mul_const _) (hiM.const_mul _), integral_mul_const,
    integral_const_mul, ← hInt]
  refine ⟨(hiL.mul_const _).sub (hiM.const_mul _), ?_⟩
  rw [p.integralApproximation_apply hm] at he
  change w x * p.integralApproximation.remainder ω ψ .ux x =
    -(singularStrain ω S x + (∫ y in S, G y) + w x * ((∫ y in S, B y) +
      ∫ y in quadrant \ S, H y * ω y)) / Real.pi - w x * ∫ y in quadrant, M y at he
  change w x * p.integralApproximation.remainder ω ψ .ux x + _ = _
  rw [he]; ring

/-- A normalized increment of the actual weighted mixed strain costs its sharp reflected row
plus the cell sum for the ordinary difference kernel. The two windows may differ. -/
theorem interiorStrain_pair_le_of_cells (p : VelocityModeParameters) {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) (hω : weightedNorm ω ellipticWeight < ⊤)
    (hm : ∀ i, IntegrableOn (fun y ↦ ω y * p.kernel i y) quadrant)
    (window : ℝ^2 → Set (ℝ^2)) (x z : ℝ^2) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) {C : ℝ≥0}
    (hgeom : ∀ u ∈ ({x, z} : Set _), IsCompact (window u) ∧ window u ⊆ quadrant ∧
      ball u r ⊆ window u ∧ (∀ y ∈ window u, verticalReflection (u 0) y ∈ window u) ∧
      HolderSpace.directionalSeminorm 0 (1 / 2) (window u) (fun y ↦ ω y * holderWeight 0 y) ≤ C)
    {sharp : ℝ≥0∞} (hsharp : ENNReal.ofReal (|singularStrain ω (window x) x -
      singularStrain ω (window z) z| / (Real.pi * d)) ≤ sharp)
    {ι : Type*} [Fintype ι] (cell : ι → Set (ℝ^2)) (cover : quadrant ⊆ ⋃ i, cell i)
    (weight : ι → ℝ^2 → ℝ) {energy budget : ι → ℝ} (he : ∀ i, 0 ≤ energy i)
    (hw : ∀ i, ∀ᵐ y ∂volume.restrict (cell i), 0 < weight i y ∧ |ω y| * weight i y ≤ energy i)
    (hb : ∀ i, ∫⁻ y in cell i, ENNReal.ofReal
      (|(p.interiorStrainKernel (window x) x y - p.interiorStrainKernel (window z) z y) / d| /
        weight i y) ≤ ENNReal.ofReal (budget i)) :
    ENNReal.ofReal (|holderWeight 0 x * p.integralApproximation.remainder ω ψ .ux x -
      holderWeight 0 z * p.integralApproximation.remainder ω ψ .ux z| / d) ≤
      sharp + ∑ i, ENNReal.ofReal (energy i) * ENNReal.ofReal (budget i) := by
  have rep (u : ℝ^2) (hu : u ∈ ({x, z} : Set _)) := by
    obtain ⟨hc, hs, hball, href, hC⟩ := hgeom u hu
    exact p.interiorStrain_eq_integral hψ hω hm hc hs hr hball href hC
  obtain ⟨ix, rx⟩ := rep x (by simp)
  obtain ⟨iz, rz⟩ := rep z (by simp)
  exact PDE.Analysis.normalized_pair_le_of_corrected_pairings volume Real.pi_pos hd ix iz rx rz
    hsharp cell cover weight he hw hb

end Boussinesq.BoundaryBlowup.VelocityModeParameters
