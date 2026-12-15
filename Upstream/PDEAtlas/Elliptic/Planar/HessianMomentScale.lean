module

public import PDE.Elliptic.PotentialTheory.FundamentalSolution.PlanarHessian
public import PDE.FDeriv.PartialDeriv.DilationFamily
public import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.QuadrantSymmetrization
import PDE.FDeriv.PartialDeriv.OpenSet
import PDE.FDeriv.Reflection.Coordinate
import PDE.Fluid.Incompressible.HalfPlane.SignedImageKernel
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Upstream.PDEAtlas.Analysis.Integration.HomogeneousMass

/-!
# Mesh powers of differentiated planar Hessian moments

## Motivation
Which outer-cell moments carry a power of the mesh length?

## The idea
The Hessian is homogeneous of degree minus two, its derivative of degree minus three.
The area factor cancels the degree of the two combined linear moments; exactly one
power of length survives for each quadratic moment. Absolute values preserve both laws.

## Main results
* `setIntegral_hessianKernel_moments_smul` (all): both scaling laws on any normalized cell.
* `setIntegral_hessianKernel_moments_coordinateReflection` (all): reflection of either mass.
* `integrableOn_hessianKernel_moments_of_isCompact` (all): finite masses away from the pole.

## Relations
Uses `hessianKernel_smul`, `partialDeriv_comp_smul` and
`Measure.setIntegral_smul_of_density_scaling`.

## What stays open
Positive scaling alone supplies neither a cover of the collar nor a bound on the normalized mass.
-/

public noncomputable section

open MeasureTheory Set PDE PDE.Common
open scoped Pointwise

namespace PotentialTheory.Planar

/-- On a positive dilation of any planar cell, the absolute linear moment mass is unchanged;
the quadratic moment mass scales by the mesh length. The active linear term stays combined. -/
theorem setIntegral_hessianKernel_moments_smul (i j axis a b : Fin 2) {h : ℝ} (hh : 0 < h)
    (S : Set (ℝ^2)) :
    let K := hessianKernel i j
    let d := partialDeriv axis K
    let linear := fun z : ℝ^2 ↦ |(if a = axis then K z else 0) + z a * d z|
    let quad := fun z : ℝ^2 ↦ |d z * z a * z b|
    (∫ z in h • S, linear z) = ∫ z in S, linear z ∧
      (∫ z in h • S, quad z) = h * ∫ z in S, quad z := by
  intro K d linear quad
  have hk : ∀ z, K (h • z) = (h ^ 2)⁻¹ * K z := hessianKernel_smul i j h
  have hd (z) : d (h • z) = (h ^ 3)⁻¹ * d z := by
    have he := partialDeriv_comp_smul axis K h z
    simp_rw [hk] at he
    rw [partialDeriv_const_mul_fun, smul_eq_mul] at he
    change (h ^ 2)⁻¹ * d z = h * d (h • z) at he
    field_simp at he ⊢; linear_combination -he
  have scale (f : ℝ^2 → ℝ) (factor : ℝ) (hrule : ∀ z, f (h • z) = factor * f z) :
      ∫ z in h • S, f z = h ^ 2 * factor * ∫ z in S, f z := by
    simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using
      Measure.setIntegral_smul_of_density_scaling volume f hh factor S (ae_of_all _ hrule)
  constructor
  · rw [scale linear ((h ^ 2)⁻¹) _]
    · field_simp
    · intro z
      dsimp only [linear]; rw [hk, hd, PiLp.smul_apply, smul_eq_mul]
      conv_rhs => rw [← abs_of_nonneg (show 0 ≤ (h ^ 2)⁻¹ by positivity), ← abs_mul]
      congr 1; split_ifs <;> field_simp; simp
  · rw [scale quad h⁻¹ _]
    · field_simp
    · intro z
      dsimp only [quad]; rw [hd]; simp only [PiLp.smul_apply, smul_eq_mul]
      conv_rhs => rw [← abs_of_nonneg (show 0 ≤ h⁻¹ by positivity), ← abs_mul]
      congr 1; field_simp

open IncompressibleFlow

/-- The absolute moment is invariant under either coordinate reflection. In the active
linear moment the same sign multiplies the whole derivative of the product. -/
theorem hessianKernel_moment_abs_coordinateReflection (i j ax l a b : Fin 2)
    (z : ℝ^2) :
    let K := hessianKernel i j
    let d := partialDeriv ax K
    let linear := fun q : ℝ^2 ↦ |(if a = ax then K q else 0) + q a * d q|
    let quad := fun q : ℝ^2 ↦ |d q * q a * q b|
    linear (coordinateReflection l z) = linear z ∧ quad (coordinateReflection l z) = quad z := by
  intro K d linear quad
  by_cases hz : z = 0
  · subst z; rw [(coordinateReflection_eq_zero_iff l 0).mpr rfl]; exact ⟨rfl, rfl⟩
  let σ : ℝ := if i = j then 1 else -1
  have hK (v : ℝ^2) : K (coordinateReflection l v) = σ * K v :=
    hessianKernel_coordinateReflection ..
  have hf := differentiableAt_hessianKernel i j (mt (coordinateReflection_eq_zero_iff l z).mp hz)
  have hd : d (coordinateReflection l z) = (if ax = l then -1 else 1) * σ * d z := by
    by_cases hal : ax = l
    · subst ax
      have he := partialDeriv_comp_coordinateReflection_same l K z hf
      simp_rw [hK] at he
      rw [partialDeriv_const_mul_fun] at he
      simpa only [ite_true, neg_one_mul, neg_mul, one_mul] using (neg_eq_iff_eq_neg.mp he.symm)
    · have he := partialDeriv_comp_coordinateReflection_of_ne l ax hal K z hf
      simp_rw [hK] at he
      rw [partialDeriv_const_mul_fun] at he
      simpa only [ite_eq_right hal, one_mul] using he.symm
  have coord (k : Fin 2) : coordinateReflection l z k = (if k = l then -1 else 1) * z k := by
    by_cases h : k = l
    · subst k; simp
    · simp [h]
  dsimp only [linear, quad]
  rw [hK, hd, coord, coord]
  by_cases ha : a = ax
  · subst a
    dsimp only [σ, ite_true]; split_ifs <;> constructor <;> apply abs_eq_abs.mpr <;>
      first | (left; ring1) | (right; ring1)
  · simp [ha, abs_mul, σ, apply_ite abs]

/-- Reflect the mass of either unsigned density without moving its source weight. -/
theorem setIntegral_hessianKernel_moments_coordinateReflection (i j ax l a b : Fin 2)
    (S : Set (ℝ^2)) :
    let K := hessianKernel i j
    let d := partialDeriv ax K
    let linear := fun z : ℝ^2 ↦ |(if a = ax then K z else 0) + z a * d z|
    let quad := fun z : ℝ^2 ↦ |d z * z a * z b|
    (∫ z in coordinateReflection l ⁻¹' S, linear z) = ∫ z in S, linear z ∧
      (∫ z in coordinateReflection l ⁻¹' S, quad z) = ∫ z in S, quad z := by
  intro K d linear quad
  constructor
  · rw [← GreenFunction.setIntegral_preimage_coordinateReflection l S linear]
    have eq : (fun z ↦ linear (coordinateReflection l z)) = linear :=
      funext (fun z ↦ (hessianKernel_moment_abs_coordinateReflection i j ax l a b z).1)
    rw [eq]
  · rw [← GreenFunction.setIntegral_preimage_coordinateReflection l S quad]
    have eq : (fun z ↦ quad (coordinateReflection l z)) = quad :=
      funext (fun z ↦ (hessianKernel_moment_abs_coordinateReflection i j ax l a b z).2)
    rw [eq]

/-- Both absolute moment masses are finite on any compact set avoiding the pole. -/
theorem integrableOn_hessianKernel_moments_of_isCompact (i j ax a b : Fin 2)
    {S : Set (ℝ^2)} (compact : IsCompact S) (avoid : 0 ∉ S) :
    let K := hessianKernel i j
    let d := partialDeriv ax K
    let linear := fun z : ℝ^2 ↦ |(if a = ax then K z else 0) + z a * d z|
    let quad := fun z : ℝ^2 ↦ |d z * z a * z b|
    IntegrableOn linear S ∧ IntegrableOn quad S := by
  intro K d linear quad
  have hn {z : ℝ^2} (hz : z ∈ S) : z ≠ 0 := fun e ↦ avoid (e ▸ hz)
  have hk : ContinuousOn K S := fun z hz ↦
    (contDiffAt_hessianKernel i j (hn hz) (n := 1)).continuousAt.continuousWithinAt
  have hd : ContinuousOn d S := fun z hz ↦
    ((contDiffAt_hessianKernel i j (hn hz) (n := 1)).partialDeriv
      (k := 0) ax (by norm_num)).continuousAt.continuousWithinAt
  have coord (c : Fin 2) : ContinuousOn (fun z : ℝ^2 ↦ z c) S :=
    (by fun_prop : Continuous _).continuousOn
  constructor
  · have hc : ContinuousOn linear S := by
      dsimp only [linear]; split_ifs <;> fun_prop
    exact hc.integrableOn_compact compact
  · exact (((hd.mul (coord a)).mul (coord b)).abs).integrableOn_compact compact

end PotentialTheory.Planar
