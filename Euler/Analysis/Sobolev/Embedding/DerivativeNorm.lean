/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Basic
public import Euler.Analysis.Sobolev.Products.Estimates
import Mathlib.Algebra.Order.Chebyshev
import PDE.Analysis.Normed.PiLp.CompareExp

/-!
# The Fourier `H³` norm and third directional derivatives

The weight `(1 + |ξ|²)^{3/2}` is bounded by `(d + 1)² (1 + ∑ᵢ |ξᵢ|³)`
(`besselWeight_three_le_pure_three`, from `(1 + ∑ᵢ|ξᵢ|)³` and the power mean inequality).
Since `𝓕(∂ᵢ³ f)(ξ) = (2πi ξᵢ)³ 𝓕f(ξ)`, this gives
`‖f‖_{H³} ≤ (d + 1)² (‖f‖_{L²} + (2π)^{-3} ∑ᵢ ‖∂ᵢ³ f‖_{L²})`
(`sobolevNorm_three_le_pure_derivatives`). In dimension four, the dimension of the lifted
cylinder `ℝ³ × 𝕋`, combining this with the Fourier embedding gives a pointwise bound by
`L²` norms of pure third derivatives (`pointwise_le_L2_third_derivatives`). The file also
records the coordinate bound `‖T‖ ≤ ∑_w ‖T(e_{w₁}, …, e_{wₙ})‖` for multilinear maps, used
throughout to pass between tensor norms and coordinate derivatives. The bound
`‖ξ‖ ≤ ∑ᵢ |ξᵢ|` is LeanPDE's `PiLp.norm_le_sum_norm`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

namespace Euler.SobolevDerivativeNorm

open MeasureTheory FourierTransform Euler.Sobolev Euler.SobolevProducts
open scoped SchwartzMap ENNReal ContDiff LineDeriv

/-- The operator norm of an `n`-linear map on `ℝ^d` is at most the sum of its values on all
`n`-tuples of coordinate vectors. -/
theorem multilinear_norm_le_coordinate_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d n : ℕ) (T : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ^d) F) :
    ‖T‖ ≤ ∑ w : Fin n → Fin d,
      ‖T (fun j ↦ EuclideanSpace.single (w j) 1)‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))
  intro m
  have hm (j : Fin n) : (∑ i : Fin d, (m j i) • EuclideanSpace.single i (1 : ℝ)) = m j := by
    ext i
    simp [Pi.single_apply, mul_ite]
  have hexpand : T m = ∑ w : Fin n → Fin d,
      T (fun j ↦ (m j (w j)) • EuclideanSpace.single (w j) (1 : ℝ)) := by
    change T.toMultilinearMap m = ∑ w : Fin n → Fin d,
      T.toMultilinearMap (fun j ↦ (m j (w j)) • EuclideanSpace.single (w j) (1 : ℝ))
    have h := T.toMultilinearMap.map_sum
      (fun (j : Fin n) (i : Fin d) ↦ (m j i) • EuclideanSpace.single i (1 : ℝ))
    simpa only [hm] using h
  rw [hexpand]
  calc
    _ ≤ ∑ w : Fin n → Fin d,
        ‖T (fun j ↦ (m j (w j)) • EuclideanSpace.single (w j) (1 : ℝ))‖ := norm_sum_le _ _
    _ = ∑ w : Fin n → Fin d, (∏ j, ‖m j (w j)‖) *
        ‖T (fun j ↦ EuclideanSpace.single (w j) (1 : ℝ))‖ := by
      apply Finset.sum_congr rfl
      intro w _
      rw [T.map_smul_univ, norm_smul, norm_prod]
    _ ≤ ∑ w : Fin n → Fin d, (∏ j, ‖m j‖) *
        ‖T (fun j ↦ EuclideanSpace.single (w j) (1 : ℝ))‖ := by
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          (fun j _ ↦ PiLp.norm_apply_le (m j) (w j))
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- `(1 + |ξ|²)^{1/2} ≤ 1 + ∑ᵢ |ξᵢ|`. -/
private theorem besselWeight_one_le_coordinate_sum (d : ℕ) (ξ : ℝ^d) :
    besselWeight d 1 ξ ≤ 1 + ∑ i, ‖ξ i‖ := by
  have h : besselWeight d 1 ξ ≤ 1 + ‖ξ‖ := by
    unfold besselWeight
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [norm_nonneg ξ]
  exact h.trans (by linarith [PiLp.norm_le_sum_norm ξ])

/-- `(1 + |ξ|²)^{3/2} ≤ (d + 1)² (1 + ∑ᵢ |ξᵢ|³)`. -/
private theorem besselWeight_three_le_pure_three (d : ℕ) (ξ : ℝ^d) :
    besselWeight d 3 ξ ≤ ((d : ℝ) + 1) ^ 2 * (1 + ∑ i, ‖ξ i‖ ^ 3) := by
  let a : Option (Fin d) → ℝ := fun i ↦ match i with
    | none => 1
    | some i => ‖ξ i‖
  have ha : ∀ i ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ a i := by grind
  have h := pow_sum_le_card_mul_sum_pow ha 2
  have he : besselWeight d 3 ξ = (besselWeight d 1 ξ) ^ 3 := by
    unfold besselWeight
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    norm_num
  rw [he]
  apply (pow_le_pow_left₀ (besselWeight_pos d 1 ξ).le
    (besselWeight_one_le_coordinate_sum d ξ) 3).trans
  simpa [a, Fintype.sum_option] using h

/-- The Fourier `H³` norm is controlled by pure third derivatives:
`‖f‖_{H³} ≤ (d + 1)² (‖f‖_{L²} + (2π)^{-3} ∑ᵢ ‖∂ᵢ³ f‖_{L²})`. -/
private theorem sobolevNorm_three_le_pure_derivatives (d : ℕ) (f : 𝓢(ℝ^d, ℂ)) :
    sobolevNorm d 3 f ≤ ((d : ℝ) + 1) ^ 2 *
      (‖f.toLp 2‖ + (2 * Real.pi) ^ (-3 : ℤ) *
        ∑ i : Fin d, ‖(directional d 3 (EuclideanSpace.single i 1) f).toLp 2‖) := by
  let g : Option (Fin d) → 𝓢(ℝ^d, ℂ) := fun i ↦ match i with
    | none => 𝓕 f
    | some i => ((2 * Real.pi) ^ (-3 : ℤ) : ℝ) •
        𝓕 (directional d 3 (EuclideanSpace.single i 1) f)
  have hpoint (ξ : ℝ^d) :
      ‖weightedFourier d 3 f ξ‖ ≤ ((d : ℝ) + 1) ^ 2 * ∑ i, ‖g i ξ‖ := by
    rw [weightedFourier_apply, norm_smul, Real.norm_of_nonneg (besselWeight_pos d 3 ξ).le]
    have hg : ∑ i, ‖g i ξ‖ = (1 + ∑ i, ‖ξ i‖ ^ 3) * ‖𝓕 f ξ‖ := by
      rw [Fintype.sum_option]
      simp only [g, smul_apply, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-3 : ℤ)),
        fourier_directional_norm, EuclideanSpace.inner_single_right,
        starRingEnd_apply, star_trivial]
      have hp : (2 * Real.pi) ^ (-3 : ℤ) * (2 * Real.pi) ^ (3 : ℕ) = 1 := by norm_num
      simp_rw [← mul_assoc, hp, one_mul]
      rw [add_mul, one_mul, Finset.sum_mul]
    rw [hg]
    nlinarith [mul_le_mul_of_nonneg_right (besselWeight_three_le_pure_three d ξ)
          (norm_nonneg (𝓕 f ξ))]
  have h := normLp_le_sum d (weightedFourier d 3 f) g (((d : ℝ) + 1) ^ 2)
    (sq_nonneg _) hpoint
  have hnorm : ∑ i, ‖(g i).toLp 2‖ = ‖f.toLp 2‖ +
      (2 * Real.pi) ^ (-3 : ℤ) * ∑ i : Fin d,
        ‖(directional d 3 (EuclideanSpace.single i 1) f).toLp 2‖ := by
    rw [Fintype.sum_option]
    simp only [g]
    change ‖(𝓕 f).toLp 2‖ + ∑ i,
      ‖SchwartzMap.toLpCLM ℝ ℂ 2 volume (((2 * Real.pi) ^ (-3 : ℤ)) •
        𝓕 (directional d 3 (EuclideanSpace.single i 1) f))‖ = _
    simp only [map_smul, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-3 : ℤ)),
      SchwartzMap.toLpCLM_apply, SchwartzMap.norm_fourier_toL2_eq, Finset.mul_sum]
  rw [hnorm] at h
  exact h

/-- Pointwise embedding on `ℝ⁴` by pure third derivatives:
`|f(x)| ≤ 25 C_{4,3} (‖f‖_{L²} + (2π)^{-3} ∑ᵢ ‖∂ᵢ³ f‖_{L²})`, where `25 = (4 + 1)²`. -/
theorem pointwise_le_L2_third_derivatives (f : 𝓢(ℝ^4, ℂ)) (x : ℝ^4) :
    ‖f x‖ ≤ embeddingConstant 4 3 (by norm_num) * 25 *
      (‖f.toLp 2‖ + (2 * Real.pi) ^ (-3 : ℤ) *
        ∑ i : Fin 4, ‖(directional 4 3 (EuclideanSpace.single i 1) f).toLp 2‖) := by
  have hA := norm_apply_le_sobolevNorm 4 3 (by norm_num) f x
  have hB := mul_le_mul_of_nonneg_left (sobolevNorm_three_le_pure_derivatives 4 f)
    (show 0 ≤ embeddingConstant 4 3 (by norm_num) from norm_nonneg _)
  refine hA.trans (hB.trans_eq ?_)
  norm_num
  ring

end Euler.SobolevDerivativeNorm

end

end
