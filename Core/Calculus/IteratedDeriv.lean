/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Iterated derivatives of smooth functions

Pointwise facts about iterated Fréchet derivatives, used throughout the jet estimates of OpenAI's
Navier–Stokes proof (NavierStokesAndEuler). The Leibniz bounds are Mathlib's
(`ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear`, `norm_iteratedFDerivWithin_mul_le`,
`norm_iteratedFDerivWithin_smul_le`) at one point, with the binomial sum bounded through
`Nat.sum_range_choose`: if `n ≤ m`, the factors are `Cⁿ` at `x` and their jets of order at most
`m` are bounded by `A` and `B` at `x`, the `n`-th derivative of the product is at most `2ᵐ A B`.

## Main results

* `Core.sum_choose_mul_le`: a uniform bound on complementary-order sequence products bounds
  their binomial sum by `2ⁿ` times that bound, without sign assumptions on the sequences.
* `Core.factorial_mul_pow_le`: the envelope `k! Dᵏ` increases with `k` when `D ≥ 1`.
* `Core.natCast_le_infty`: every finite order lies below the smoothness order `∞`.
* `Core.hasFDerivAt_iteratedFDeriv`: at a point where `f` is smooth, `Dⁿf` has derivative the
  curried `Dⁿ⁺¹f`.
* `Core.sum_choose_mul_norm_iteratedFDeriv_le`: the Leibniz sum
  `∑ i ≤ n, (n choose i) ‖Dⁱf(x)‖ ‖Dⁿ⁻ⁱg(x)‖` is at most `2ᵐ A B`.
* `ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_bounds`:
  `‖Dⁿ(y ↦ L (f y) (g y))(x)‖ ≤ ‖L‖ 2ᵐ A B` for a continuous bilinear map `L`.
* `Core.norm_iteratedFDeriv_mul_le_of_bounds`, `Core.norm_iteratedFDeriv_smul_le_of_bounds`:
  `‖Dⁿ(f g)(x)‖ ≤ 2ᵐ A B` in a normed algebra and `‖Dⁿ(f • g)(x)‖ ≤ 2ᵐ A B`.
-/
public section

noncomputable section

namespace Core

open Set Filter
open scoped ContDiff Topology

/-- If each complementary-order product `a i * b (n - i)` is at most `C`, its binomially
weighted sum is at most `2ⁿ C`. The sequences and `C` may have either sign. -/
theorem sum_choose_mul_le {a b : ℕ → ℝ} {n : ℕ} {C : ℝ}
    (h : ∀ i ≤ n, a i * b (n - i) ≤ C) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i) ≤ 2 ^ n * C := by
  calc
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (a i * b (n - i)) := by
      simp only [mul_assoc]
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (Nat.cast_nonneg _)
    _ = 2 ^ n * C := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose n

/-- For `D ≥ 1`, the factorial-power jet envelope `k! Dᵏ` increases with the order. -/
theorem factorial_mul_pow_le {k n : ℕ} (hkn : k ≤ n) {D : ℝ} (hD : 1 ≤ D) :
    (k.factorial : ℝ) * D ^ k ≤ (n.factorial : ℝ) * D ^ n := by
  exact mul_le_mul (by exact_mod_cast Nat.factorial_le hkn)
    (pow_le_pow_right₀ hD hkn) (pow_nonneg (zero_le_one.trans hD) _) (Nat.cast_nonneg _)

/-- Every finite differentiability order is at most `∞`. -/
theorem natCast_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- At a point where `f` is smooth, `Dⁿf` has derivative `Dⁿ⁺¹f(x)`, curried in its first
argument. -/
theorem hasFDerivAt_iteratedFDeriv {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    HasFDerivAt (iteratedFDeriv ℝ n f) (iteratedFDeriv ℝ (n + 1) f x).curryLeft x := by
  have hd := (hf.differentiableAt_iteratedFDeriv (m := n)
    (by exact_mod_cast ENat.natCast_lt_top n)).hasFDerivAt
  simp only [fderiv_iteratedFDeriv, Function.comp_apply] at hd
  exact hd

/-- If `n ≤ m`, `‖Dᵏf(x)‖ ≤ A` and `‖Dᵏg(x)‖ ≤ B` for every `k ≤ m`, then
`∑ i ∈ range (n + 1), (n choose i) ‖Dⁱf(x)‖ ‖Dⁿ⁻ⁱg(x)‖ ≤ 2ᵐ A B`. -/
theorem sum_choose_mul_norm_iteratedFDeriv_le {f : E → F} {g : E → G} {x : E} {m n : ℕ}
    (hnm : n ≤ m) {A B : ℝ} (hA : ∀ k ≤ m, ‖iteratedFDeriv ℝ k f x‖ ≤ A)
    (hB : ∀ k ≤ m, ‖iteratedFDeriv ℝ k g x‖ ≤ B) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
      ‖iteratedFDeriv ℝ (n - i) g x‖ ≤ 2 ^ m * A * B := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  calc
    _ ≤ 2 ^ n * (A * B) := by
      apply sum_choose_mul_le (b := fun k ↦ ‖iteratedFDeriv ℝ k g x‖)
      intro i hi
      exact mul_le_mul (hA i (hi.trans hnm)) (hB (n - i) ((Nat.sub_le _ _).trans hnm))
        (norm_nonneg _) hA0
    _ = 2 ^ n * A * B := by ring
    _ ≤ 2 ^ m * A * B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hnm) hA0) hB0

/-- Two functions that are `Cⁿ` at `x` are `Cⁿ` on a common open neighbourhood of `x`. -/
private theorem exists_isOpen_contDiffOn {f : E → F} {g : E → G} {x : E} {N : WithTop ℕ∞}
    {n : ℕ} (hf : ContDiffAt ℝ N f x) (hg : ContDiffAt ℝ N g x) (hn : (n : WithTop ℕ∞) ≤ N) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ n f U ∧ ContDiffOn ℝ n g U := by
  obtain ⟨V, hV, hxV, hfV⟩ := hf.contDiffOn' hn (by simp)
  obtain ⟨W, hW, hxW, hgW⟩ := hg.contDiffOn' hn (by simp)
  simp only [insert_eq_of_mem (mem_univ x), univ_inter] at hfV hgW
  exact ⟨V ∩ W, hV.inter hW, ⟨hxV, hxW⟩, hfV.mono inter_subset_left, hgW.mono inter_subset_right⟩

/-- If `f` and `g` are `C^N` at `x`, `n ≤ N`, `n ≤ m`, `‖Dᵏf(x)‖ ≤ A` and `‖Dᵏg(x)‖ ≤ B` for
every `k ≤ m`, then `‖Dⁿ(y ↦ L (f y) (g y))(x)‖ ≤ ‖L‖ 2ᵐ A B`. -/
theorem _root_.ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_bounds
    (L : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {x : E} {N : WithTop ℕ∞} {m n : ℕ}
    (hf : ContDiffAt ℝ N f x) (hg : ContDiffAt ℝ N g x) (hn : (n : WithTop ℕ∞) ≤ N) (hnm : n ≤ m)
    {A B : ℝ} (hA : ∀ k ≤ m, ‖iteratedFDeriv ℝ k f x‖ ≤ A)
    (hB : ∀ k ≤ m, ‖iteratedFDeriv ℝ k g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y ↦ L (f y) (g y)) x‖ ≤ ‖L‖ * 2 ^ m * A * B := by
  obtain ⟨U, hU, hxU, hfU, hgU⟩ := Core.exists_isOpen_contDiffOn hf hg hn
  have h := L.norm_iteratedFDerivWithin_le_of_bilinear hfU hgU hU.uniqueDiffOn hxU le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hU hxU] at h
  calc
    _ ≤ _ := h
    _ ≤ ‖L‖ * (2 ^ m * A * B) :=
      mul_le_mul_of_nonneg_left (Core.sum_choose_mul_norm_iteratedFDeriv_le hnm hA hB)
        (norm_nonneg L)
    _ = ‖L‖ * 2 ^ m * A * B := by ring

/-- If `f` and `g` are `C^N` at `x`, `n ≤ N`, `n ≤ m`, `‖Dᵏf(x)‖ ≤ A` and `‖Dᵏg(x)‖ ≤ B` for
every `k ≤ m`, then `‖Dⁿ(y ↦ f y * g y)(x)‖ ≤ 2ᵐ A B`. -/
theorem norm_iteratedFDeriv_mul_le_of_bounds {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {f g : E → 𝔸} {x : E} {N : WithTop ℕ∞} {m n : ℕ} (hf : ContDiffAt ℝ N f x)
    (hg : ContDiffAt ℝ N g x) (hn : (n : WithTop ℕ∞) ≤ N) (hnm : n ≤ m) {A B : ℝ}
    (hA : ∀ k ≤ m, ‖iteratedFDeriv ℝ k f x‖ ≤ A) (hB : ∀ k ≤ m, ‖iteratedFDeriv ℝ k g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y * g y) x‖ ≤ 2 ^ m * A * B := by
  obtain ⟨U, hU, hxU, hfU, hgU⟩ := exists_isOpen_contDiffOn hf hg hn
  have h := norm_iteratedFDerivWithin_mul_le hfU hgU hU.uniqueDiffOn hxU le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hU hxU] at h
  exact h.trans (sum_choose_mul_norm_iteratedFDeriv_le hnm hA hB)

/-- If `f` and `g` are `C^N` at `x`, `n ≤ N`, `n ≤ m`, `‖Dᵏf(x)‖ ≤ A` and `‖Dᵏg(x)‖ ≤ B` for
every `k ≤ m`, then `‖Dⁿ(y ↦ f y • g y)(x)‖ ≤ 2ᵐ A B`. -/
theorem norm_iteratedFDeriv_smul_le_of_bounds {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    [NormedSpace 𝕜' F] [IsScalarTower ℝ 𝕜' F] {f : E → 𝕜'} {g : E → F} {x : E}
    {N : WithTop ℕ∞} {m n : ℕ} (hf : ContDiffAt ℝ N f x) (hg : ContDiffAt ℝ N g x)
    (hn : (n : WithTop ℕ∞) ≤ N) (hnm : n ≤ m) {A B : ℝ}
    (hA : ∀ k ≤ m, ‖iteratedFDeriv ℝ k f x‖ ≤ A) (hB : ∀ k ≤ m, ‖iteratedFDeriv ℝ k g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y • g y) x‖ ≤ 2 ^ m * A * B := by
  obtain ⟨U, hU, hxU, hfU, hgU⟩ := exists_isOpen_contDiffOn hf hg hn
  have h := norm_iteratedFDerivWithin_smul_le hfU hgU hU.uniqueDiffOn hxU le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hU hxU] at h
  exact h.trans (sum_choose_mul_norm_iteratedFDeriv_le hnm hA hB)

end Core
