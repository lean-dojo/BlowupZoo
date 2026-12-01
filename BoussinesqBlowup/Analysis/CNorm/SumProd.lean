/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations

public import BoussinesqBlowup.Analysis.Kit

/-!
# Sums and products in the `C^m` norm

The `C^m` norm in `ℝ≥0∞` vanishes on the zero function, is subadditive on `C^m` functions, also
over finite sums (`cnorm_sum_le`), and is submultiplicative up to the factor `2^m`
(`cnorm_mul_le`). Unlike the real versions `cn_add_le` and `cn_mul_le`, these need no finiteness
hypothesis.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

open PDE

/-- The zero function has `C^m` norm zero. -/
theorem cnorm_zero (m : ℕ) : cnorm m (fun _ : ℝ^2 ↦ (0 : ℝ)) = 0 := by
  unfold cnorm
  simp [iterPartial_zero]

/-- The `C^m` norm is subadditive on `C^m` functions. -/
theorem cnorm_add_le {m : ℕ} {f g : ℝ^2 → ℝ} (hf : ContDiff ℝ m f)
    (hg : ContDiff ℝ m g) : cnorm m (fun x ↦ f x + g x) ≤ cnorm m f + cnorm m g := by
  unfold cnorm
  refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
  rw [iterPartial_add hf hg w hw]
  calc (‖iteratedPartialDeriv w f x + iteratedPartialDeriv w g x‖₊ : ℝ≥0∞)
        ≤ (‖iteratedPartialDeriv w f x‖₊ : ℝ≥0∞) + ‖iteratedPartialDeriv w g x‖₊ := by
          exact_mod_cast nnNorm_add_le _ _
    _ ≤ _ := add_le_add
        (le_iSup₂_of_le w hw (le_iSup (fun y ↦ (‖iteratedPartialDeriv w f y‖₊ : ℝ≥0∞)) x))
        (le_iSup₂_of_le w hw (le_iSup (fun y ↦ (‖iteratedPartialDeriv w g y‖₊ : ℝ≥0∞)) x))

/-- The `C^m` norm of a finite sum of `C^m` functions is at most the sum of their norms. -/
theorem cnorm_sum_le {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → ℝ^2 → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ m (f i)) :
    cnorm m (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, cnorm m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cnorm_zero]
  | @insert a s ha ih =>
      have hfa : ContDiff ℝ m (f a) := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, ContDiff ℝ m (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hS : ContDiff ℝ m (fun x ↦ ∑ i ∈ s, f i x) := ContDiff.sum fun i hi ↦ hfs i hi
      simp only [Finset.sum_insert ha]
      exact (cnorm_add_le hfa hS).trans (add_le_add le_rfl (ih hfs))

/-- The `C^m` norm of a sum over `Finset.range n` of `C^m` functions is at most the sum of their
norms. -/
theorem cnorm_finset_sum_le (m : ℕ) (F : ℕ → ℝ^2 → ℝ) :
    ∀ n : ℕ, (∀ i < n, ContDiff ℝ m (F i)) →
      cnorm m (fun x ↦ ∑ i ∈ Finset.range n, F i x) ≤ ∑ i ∈ Finset.range n, cnorm m (F i) :=
  fun n hF ↦ cnorm_sum_le m (Finset.range n) F fun i hi ↦ hF i (Finset.mem_range.1 hi)

/-- The `C^m` norm of a product of `C^m` functions is at most `2^m` times the product of their
norms. -/
theorem cnorm_mul_le {m : ℕ} {f g : ℝ^2 → ℝ} (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    cnorm m (fun x ↦ f x * g x) ≤ 2 ^ m * cnorm m f * cnorm m g := by
  have hzero : ∀ {p q : ℝ^2 → ℝ}, cnorm m q = 0 → cnorm m (fun x ↦ p x * q x) = 0 := by
    intro p q hq
    have hq0 : ∀ x, q x = 0 := fun x ↦ by
      have h := abs_iterPartial_le_cn (hq ▸ ENNReal.zero_ne_top) [] (Nat.zero_le m) x
      simp only [cn, hq, ENNReal.toReal_zero, abs_nonpos_iff] at h
      exact h
    have : (fun x ↦ p x * q x) = fun _ ↦ 0 := funext fun x ↦ by rw [hq0 x, mul_zero]
    rw [this, cnorm_zero]
  have h2m : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  rcases eq_or_ne (cnorm m f) ⊤ with hft | hft
  · rcases eq_or_ne (cnorm m g) 0 with hg0 | hg0
    · rw [hzero hg0]; exact zero_le
    · rw [hft, ENNReal.mul_top h2m, ENNReal.top_mul hg0]; exact le_top
  rcases eq_or_ne (cnorm m g) ⊤ with hgt | hgt
  · rcases eq_or_ne (cnorm m f) 0 with hf0 | hf0
    · have : (fun x ↦ f x * g x) = fun x ↦ g x * f x := funext fun x ↦ mul_comm _ _
      rw [this, hzero hf0]; exact zero_le
    · rw [hgt, ENNReal.mul_top (mul_ne_zero h2m hf0)]; exact le_top
  have h0 : 0 ≤ cn m f := cn_nonneg m f
  have h0' : 0 ≤ cn m g := cn_nonneg m g
  have key : cnorm m (fun x ↦ f x * g x) ≤ ENNReal.ofReal (2 ^ m * cn m f * cn m g) := by
    unfold cnorm
    refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
    have hfw : ContDiff ℝ w.length f := hf.of_le (by exact_mod_cast hw)
    have hgw : ContDiff ℝ w.length g := hg.of_le (by exact_mod_cast hw)
    have hb := leibniz_bound_aux6 w f g (cn m f) (cn m g) hfw hgw
      (fun v hv y ↦ abs_iterPartial_le_cn hft v (hv.trans hw) y)
      (fun v hv y ↦ abs_iterPartial_le_cn hgt v (hv.trans hw) y) x
    have h2 : (2 : ℝ) ^ w.length ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hw
    have hb' : |iteratedPartialDeriv w (fun y ↦ f y * g y) x| ≤ 2 ^ m * cn m f * cn m g :=
      hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 h0) h0')
    calc (‖iteratedPartialDeriv w (fun y ↦ f y * g y) x‖₊ : ℝ≥0∞)
          = ENNReal.ofReal ‖iteratedPartialDeriv w (fun y ↦ f y * g y) x‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (2 ^ m * cn m f * cn m g) :=
          ENNReal.ofReal_le_ofReal ((Real.norm_eq_abs _).le.trans hb')
  refine key.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, cn, cn,
    ENNReal.ofReal_toReal hft, ENNReal.ofReal_toReal hgt]

end BoussinesqBlowup.Analysis
