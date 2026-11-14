/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Nat.Choose.Cast

public import BoussinesqBlowup.Analysis.IteratedPartials

/-!
# Taylor's theorem in the plane

`E14_taylor_remainder` bounds the error of the Taylor polynomial `taylorBracket K f x` of a
planar `C^(K+1)` function by `C R |h|^(K+1)`, where `R` bounds the `C^(K+1)` norm of `f` and `C`
depends only on `K`. The proof restricts `f` to the segment from `x` to `x + h`, computes the
derivatives of the restriction as binomial sums of mixed partials, and applies the
one-variable Taylor theorem.
-/

public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

open PDE

/-- A mixed partial `∂₀^p ∂₁^q g` of a `C^n` function is `C^(n - (p + q))` when `p + q ≤ n`. -/
private lemma contDiff_mixedPartial_auxTR {n : ℕ} {g : ℝ^2 → ℝ} (hg : ContDiff ℝ n g) (p q : ℕ)
    (hpq : p + q ≤ n) : ContDiff ℝ (n - (p + q) : ℕ) (mixedPartial p q g) := by
  have h :=
    contDiff_iteratedPartialDeriv_of_le hg (List.replicate p (0 : Fin 2) ++ List.replicate q 1)
    (by simp; omega)
  simp only [List.length_append, List.length_replicate] at h
  exact h

/-- The derivative of a planar function applied to `h` is `h₀ ∂₀G y + h₁ ∂₁G y`. -/
lemma fderiv_apply_eq_auxTR (G : ℝ^2 → ℝ) (y h : ℝ^2) :
    fderiv ℝ G y h = h 0 * ∂[0] G y + h 1 * ∂[1] G y :=
  (fderiv_apply_eq_sum_smul_partialDeriv G y h).trans (Fin.sum_univ_two _)

/-- Differentiating `∂₀^p ∂₁^q g` once more in the first variable raises `p` by one. -/
private lemma partialDeriv_zero_mixedPartial_auxTR (g : ℝ^2 → ℝ) (p q : ℕ) :
    ∂[0] (mixedPartial p q g) = mixedPartial (p + 1) q g := by rfl

/-- Differentiating `∂₀^p ∂₁^q g` once more in the second variable raises `q` by one. The partials
commute here because `g` is `C^n` with `p + q + 1 ≤ n`. -/
private lemma partialDeriv_one_mixedPartial_auxTR {n : ℕ} {g : ℝ^2 → ℝ}
    (hg : ContDiff ℝ n g) (p q : ℕ)
    (hpq : p + q + 1 ≤ n) : ∂[1] (mixedPartial p q g) = mixedPartial p (q + 1) g := by
  have h1 : ∂[1] (mixedPartial p q g)
      = iteratedPartialDeriv ((1 : Fin 2) :: (List.replicate p 0 ++ List.replicate q 1)) g := rfl
  have hle : (((p + q + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hpq
  rw [h1, iterPartial_eq_mixedPartial (hg.of_le hle) _ (by simp)]
  congr 1 <;> simp [List.count_append, List.count_replicate]

/-- The derivative of `G` along the line `s ↦ x + s h` is `h₀ ∂₀G + h₁ ∂₁G` at `x + s h`. -/
private lemma hasDerivAt_comp_line_auxTR {G : ℝ^2 → ℝ} (hG : Differentiable ℝ G)
    (x h : ℝ^2) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ G (x + s • h))
      (h 0 * ∂[0] G (x + s • h) + h 1 * ∂[1] G (x + s • h)) s := by
  have hl : HasDerivAt (fun s : ℝ ↦ x + s • h) h s := by
    simpa using ((hasDerivAt_id s).smul_const h).const_add x
  have h2 := (hG (x + s • h)).hasFDerivAt.comp_hasDerivAt s hl
  rw [fderiv_apply_eq_auxTR] at h2
  exact h2

/-- One step of the induction for `iteratedDeriv_dirSum_auxTR`: the derivative in `s` of the
binomial sum of order `k` of mixed partials along the line `x + s h` is the binomial sum of order
`k + 1`. -/
private lemma hasDerivAt_dirSum_auxTR {n : ℕ} {g : ℝ^2 → ℝ} (hg : ContDiff ℝ n g)
    (x h : ℝ^2) (k : ℕ)
    (hk : k + 1 ≤ n) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℕ) : ℝ) * (h 0) ^ (k - j) * (h 1) ^ j * mixedPartial (k - j) j g (x + s • h))
      (∑ j ∈ Finset.range (k + 2),
        (((k + 1).choose j : ℕ) : ℝ) * (h 0) ^ (k + 1 - j) * (h 1) ^ j * mixedPartial (k + 1 - j)
          j g (x + s • h))
      s := by
  have hd : ∀ j ∈ Finset.range (k + 1), HasDerivAt (fun s : ℝ ↦
        ((k.choose j : ℕ) : ℝ) * (h 0) ^ (k - j) * (h 1) ^ j * mixedPartial (k - j) j g (x + s • h))
      (((k.choose j : ℕ) : ℝ) * (h 0) ^ (k - j) * (h 1) ^ j *
        (h 0 * mixedPartial (k - j + 1) j g (x + s • h) +
          h 1 * mixedPartial (k - j) (j + 1) g (x + s • h))) s := by
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hG : Differentiable ℝ (mixedPartial (k - j) j g) := by
      have hc := contDiff_mixedPartial_auxTR hg (k - j) j (by omega)
      exact hc.differentiable (by exact_mod_cast (show n - (k - j + j) ≠ 0 by omega))
    have h2 := (hasDerivAt_comp_line_auxTR hG x h s).const_mul
        (((k.choose j : ℕ) : ℝ) * (h 0) ^ (k - j) * (h 1) ^ j)
    rw [partialDeriv_zero_mixedPartial_auxTR,
        partialDeriv_one_mixedPartial_auxTR hg (k - j) j (by omega)] at h2
    exact h2
  have hsum := HasDerivAt.sum hd
  rw [Finset.sum_fn] at hsum
  have heq : (∑ j ∈ Finset.range (k + 2),
        (((k + 1).choose j : ℕ) : ℝ) * (h 0) ^ (k + 1 - j) * (h 1) ^ j * mixedPartial (k + 1 - j)
          j g (x + s • h))
      = ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℕ) : ℝ) * (h 0) ^ (k - j) * (h 1) ^ j *
        (h 0 * mixedPartial (k - j + 1) j g (x + s • h) +
          h 1 * mixedPartial (k - j) (j + 1) g (x + s • h)) := by
    have step := Finset.sum_choose_succ_mul
      (fun i m ↦ (h 0) ^ m * (h 1) ^ i * mixedPartial m i g (x + s • h)) k
    calc (∑ j ∈ Finset.range (k + 2),
          (((k + 1).choose j : ℕ) : ℝ) * (h 0) ^ (k + 1 - j) * (h 1) ^ j * mixedPartial (k + 1 - j)
            j g (x + s • h))
        = ∑ j ∈ Finset.range (k + 2), (((k + 1).choose j : ℕ) : ℝ) *
            ((h 0) ^ (k + 1 - j) * (h 1) ^ j * mixedPartial (k + 1 - j) j g (x + s • h)) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j ∈ Finset.range (k + 1), ((k.choose j : ℕ) : ℝ) *
              ((h 0) ^ (k + 1 - j) * (h 1) ^ j * mixedPartial (k + 1 - j) j g (x + s • h)))
            + ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℕ) : ℝ) *
              ((h 0) ^ (k - j) * (h 1) ^ (j + 1) * mixedPartial (k - j) (j + 1) g (x + s • h)) :=
                step
      _ = ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℕ) : ℝ) * (h 0) ^ (k - j) * (h 1) ^ j *
            (h 0 * mixedPartial (k - j + 1) j g (x + s • h)
              + h 1 * mixedPartial (k - j) (j + 1) g (x + s • h)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have e1 : k + 1 - j = k - j + 1 := by omega
          rw [e1, pow_succ, pow_succ]
          ring
  rw [heq]
  exact hsum

/-- The `k`-th derivative of `s ↦ g (x + s h)` is the binomial sum over `j ≤ k` of
`(k choose j) h₀^(k-j) h₁^j ∂₀^(k-j) ∂₁^j g (x + s h)`, for `k ≤ n` and `g` of class `C^n`. -/
private lemma iteratedDeriv_dirSum_auxTR {n : ℕ} {g : ℝ^2 → ℝ} (hg : ContDiff ℝ n g) (x h : ℝ^2) :
    ∀ k : ℕ, k ≤ n → iteratedDeriv k (fun s : ℝ ↦ g (x + s • h)) = fun s ↦
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℕ) : ℝ) * (h 0) ^ (k - j) * (h 1) ^ j * mixedPartial (k - j) j g (x + s • h)
  | 0, _ => by
      funext s
      simp [iteratedDeriv_zero, mixedPartial, iteratedPartialDeriv_word]
  | k + 1, hk => by
      rw [iteratedDeriv_succ, iteratedDeriv_dirSum_auxTR hg x h k (by omega)]
      funext s
      exact (hasDerivAt_dirSum_auxTR hg x h k hk s).deriv

/-- Taylor's theorem with a uniform constant: there is `C` depending only on `K` such that for every
`C^(K+1)` function `f` with `C^(K+1)` norm at most `R`, the Taylor polynomial of degree `K` at `x`
satisfies `|f (x + h) - taylorBracket K f x h| ≤ C R |h|^(K+1)`. -/
theorem E14_taylor_remainder (K : ℕ) :
    ∃ C : ℝ, ∀ (f : ℝ^2 → ℝ) (R : ℝ), 0 ≤ R → ContDiff ℝ (K + 1) f →
    cnorm (K + 1) f ≤ ENNReal.ofReal R →
      ∀ x h : ℝ^2, |f (x + h) - taylorBracket K f x h| ≤ C * R * ‖h‖ ^ (K + 1) := by
  refine ⟨2 ^ (K + 1) / (Nat.factorial K : ℝ), fun f R hR hf hcn x h ↦ ?_⟩
  set φ : ℝ → ℝ := fun s ↦ f (x + s • h) with hφ
  have hP := iteratedDeriv_dirSum_auxTR hf x h
  have hφC : ContDiff ℝ ((K + 1 : ℕ) : WithTop ℕ∞) φ :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hh0 : |h 0| ≤ ‖h‖ := by simpa using PiLp.norm_apply_le h 0
  have hh1 : |h 1| ≤ ‖h‖ := by simpa using PiLp.norm_apply_le h 1
  have hbound : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (K + 1) φ (Icc 0 1) y‖ ≤ 2 ^ (K + 1) * R * ‖h‖ ^ (K + 1) := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hφC.contDiffAt hy,
      hP (K + 1) le_rfl]
    calc ‖∑ j ∈ Finset.range (K + 1 + 1),
          (((K + 1).choose j : ℕ) : ℝ) * (h 0) ^ (K + 1 - j) * (h 1) ^ j *
            mixedPartial (K + 1 - j) j f (x + y • h)‖
        ≤ ∑ j ∈ Finset.range (K + 1 + 1), ‖(((K + 1).choose j : ℕ) : ℝ) * (h 0) ^
          (K + 1 - j) * (h 1) ^ j *
            mixedPartial (K + 1 - j) j f (x + y • h)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (K + 1 + 1), (((K + 1).choose j : ℕ) : ℝ) * ‖h‖ ^ (K + 1) * R := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj' : j ≤ K + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
          have hM : |mixedPartial (K + 1 - j) j f (x + y • h)| ≤ R :=
            abs_iterPartial_le_of_cnorm_le hR hcn _ (by simp; omega) _
          calc (((K + 1).choose j : ℕ) : ℝ) * |h 0| ^ (K + 1 - j) * |h 1| ^ j *
                |mixedPartial (K + 1 - j) j f (x + y • h)|
              ≤ (((K + 1).choose j : ℕ) : ℝ) * ‖h‖ ^ (K + 1 - j) * ‖h‖ ^ j * R := by
                gcongr
            _ = (((K + 1).choose j : ℕ) : ℝ) * ‖h‖ ^ (K + 1) * R := by
                rw [mul_assoc (((K + 1).choose j : ℕ) : ℝ), pow_sub_mul_pow ‖h‖ hj']
      _ = 2 ^ (K + 1) * R * ‖h‖ ^ (K + 1) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          have hs : ∑ j ∈ Finset.range (K + 1 + 1), (((K + 1).choose j : ℕ) : ℝ) = 2 ^ (K + 1) := by
            exact_mod_cast Nat.sum_range_choose (K + 1)
          rw [hs]
          ring
  have htaylor := taylor_mean_remainder_bound (f := φ) (a := 0) (b := 1) (x := 1)
      (n := K) zero_le_one
    hφC.contDiffOn (right_mem_Icc.mpr zero_le_one) hbound
  have hT : taylorWithinEval φ K (Icc 0 1) 0 1 = taylorBracket K f x h := by
    rw [taylor_within_apply]
    have hk : ∀ k ∈ Finset.range (K + 1), iteratedDerivWithin k φ (Icc 0 1) 0
        = ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℕ) : ℝ) * (h 0) ^ (k - j) * (h 1) ^ j * mixedPartial (k - j) j f x := by
      intro k hk
      have hk' : k ≤ K + 1 := by have := Finset.mem_range.mp hk; omega
      have hkc : ContDiffAt ℝ (k : ℕ) φ 0 :=
        (hφC.of_le (by exact_mod_cast hk')).contDiffAt
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hkc
        (left_mem_Icc.mpr zero_le_one), hP k hk']
      simp
    rw [Finset.sum_congr rfl fun k hk' ↦ by rw [hk k hk']]
    unfold taylorBracket
    simp only [sub_zero, one_pow, mul_one, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.cast_choose ℝ hj']
    have hf1 : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    have hf2 : (Nat.factorial (i - j) : ℝ) ≠ 0 := by positivity
    have hf3 : (Nat.factorial i : ℝ) ≠ 0 := by positivity
    field_simp
  have hφ1 : φ 1 = f (x + h) := by simp [hφ]
  rw [hT, hφ1, Real.norm_eq_abs] at htaylor
  calc |f (x + h) - taylorBracket K f x h|
      ≤ 2 ^ (K + 1) * R * ‖h‖ ^ (K + 1) * (1 - 0) ^ (K + 1) / (Nat.factorial K : ℝ) := htaylor
    _ = 2 ^ (K + 1) / (Nat.factorial K : ℝ) * R * ‖h‖ ^ (K + 1) := by ring

end BoussinesqBlowup.Analysis
