/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.Analysis.Scalar.ElementaryBounds

public import AffineCore.Cascade.Framework.Sums

/-!
# Sums of the source constants over high levels

The high level row of a force is a sum over levels `a ≤ n < b` of the source constants
`sfrak n r δ^n`. For `δ ≤ 1/2` such a geometric sum is at most `2 δ^a` times a bound on the
constants (`casc_iii_sfrakSum_tail_le`), and with the table constant `Mcal k` and a smallness
condition on `δ^(4k + 17)` the whole sum is at most `2 δ^a (Mcal k + 1)` (`casc_iii_sfrakSum_le`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.CascIIIHigherAux

open AffineCore.Framework.Cascade

/-- The sum `∑_(a ≤ n < b) sfrak n r δ^n` of source constants. -/
@[expose] def casc_iii_sfrakSum (K : CascadeCoeffs) (δ : ℝ) (r a b : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico a b, K.sfrak n r * δ ^ n

/-- The sum of source constants is nonnegative for `δ ≥ 0`. -/
theorem casc_iii_sfrakSum_nonneg (K : CascadeCoeffs) {δ : ℝ} (h0 : 0 ≤ δ) (r a b : ℕ) :
    0 ≤ casc_iii_sfrakSum K δ r a b :=
  Finset.sum_nonneg (fun n _ ↦ mul_nonneg (K.sfrak_nonneg n r) (pow_nonneg h0 n))

/-- For `r ≤ k`, `b ≤ 4k + 21` and `0 ≤ δ ≤ 1/2`, the sum is at most `Mcal k · 2 δ^a`. -/
private theorem casc_iii_sfrakSum_head_le (K : CascadeCoeffs) {k r a b : ℕ} (hr : r ≤ k)
    (hb : b ≤ 4 * k + 21) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    casc_iii_sfrakSum K δ r a b ≤ K.Mcal k * (2 * δ ^ a) := by
  unfold casc_iii_sfrakSum
  calc ∑ n ∈ Finset.Ico a b, K.sfrak n r * δ ^ n ≤ ∑ n ∈ Finset.Ico a b, K.Mcal k * δ ^ n := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' : n ≤ 4 * k + 20 := by have := (Finset.mem_Ico.1 hn).2; omega
        exact mul_le_mul_of_nonneg_right (K.sfrak_le_Mcal hn' hr) (pow_nonneg h0 n)
    _ = K.Mcal k * ∑ n ∈ Finset.Ico a b, δ ^ n := by rw [Finset.mul_sum]
    _ ≤ K.Mcal k * (2 * δ ^ a) :=
        mul_le_mul_of_nonneg_left (PDE.Analysis.geom_sum_Ico_le_two_mul h0 h1 a b)
          (K.Mcal_nonneg k)

/-- If the constants are at most `B` on `[a, b)` and `0 ≤ δ ≤ 1/2`, the sum is at most `B · 2 δ^a`.
-/
private theorem casc_iii_sfrakSum_tail_le (K : CascadeCoeffs) {r a b : ℕ} {B δ : ℝ}
    (hB : ∀ n, a ≤ n → n < b → K.sfrak n r ≤ B) (hB0 : 0 ≤ B) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    casc_iii_sfrakSum K δ r a b ≤ B * (2 * δ ^ a) := by
  unfold casc_iii_sfrakSum
  calc ∑ n ∈ Finset.Ico a b, K.sfrak n r * δ ^ n ≤ ∑ n ∈ Finset.Ico a b, B * δ ^ n := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := Finset.mem_Ico.1 hn
        exact mul_le_mul_of_nonneg_right (hB n hn'.1 hn'.2) (pow_nonneg h0 n)
    _ = B * ∑ n ∈ Finset.Ico a b, δ ^ n := by rw [Finset.mul_sum]
    _ ≤ B * (2 * δ ^ a) :=
        mul_le_mul_of_nonneg_left (PDE.Analysis.geom_sum_Ico_le_two_mul h0 h1 a b) hB0

/-- The sum over `[a, b)` is at most the sums over `[a, c)` and `[c, b)`. -/
private theorem casc_iii_sfrakSum_split (K : CascadeCoeffs) {δ : ℝ} (h0 : 0 ≤ δ) (r a c b : ℕ) :
    casc_iii_sfrakSum K δ r a b ≤ casc_iii_sfrakSum K δ r a c + casc_iii_sfrakSum K δ r c b := by
  unfold casc_iii_sfrakSum
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a c b)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_union_Ico)
    (fun n _ _ ↦ mul_nonneg (K.sfrak_nonneg n r) (pow_nonneg h0 n))

/-- For `k ≤ km`, `a ≤ 4`, `b ≤ 4 km + 21`, `0 ≤ δ ≤ 1/2`, `Mcal km ≤ B` and `δ^(4k + 17) B ≤ 1`,
the sum is at most `2 δ^a (Mcal k + 1)`. -/
theorem casc_iii_sfrakSum_le (K : CascadeCoeffs) {k km a b : ℕ} (hk : k ≤ km) (ha : a ≤ 4)
    (hb : b ≤ 4 * km + 21) {δ B : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (hB : K.Mcal km ≤ B)
    (htail : δ ^ (4 * k + 17) * B ≤ 1) :
    casc_iii_sfrakSum K δ k a b ≤ 2 * δ ^ a * (K.Mcal k + 1) := by
  have hB0 : 0 ≤ B := (K.Mcal_nonneg km).trans hB
  have hδ1 : δ ≤ 1 := h1.trans (by norm_num)
  have hsplit := casc_iii_sfrakSum_split K h0 k a (4 * k + 21) b
  have hhead := casc_iii_sfrakSum_head_le K (le_refl k) (le_refl (4 * k + 21)) h0 h1 (a := a)
  have htl : casc_iii_sfrakSum K δ k (4 * k + 21) b ≤ B * (2 * δ ^ (4 * k + 21)) :=
    casc_iii_sfrakSum_tail_le K (fun n _ hnb ↦ (K.sfrak_le_Mcal (by omega) hk).trans hB)
      hB0 h0 h1
  have h4 : B * (2 * δ ^ (4 * k + 21)) ≤ 2 * δ ^ a := by
    have e : B * (2 * δ ^ (4 * k + 21)) = 2 * δ ^ 4 * (δ ^ (4 * k + 17) * B) := by ring
    rw [e]
    have hδ4 : δ ^ 4 ≤ δ ^ a := pow_le_pow_of_le_one h0 hδ1 ha
    have : 2 * δ ^ 4 * (δ ^ (4 * k + 17) * B) ≤ 2 * δ ^ 4 * 1 :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    linarith
  nlinarith

end AffineCore.Construction.Cascade.CascIIIHigherAux
