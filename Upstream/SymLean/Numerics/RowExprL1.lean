/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.SymLean.Numerics.RowExpr

/-!
# Row expressions: the distance of the entries in the sum of absolute values

## Motivation

`RowExpr.abs_coeff_sub_le` bounds every entry of an expression at perturbed leaves. A row of
coefficients of a trigonometric polynomial acts on functions through the sum of the absolute
values of its entries, and a bound of that sum from a bound of single entries costs the number
of slots. How far are the entries of an expression at two families of leaves and scalars, in
the sum of absolute values?

## The idea

The rows with the sum of absolute values form a normed algebra under the convolution: the sum
of a product is at most the product of the sums (`sum_abs_conv_le`). So the distance obeys the
rules of a product, with no factor for the number of slots: for a product,
`dist (a b) ≤ dist a * (size b + dist b) + size a * dist b`, with the sizes at the second
family. `RowExpr.err1` is the bound that these rules give, and one induction on the expression
proves it.

## Main results

* `RowExpr.err1` (definition): the bound, from the distances `ε₁ i` of the leaves in the sum of
  absolute values, the distances `δ k` of the scalars and the sizes `S i`, `Z k` of the second
  family.
* `RowExpr.sum_abs_coeff_sub_le` (scope: all expressions, leaves and scalars): the sum of the
  absolute differences of the entries is at most `err1`.
* `RowExpr.sum_abs_coeff_sub_eq`, `RowExpr.err1_nonneg`: the sum over a longer range, and the
  sign of the bound.

## Relations

`RowExpr`, `coeff`, `len`, `size`, `sum_abs_coeff_le`, `sum_abs_conv_le` (`RowExpr.lean`), whose
`err` is the bound for single entries. Staged for SymLean. The first user is the certificate
of (4.77) of the nonuniqueness proof of Hou, Wang and Yang in BlowupZoo
(`NavierStokes/Nonuniqueness/Exact/InverseResidual/`): the split form of the residual cancels
thirteen digits, and the distance of its rows enters through the largest value of a
trigonometric polynomial.

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

namespace RowExpr

variable {ι κ : Type}

/-- The bound of the distance of the entries at two families of leaves and scalars in the sum
of absolute values, from the distances `ε₁ i` of the leaves in that sum, the distances `δ k` of
the scalars and the sizes of the second family. -/
def err1 (ε₁ S : ι → ℝ) (δ Z : κ → ℝ) : RowExpr ι κ → ℝ
  | leaf i => ε₁ i
  | add a b => err1 ε₁ S δ Z a + err1 ε₁ S δ Z b
  | smul k a => Z k * err1 ε₁ S δ Z a + δ k * (size S Z a + err1 ε₁ S δ Z a)
  | mul a b => err1 ε₁ S δ Z a * (size S Z b + err1 ε₁ S δ Z b) +
      size S Z a * err1 ε₁ S δ Z b
  | shift _ a => err1 ε₁ S δ Z a

/-- The sum of the absolute differences of the entries at two families over a range that
contains the length is the sum over the length. -/
theorem sum_abs_coeff_sub_eq (n : ι → ℕ) (ρ ρ' : ι → ℕ → ℝ) (ζ ζ' : κ → ℝ) (e : RowExpr ι κ)
    {N : ℕ} (hN : len n e ≤ N) :
    ∑ q ∈ range N, |coeff n ρ ζ e q - coeff n ρ' ζ' e q| =
      ∑ q ∈ range (len n e), |coeff n ρ ζ e q - coeff n ρ' ζ' e q| := by
  refine (sum_subset (range_subset_range.2 hN) fun q hq hq' ↦ ?_).symm
  have h : len n e ≤ q := by simpa using hq'
  rw [coeff_eq_zero n ρ ζ e h, coeff_eq_zero n ρ' ζ' e h, sub_zero, abs_zero]

/-- **The distance of the entries of an expression in the sum of absolute values.** If the
leaves are within `ε₁ i` in the sum of absolute values, the second family of leaves has sums of
absolute values at most `S i`, the scalars are within `δ k` and those of the second family at
most `Z k` in absolute value, then the sum of the absolute differences of the entries of the
expression is at most `err1`. No factor counts the slots. -/
theorem sum_abs_coeff_sub_le {n : ι → ℕ} {ρ ρ' : ι → ℕ → ℝ} {ζ ζ' : κ → ℝ} {ε₁ S : ι → ℝ}
    {δ Z : κ → ℝ} (hρ : ∀ i, ∑ q ∈ range (n i), |ρ i q - ρ' i q| ≤ ε₁ i)
    (hS : ∀ i, ∑ q ∈ range (n i), |ρ' i q| ≤ S i) (hζ : ∀ k, |ζ k - ζ' k| ≤ δ k)
    (hZ : ∀ k, |ζ' k| ≤ Z k) (e : RowExpr ι κ) :
    ∑ q ∈ range (len n e), |coeff n ρ ζ e q - coeff n ρ' ζ' e q| ≤ err1 ε₁ S δ Z e := by
  have hδ : ∀ k, 0 ≤ δ k := fun k ↦ (abs_nonneg _).trans (hζ k)
  have hZ0 : ∀ k, 0 ≤ Z k := fun k ↦ (abs_nonneg _).trans (hZ k)
  induction e with
  | leaf i =>
    simp only [len, err1]
    refine le_of_eq_of_le (sum_congr rfl fun q hq ↦ ?_) (hρ i)
    simp only [coeff]
    rw [ite_eq_left (mem_range.mp hq), ite_eq_left (mem_range.mp hq)]
  | add a b iha ihb =>
    simp only [len, err1]
    calc ∑ q ∈ range (max (len n a) (len n b)),
          |coeff n ρ ζ (add a b) q - coeff n ρ' ζ' (add a b) q|
        ≤ ∑ q ∈ range (max (len n a) (len n b)),
            (|coeff n ρ ζ a q - coeff n ρ' ζ' a q| + |coeff n ρ ζ b q - coeff n ρ' ζ' b q|) :=
          sum_le_sum fun q _ ↦ by
            simp only [coeff]
            rw [show coeff n ρ ζ a q + coeff n ρ ζ b q -
                (coeff n ρ' ζ' a q + coeff n ρ' ζ' b q) =
              coeff n ρ ζ a q - coeff n ρ' ζ' a q + (coeff n ρ ζ b q - coeff n ρ' ζ' b q) by
                ring]
            exact abs_add_le _ _
      _ = ∑ q ∈ range (len n a), |coeff n ρ ζ a q - coeff n ρ' ζ' a q| +
            ∑ q ∈ range (len n b), |coeff n ρ ζ b q - coeff n ρ' ζ' b q| := by
          rw [sum_add_distrib, sum_abs_coeff_sub_eq n ρ ρ' ζ ζ' a (le_max_left _ _),
            sum_abs_coeff_sub_eq n ρ ρ' ζ ζ' b (le_max_right _ _)]
      _ ≤ err1 ε₁ S δ Z a + err1 ε₁ S δ Z b := add_le_add iha ihb
  | smul k a ih =>
    have hsa := sum_abs_coeff_le (n := n) (ρ' := ρ') (ζ' := ζ') hS hZ a
    simp only [len, err1]
    calc ∑ q ∈ range (len n a), |coeff n ρ ζ (smul k a) q - coeff n ρ' ζ' (smul k a) q|
        ≤ ∑ q ∈ range (len n a), (Z k * |coeff n ρ ζ a q - coeff n ρ' ζ' a q| +
            δ k * (|coeff n ρ' ζ' a q| + |coeff n ρ ζ a q - coeff n ρ' ζ' a q|)) :=
          sum_le_sum fun q _ ↦ by
            simp only [coeff]
            rw [show ζ k * coeff n ρ ζ a q - ζ' k * coeff n ρ' ζ' a q =
              ζ' k * (coeff n ρ ζ a q - coeff n ρ' ζ' a q) +
                (ζ k - ζ' k) * coeff n ρ ζ a q by ring]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hZ k) (abs_nonneg _)
            · rw [abs_mul]
              have hx : |coeff n ρ ζ a q| ≤
                  |coeff n ρ' ζ' a q| + |coeff n ρ ζ a q - coeff n ρ' ζ' a q| := by
                have h := abs_sub_abs_le_abs_sub (coeff n ρ ζ a q) (coeff n ρ' ζ' a q)
                linarith
              exact mul_le_mul (hζ k) hx (abs_nonneg _) (hδ k)
      _ = Z k * ∑ q ∈ range (len n a), |coeff n ρ ζ a q - coeff n ρ' ζ' a q| +
            δ k * (∑ q ∈ range (len n a), |coeff n ρ' ζ' a q| +
              ∑ q ∈ range (len n a), |coeff n ρ ζ a q - coeff n ρ' ζ' a q|) := by
          simp only [sum_add_distrib, mul_sum, mul_add]
      _ ≤ Z k * err1 ε₁ S δ Z a + δ k * (size S Z a + err1 ε₁ S δ Z a) :=
          add_le_add (mul_le_mul_of_nonneg_left ih (hZ0 k))
            (mul_le_mul_of_nonneg_left (add_le_add hsa ih) (hδ k))
  | mul a b iha ihb =>
    have hsa := sum_abs_coeff_le (n := n) (ρ' := ρ') (ζ' := ζ') hS hZ a
    have hsb := sum_abs_coeff_le (n := n) (ρ' := ρ') (ζ' := ζ') hS hZ b
    have hsa0 : 0 ≤ size S Z a := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans hsa
    have hDb0 : 0 ≤ ∑ q ∈ range (len n b), |coeff n ρ ζ b q - coeff n ρ' ζ' b q| :=
      sum_nonneg fun _ _ ↦ abs_nonneg _
    have hea0 : 0 ≤ err1 ε₁ S δ Z a := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans iha
    have hbsum : ∑ j ∈ range (len n b), |coeff n ρ ζ b j| ≤
        size S Z b + err1 ε₁ S δ Z b := by
      calc ∑ j ∈ range (len n b), |coeff n ρ ζ b j|
          ≤ ∑ j ∈ range (len n b),
              (|coeff n ρ' ζ' b j| + |coeff n ρ ζ b j - coeff n ρ' ζ' b j|) :=
            sum_le_sum fun j _ ↦ by
              have h := abs_sub_abs_le_abs_sub (coeff n ρ ζ b j) (coeff n ρ' ζ' b j)
              linarith
        _ = ∑ j ∈ range (len n b), |coeff n ρ' ζ' b j| +
              ∑ j ∈ range (len n b), |coeff n ρ ζ b j - coeff n ρ' ζ' b j| := sum_add_distrib
        _ ≤ size S Z b + err1 ε₁ S δ Z b := add_le_add hsb ihb
    -- the difference of two convolutions is the sum of two convolutions
    have hsplit : ∀ q, coeff n ρ ζ (mul a b) q - coeff n ρ' ζ' (mul a b) q =
        (∑ i ∈ range (len n a), ∑ j ∈ range (len n b),
          if i + j = q then (coeff n ρ ζ a i - coeff n ρ' ζ' a i) * coeff n ρ ζ b j else 0) +
        ∑ i ∈ range (len n a), ∑ j ∈ range (len n b),
          if i + j = q then coeff n ρ' ζ' a i * (coeff n ρ ζ b j - coeff n ρ' ζ' b j)
          else 0 := by
      intro q
      simp only [coeff]
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · ring
      · ring
    simp only [len, err1]
    calc ∑ q ∈ range (len n a + len n b - 1),
          |coeff n ρ ζ (mul a b) q - coeff n ρ' ζ' (mul a b) q|
        ≤ ∑ q ∈ range (len n a + len n b - 1),
            (|∑ i ∈ range (len n a), ∑ j ∈ range (len n b),
                if i + j = q then (coeff n ρ ζ a i - coeff n ρ' ζ' a i) * coeff n ρ ζ b j
                else 0| +
              |∑ i ∈ range (len n a), ∑ j ∈ range (len n b),
                if i + j = q then coeff n ρ' ζ' a i * (coeff n ρ ζ b j - coeff n ρ' ζ' b j)
                else 0|) :=
          sum_le_sum fun q _ ↦ by
            rw [hsplit q]
            exact abs_add_le _ _
      _ ≤ (∑ i ∈ range (len n a), |coeff n ρ ζ a i - coeff n ρ' ζ' a i|) *
              ∑ j ∈ range (len n b), |coeff n ρ ζ b j| +
            (∑ i ∈ range (len n a), |coeff n ρ' ζ' a i|) *
              ∑ j ∈ range (len n b), |coeff n ρ ζ b j - coeff n ρ' ζ' b j| := by
          rw [sum_add_distrib]
          exact add_le_add (sum_abs_conv_le _ _ _ _ _) (sum_abs_conv_le _ _ _ _ _)
      _ ≤ err1 ε₁ S δ Z a * (size S Z b + err1 ε₁ S δ Z b) + size S Z a * err1 ε₁ S δ Z b :=
          add_le_add (mul_le_mul iha hbsum (sum_nonneg fun _ _ ↦ abs_nonneg _) hea0)
            (mul_le_mul hsa ihb hDb0 hsa0)
  | shift d a ih =>
    simp only [len, err1]
    rw [Nat.add_comm, sum_range_add, sum_eq_zero fun q hq ↦ by
      simp only [coeff]
      rw [ite_eq_right (by have := mem_range.mp hq; omega),
        ite_eq_right (by have := mem_range.mp hq; omega), sub_zero, abs_zero], zero_add]
    refine le_of_eq_of_le (sum_congr rfl fun q _ ↦ ?_) ih
    simp only [coeff]
    rw [ite_eq_left (Nat.le_add_right d q), ite_eq_left (Nat.le_add_right d q),
      Nat.add_sub_cancel_left]

/-- The bound `err1` is nonnegative, for nonnegative distances and sizes; the sizes are
nonnegative by `err_nonneg`. -/
theorem err1_nonneg {ε₁ S : ι → ℝ} {δ Z : κ → ℝ} (hε : ∀ i, 0 ≤ ε₁ i) (hS : ∀ i, 0 ≤ S i)
    (hδ : ∀ k, 0 ≤ δ k) (hZ : ∀ k, 0 ≤ Z k) (e : RowExpr ι κ) : 0 ≤ err1 ε₁ S δ Z e := by
  have hs : ∀ a : RowExpr ι κ, 0 ≤ size S Z a := fun a ↦
    (err_nonneg (n := fun _ ↦ 0) (ε := fun _ ↦ 0) (fun _ ↦ le_rfl) hS hδ hZ a).2
  induction e with
  | leaf i => exact hε i
  | add a b iha ihb => exact add_nonneg iha ihb
  | smul k a ih =>
    exact add_nonneg (mul_nonneg (hZ k) ih) (mul_nonneg (hδ k) (add_nonneg (hs a) ih))
  | mul a b iha ihb =>
    exact add_nonneg (mul_nonneg iha (add_nonneg (hs b) ihb)) (mul_nonneg (hs a) ihb)
  | shift d a ih => exact ih

end RowExpr

end CAS.Numerics
