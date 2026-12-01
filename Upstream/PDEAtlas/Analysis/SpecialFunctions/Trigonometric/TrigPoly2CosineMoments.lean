/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2FrequencyNorms
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Cells
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Coefficients
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Coefficient moments of sums of single modes and of `cos β` times a table

## Motivation

A sum of squared tables is bounded on a cell of a grid by its values at the vertices and by the
coefficient moments `∑ |c| k^a l^b` of the tables (`sum_sq_eval_le_of_cell`). A certificate has
tables of the form `cos β · p`, where `p` is a sum of single modes with known coefficients.
Which sums over the coefficients of `p` bound the moments of `cos β · p`, and how do bounds of
the moments enter the two constants of the cell?

## The idea

The moment of order `(a, b)` of a table is the `ℓ¹` norm of its derivative of order `a` in `β`
and `b` in `θ`, and the iterated derivative is a frequency operator of type `(a, b)`. So the
moment of a sum of single modes is at most the sum of `k^a l^b |c|` over the modes. The product
with `cos β` moves the coefficient at the frequency `k` to the frequencies `k + 1` and `|k - 1|`,
with the factor `1/2` each, so its moment of order `(a, b)` is at most the sum of
`|c| (k + 1)^a l^b`, and the binomial theorem writes this as a combination of the moments of `p`
of the orders `(i, b)`, `i ≤ a`. The two constants of a cell are increasing in the moments, so
bounds of the moments bound them.

## Main results

All for tables of every degree (scope: all).

* `isFrequencyOp_iterate`: the iterated derivative `dβ^[a] ∘ dθ^[b]` is a frequency operator of
  type `(a, b)`.
* `moment_sum_monomial_le`: the moment of order `(a, b)` of a finite sum of single modes is at
  most the sum of `k^a l^b |c|`.
* `moment_cosβ_mul_le`: `moment (cos β · p) a b ≤ ∑_{i ≤ a} (a choose i) moment p i b`, for real
  tables.
* `sqSumβBound_le_of_moment_le`, `sqSumθBound_le_of_moment_le`: the constants
  `2 ∑ (μ₁₀² + μ₀₀ μ₂₀)` and `2 ∑ (μ₀₁² + μ₀₀ μ₀₂)` of a family of real tables from bounds of
  their moments.

## Relations

Uses `IsFrequencyOp` with `IsFrequencyOp.dβ`, `IsFrequencyOp.dθ`,
`IsFrequencyOp.l1Norm_apply_sum_monomial_le` (staged, `TrigPoly2FrequencyNorms`), and PDEAtlas's
`l1Norm_iterate_dβ_dθ`, `moment_eq_sum_range`, `moment_nonneg` (`TrigPoly2Moments`),
`coeffN_cosβ_mul` (`TrigPoly2Coefficients`), `coeffN_eq_zero_of_le_β` (`TrigPoly2Quotient`),
`sqSumβBound`, `sqSumθBound` (`TrigPoly2Cells`). `moment_cosβ_mul_of_evenBlock`
(`TrigPoly2BlockMoments`) is the exact formula for tables supported on one block of even
frequencies; the inequality here holds for every table. BlowupZoo's certificate of (4.68) of
Hou, Wang and Yang (arXiv:2509.25116v3) uses the five statements
(`ExactCert/EigenResidual/SupTables.lean`, `SupMoments.lean`); level 8 proves the step of the
last two inline for its even fields (`Profile/FiniteRank/EvenSup/MomentChecks.lean`). The
module belongs next to `TrigPoly2Moments.lean` and `TrigPoly2Cells.lean`.

## What stays open

The bound of the moments of `cos β · p` is not sharp: the exact weight of `|c_k|` is
`((k + 1)^a + |k - 1|^a) / 2`. There is no statement for `sin β` times a table or for products
of two general tables.
-/

@[expose] public section

namespace PDE.Analysis.TrigPoly2

open Finset

variable {Mβ Mθ Nβ Nθ : ℕ}

/-! ### Sums of single modes -/

section Modes

variable {R : Type} [Field R] [Algebra R ℝ]

/-- **The iterated derivative is a frequency operator.** For all `a`, `b`: the map
`p ↦ dβ^[a] (dθ^[b] p)` is a frequency operator of type `(a, b)`. -/
theorem isFrequencyOp_iterate (a b : ℕ) :
    IsFrequencyOp a b (fun p : TrigPoly2 Mβ Mθ R ↦ dβ^[a] (dθ^[b] p)) := by
  induction a with
  | zero =>
    induction b with
    | zero => exact isFrequencyOp_id
    | succ b ih =>
      have e : (fun p : TrigPoly2 Mβ Mθ R ↦ dβ^[0] (dθ^[b + 1] p)) =
          fun p ↦ (dβ^[0] (dθ^[b] p)).dθ :=
        funext fun p ↦ by
          simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply']
      rw [e]
      exact ih.dθ
  | succ a ih =>
    have e : (fun p : TrigPoly2 Mβ Mθ R ↦ dβ^[a + 1] (dθ^[b] p)) =
        fun p ↦ (dβ^[a] (dθ^[b] p)).dβ :=
      funext fun p ↦ Function.iterate_succ_apply' _ _ _
    rw [e]
    exact ih.dβ

/-- **The moment of a sum of single modes.** The moment of order `(a, b)` of the finite sum of
the single modes `monomial (i x) (j x) (k x) (l x) (c x)`, `x ∈ s`, is at most the sum of
`(k x) ^ a * (l x) ^ b * |c x|`. -/
theorem moment_sum_monomial_le {ι : Type*} (s : Finset ι) (i j : ι → Fin 2)
    (k : ι → Fin (Mβ + 1)) (l : ι → Fin (Mθ + 1)) (c : ι → R) (a b : ℕ) :
    (∑ x ∈ s, monomial (i x) (j x) (k x) (l x) (c x)).moment a b ≤
      ∑ x ∈ s, ((k x : ℕ) : ℝ) ^ a * ((l x : ℕ) : ℝ) ^ b * |algebraMap R ℝ (c x)| := by
  rw [← l1Norm_iterate_dβ_dθ]
  exact (isFrequencyOp_iterate a b).l1Norm_apply_sum_monomial_le s i j k l c

end Modes

/-! ### The product with `cos β` -/

/-- A sequence `h ≥ 0` that vanishes above `n`, moved one place up and one place down with the
factor `1/2` each, against a monotone weight `w`: the weighted sum is at most the sum of
`h k * w (k + 1)`. This is the step from the coefficients of `p` to those of `cos β · p`. -/
private theorem sum_shift_le (n : ℕ) (h w : ℕ → ℝ) (hh : ∀ k, 0 ≤ h k)
    (hz : ∀ k, n + 1 ≤ k → h k = 0) (hw : Monotone w) :
    ∑ K ∈ range (n + 1 + 1), (h (K + 1) + (if 1 ≤ K then h (K - 1) else 0) +
        (if K = 1 then h 0 else 0)) / 2 * w K ≤ ∑ k ∈ range (n + 1), h k * w (k + 1) := by
  have hB : ∑ K ∈ range (n + 1 + 1), (if 1 ≤ K then h (K - 1) else 0) * w K =
      ∑ k ∈ range (n + 1), h k * w (k + 1) := by
    rw [sum_range_succ' _ (n + 1)]
    simp
  have hC : ∑ K ∈ range (n + 1 + 1), (if K = 1 then h 0 else 0) * w K = h 0 * w 1 := by
    rw [sum_range_succ' _ (n + 1), sum_range_succ' _ n]
    simp
  have hA : ∑ K ∈ range (n + 1 + 1), h (K + 1) * w K ≤
      ∑ K ∈ range n, h (K + 1) * w (K + 1 + 1) := by
    rw [sum_range_succ, sum_range_succ, hz (n + 1 + 1) (by omega), hz (n + 1) le_rfl, zero_mul,
      zero_mul, add_zero, add_zero]
    exact sum_le_sum fun K _ ↦ mul_le_mul_of_nonneg_left (hw (by omega)) (hh _)
  have hS : ∑ k ∈ range (n + 1), h k * w (k + 1) =
      ∑ K ∈ range n, h (K + 1) * w (K + 1 + 1) + h 0 * w 1 := by
    rw [sum_range_succ' _ n]
  have e : ∑ K ∈ range (n + 1 + 1), (h (K + 1) + (if 1 ≤ K then h (K - 1) else 0) +
      (if K = 1 then h 0 else 0)) / 2 * w K =
      (∑ K ∈ range (n + 1 + 1), h (K + 1) * w K +
        ∑ K ∈ range (n + 1 + 1), (if 1 ≤ K then h (K - 1) else 0) * w K +
        ∑ K ∈ range (n + 1 + 1), (if K = 1 then h 0 else 0) * w K) / 2 := by
    rw [← sum_add_distrib, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun K _ ↦ by ring
  rw [e, hB, hC]
  linarith

/-- The coefficients of `cos β · p` in one block and at one frequency in `θ`, weighted with
`K ^ a`, against those of `p` weighted with `(k + 1) ^ a`. -/
private theorem sum_abs_coeffN_cosβ_mul_le (p : TrigPoly2 Nβ Nθ ℝ) (a : ℕ) (I J : Fin 2)
    (T : ℕ) :
    ∑ K ∈ range (1 + Nβ + 1), |((cosβ : TrigPoly2 1 0 ℝ).mul p).coeffN I J K T| * (K : ℝ) ^ a ≤
      ∑ k ∈ range (Nβ + 1), |p.coeffN I J k T| * ((k : ℝ) + 1) ^ a := by
  have hs := sum_shift_le Nβ (fun k ↦ |p.coeffN I J k T|) (fun K ↦ (K : ℝ) ^ a)
    (fun _ ↦ abs_nonneg _)
    (fun k hk ↦ by rw [coeffN_eq_zero_of_le_β p I J T hk, abs_zero])
    (fun x y hxy ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hxy) a)
  rw [show 1 + Nβ + 1 = Nβ + 1 + 1 by ring]
  refine (sum_le_sum fun K _ ↦ ?_).trans
    (hs.trans (le_of_eq (sum_congr rfl fun k _ ↦ by rw [Nat.cast_add, Nat.cast_one])))
  rw [coeffN_cosβ_mul, abs_div, abs_two]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by norm_num))
    (by positivity)
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · split_ifs
    · exact le_rfl
    · rw [abs_zero]
  · split_ifs with h1 h2
    · rw [one_mul]
    · rw [neg_one_mul, abs_neg]
    · rw [abs_zero]

/-- **The moments of `cos β` times a table.** For every real table `p` and all orders `(a, b)`:
the moment `∑ |c| k^a l^b` of `cos β · p` is at most `∑_{i ≤ a} (a choose i)` times the moment
of order `(i, b)` of `p`. A coefficient of `p` at the frequency `k` in `β` moves to the
frequencies `k + 1` and `|k - 1|`, and `(k + 1)^a = ∑_i (a choose i) k^i`. -/
theorem moment_cosβ_mul_le (p : TrigPoly2 Nβ Nθ ℝ) (a b : ℕ) :
    ((cosβ : TrigPoly2 1 0 ℝ).mul p).moment a b ≤
      ∑ i ∈ range (a + 1), (a.choose i : ℝ) * p.moment i b := by
  -- the right side as one sum over the coefficients of `p` with the weight `(k + 1) ^ a`
  have hR : ∑ i ∈ range (a + 1), (a.choose i : ℝ) * p.moment i b =
      ∑ I, ∑ J, ∑ k ∈ range (Nβ + 1), ∑ T ∈ range (Nθ + 1),
        |p.coeffN I J k T| * ((k : ℝ) + 1) ^ a * (T : ℝ) ^ b := by
    simp only [moment_eq_sum_range, Algebra.algebraMap_self, RingHom.id_apply, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun I _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun J _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [add_pow, mul_sum, sum_mul]
    exact sum_congr rfl fun i _ ↦ by
      rw [one_pow]
      ring
  rw [hR, moment_eq_sum_range]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, zero_add]
  refine sum_le_sum fun I _ ↦ sum_le_sum fun J _ ↦ ?_
  rw [sum_comm, sum_comm (s := range (Nβ + 1))]
  refine sum_le_sum fun T _ ↦ ?_
  rw [← sum_mul, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_abs_coeffN_cosβ_mul_le p a I J T) (by positivity)

/-! ### The constants of a cell from bounds of the moments -/

/-- A sum of `μ₁² + μ₀ μ₂` over a family of real tables, for moments `μ` of any three orders,
is increasing in the moments. -/
private theorem two_mul_sum_moment_le {ι : Type*} [Fintype ι] (T : ι → TrigPoly2 Mβ Mθ ℝ)
    (a₀ b₀ a₁ b₁ a₂ b₂ : ℕ) {m₀ m₁ m₂ : ι → ℝ} (h₀ : ∀ i, (T i).moment a₀ b₀ ≤ m₀ i)
    (h₁ : ∀ i, (T i).moment a₁ b₁ ≤ m₁ i) (h₂ : ∀ i, (T i).moment a₂ b₂ ≤ m₂ i) :
    2 * ∑ i, ((T i).moment a₁ b₁ ^ 2 + (T i).moment a₀ b₀ * (T i).moment a₂ b₂) ≤
      2 * ∑ i, (m₁ i ^ 2 + m₀ i * m₂ i) :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ add_le_add
    (pow_le_pow_left₀ ((T i).moment_nonneg a₁ b₁) (h₁ i) 2)
    (mul_le_mul (h₀ i) (h₂ i) ((T i).moment_nonneg a₂ b₂)
      (((T i).moment_nonneg a₀ b₀).trans (h₀ i)))) (by norm_num)

/-- **The constant of the second derivative in `β` from bounds of the moments.** For a finite
family of real tables with `moment 0 0 ≤ m₀`, `moment 1 0 ≤ m₁` and `moment 2 0 ≤ m₂`:
`sqSumβBound ≤ 2 ∑ (m₁² + m₀ m₂)`. -/
theorem sqSumβBound_le_of_moment_le {ι : Type*} [Fintype ι] {T : ι → TrigPoly2 Mβ Mθ ℝ}
    {m₀ m₁ m₂ : ι → ℝ} (h₀ : ∀ i, (T i).moment 0 0 ≤ m₀ i) (h₁ : ∀ i, (T i).moment 1 0 ≤ m₁ i)
    (h₂ : ∀ i, (T i).moment 2 0 ≤ m₂ i) :
    sqSumβBound T ≤ 2 * ∑ i, (m₁ i ^ 2 + m₀ i * m₂ i) :=
  two_mul_sum_moment_le T 0 0 1 0 2 0 h₀ h₁ h₂

/-- **The constant of the second derivative in `θ` from bounds of the moments.** For a finite
family of real tables with `moment 0 0 ≤ m₀`, `moment 0 1 ≤ m₁` and `moment 0 2 ≤ m₂`:
`sqSumθBound ≤ 2 ∑ (m₁² + m₀ m₂)`. -/
theorem sqSumθBound_le_of_moment_le {ι : Type*} [Fintype ι] {T : ι → TrigPoly2 Mβ Mθ ℝ}
    {m₀ m₁ m₂ : ι → ℝ} (h₀ : ∀ i, (T i).moment 0 0 ≤ m₀ i) (h₁ : ∀ i, (T i).moment 0 1 ≤ m₁ i)
    (h₂ : ∀ i, (T i).moment 0 2 ≤ m₂ i) :
    sqSumθBound T ≤ 2 * ∑ i, (m₁ i ^ 2 + m₀ i * m₂ i) :=
  two_mul_sum_moment_le T 0 0 0 1 0 2 h₀ h₁ h₂

end PDE.Analysis.TrigPoly2
