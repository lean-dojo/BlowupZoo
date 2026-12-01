/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Derivative bounds of a composition by the Bell polynomial recurrence

## Motivation

Given bounds `A j` of the derivatives of `F` and bounds `G i` of the derivatives of `g`, which
explicit number bounds the `n`-th derivative of `F ∘ g`?

## The idea

Write `(F ∘ g)' = g' · (F' ∘ g)` and take `n` more derivatives with the Leibniz rule:
`(F ∘ g)⁽ⁿ⁺¹⁾ = ∑ᵢ C(n, i) g⁽ⁱ⁺¹⁾ (F' ∘ g)⁽ⁿ⁻ⁱ⁾`. The factor `(F' ∘ g)⁽ⁿ⁻ⁱ⁾` is a composition of
lower order, with `F'` in place of `F`. So the bounds obey the same recurrence, with the bounds
of `F` shifted by one order. This recurrence is the one that defines the partial Bell polynomials
`B_{n,j}`, and the bound is `∑ⱼ A j · B_{n,j} (G 1, G 2, …)`, Faà di Bruno's formula with every
term replaced by its bound. No ordered partition is counted.

## Main results

* `abs_iteratedDeriv_mul_le` (all pairs of functions `Cⁿ` at a point): the Leibniz bound
  `|(f g)⁽ⁿ⁾| ≤ ∑ᵢ C(n, i) A i · B (n - i)`.
* `faaDiBrunoBound A G n`, `faaDiBrunoBound_zero`, `faaDiBrunoBound_succ`, `faaDiBrunoBound_one`,
  `faaDiBrunoBound_two`: the bound and its values `A 0`, `A 1 · G 1`, `A 2 · G 1² + A 1 · G 2`.
* `abs_iteratedDeriv_comp_le_faaDiBrunoBound` (all `F`, `g` that are `Cⁿ` at the point, all
  orders `n`): `|(F ∘ g)⁽ⁿ⁾ (x)| ≤ faaDiBrunoBound A G n`.
* `partialBell x n j`, `partialBell_eq_zero_of_lt`, `faaDiBrunoBound_eq_sum_partialBell` (all
  sequences, all `n ≤ N`): `faaDiBrunoBound A G n = ∑_{j ≤ N} A j · B_{n,j} (G)`.

## Relations

Uses Mathlib's `iteratedDeriv_mul`, `iteratedDeriv_succ'`, `deriv_comp`,
`Filter.EventuallyEq.iteratedDeriv_eq` and `ContDiffAt.derivWithin`.
`abs_iteratedDeriv_mul_le` is the pointwise, finite order form of
`IteratedDerivBoundOn.mul` (`IteratedDerivBound`), which asks for smooth functions on the line
and bounds of every order; that lemma follows by applying this one at each order and point.
`abs_iteratedDeriv_comp_le_faaDiBrunoBound` refines
`norm_iteratedFDeriv_comp_le_of_contDiffAt` (`CompositionBounds`), the bound `n! · B · Dⁿ` of
Mathlib's `norm_iteratedFDeriv_comp_le` for one constant `B` and the powers `Dⁱ`: here every
order has its own bound, on the real line. The exact formula is Mathlib's
`iteratedDeriv_comp_eq_sum_orderedFinpartition`; `iteratedDeriv_comp_two` is the case `n = 2`
of the identity behind `faaDiBrunoBound_two`. `TanDerivBounds` applies the bound to
`g = a tan`.

## What stays open

The bound is for real functions of one real variable. For several factors the Leibniz bound is
iterated, which is the convolution in the order of the factors that numerical codes use; a
statement for a product of matrix and vector valued functions with entrywise bounds is not
written here. The identity of `partialBell` with the sum over partitions is not proved; only the
recurrence is used.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset Filter
open scoped Topology

/-! ### The Leibniz bound -/

/-- **The Leibniz bound at a point.** Let `f` and `g` be `Cⁿ` at `x`, with
`|f⁽ⁱ⁾ (x)| ≤ A i` and `|g⁽ⁱ⁾ (x)| ≤ B i` for `i ≤ n`. Then
`|(f g)⁽ⁿ⁾ (x)| ≤ ∑_{i ≤ n} C(n, i) A i · B (n - i)`. This is the Leibniz rule
`iteratedDeriv_mul` with every term replaced by its bound. Applied to several factors in turn it
is the multinomial bound `∑ n! / (m₁! ⋯ mₖ!) ∏ Aⱼ (mⱼ)`. -/
theorem abs_iteratedDeriv_mul_le {f g : ℝ → ℝ} {x : ℝ} {n : ℕ} {A B : ℕ → ℝ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (hA : ∀ i ≤ n, |iteratedDeriv i f x| ≤ A i) (hB : ∀ i ≤ n, |iteratedDeriv i g x| ≤ B i) :
    |iteratedDeriv n (f * g) x| ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * A i * B (n - i) := by
  rw [iteratedDeriv_mul hf hg]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hA i hi') (hB (n - i) (Nat.sub_le n i)) (abs_nonneg _)
      ((abs_nonneg _).trans (hA i hi'))) (Nat.cast_nonneg _)

/-! ### The bound of a composition -/

/-- The bound of the `n`-th derivative of `F ∘ g` from bounds `A j` of `|F⁽ʲ⁾|` and `G i` of
`|g⁽ⁱ⁾|`, `i ≥ 1`: `A 0` at order `0`, and at order `n + 1`
`∑_{i ≤ n} C(n, i) · G (i + 1) · (the bound of order n - i with A shifted by one)`.
It equals `∑ⱼ A j · B_{n,j} (G 1, G 2, …)` with the partial Bell polynomials
(`faaDiBrunoBound_eq_sum_partialBell`). The value `G 0` is not used. -/
def faaDiBrunoBound : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ
  | A, _, 0 => A 0
  | A, G, n + 1 => ∑ i ∈ range (n + 1),
      (n.choose i : ℝ) * G (i + 1) * faaDiBrunoBound (fun j ↦ A (j + 1)) G (n - i)

/-- At order `0` the bound is the bound of `F`. -/
theorem faaDiBrunoBound_zero (A G : ℕ → ℝ) : faaDiBrunoBound A G 0 = A 0 := by
  rw [faaDiBrunoBound]

/-- The recurrence of the bound: order `n + 1` from the orders `≤ n` with `A` shifted. -/
theorem faaDiBrunoBound_succ (A G : ℕ → ℝ) (n : ℕ) :
    faaDiBrunoBound A G (n + 1) = ∑ i ∈ range (n + 1),
      (n.choose i : ℝ) * G (i + 1) * faaDiBrunoBound (fun j ↦ A (j + 1)) G (n - i) := by
  rw [faaDiBrunoBound]

/-- At order `1` the bound is `A 1 · G 1`, the chain rule. -/
theorem faaDiBrunoBound_one (A G : ℕ → ℝ) : faaDiBrunoBound A G 1 = A 1 * G 1 := by
  change faaDiBrunoBound A G (0 + 1) = A 1 * G 1
  rw [faaDiBrunoBound_succ, sum_range_succ, sum_range_zero, zero_add, Nat.choose_self,
    Nat.cast_one, one_mul, Nat.sub_self, faaDiBrunoBound_zero, zero_add, mul_comm]

/-- At order `2` the bound is `A 2 · G 1² + A 1 · G 2`, the bound of
`(F ∘ g)'' = F'' (g) g'² + F' (g) g''`. -/
theorem faaDiBrunoBound_two (A G : ℕ → ℝ) :
    faaDiBrunoBound A G 2 = A 2 * G 1 ^ 2 + A 1 * G 2 := by
  change faaDiBrunoBound A G (1 + 1) = A 2 * G 1 ^ 2 + A 1 * G 2
  rw [faaDiBrunoBound_succ, sum_range_succ, sum_range_one, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, one_mul, one_mul, Nat.sub_zero, Nat.sub_self,
    faaDiBrunoBound_one, faaDiBrunoBound_zero, zero_add, one_add_one_eq_two]
  ring

/-- **The bound of a composition at a point.** Let `F` be `Cⁿ` at `g x` and `g` be `Cⁿ` at `x`,
with `|F⁽ʲ⁾ (g x)| ≤ A j` for `j ≤ n` and `|g⁽ⁱ⁾ (x)| ≤ G i` for `1 ≤ i ≤ n`. Then

`|(F ∘ g)⁽ⁿ⁾ (x)| ≤ faaDiBrunoBound A G n`.

This turns bounds of a function of one variable into bounds of the function in a new variable,
order by order. The proof is by induction on `n` for all `F` at once: near `x`,
`(F ∘ g)' = g' · (F' ∘ g)`, the Leibniz bound splits the `n`-th derivative of the product, and
the induction hypothesis bounds the derivatives of `F' ∘ g` with `A` shifted by one. -/
theorem abs_iteratedDeriv_comp_le_faaDiBrunoBound {F g : ℝ → ℝ} {x : ℝ} {n : ℕ}
    {A G : ℕ → ℝ} (hF : ContDiffAt ℝ n F (g x)) (hg : ContDiffAt ℝ n g x)
    (hA : ∀ j ≤ n, |iteratedDeriv j F (g x)| ≤ A j)
    (hG : ∀ i, 1 ≤ i → i ≤ n → |iteratedDeriv i g x| ≤ G i) :
    |iteratedDeriv n (F ∘ g) x| ≤ faaDiBrunoBound A G n := by
  induction n using Nat.case_strong_induction_on generalizing F A with
  | zero =>
    have h0 := hA 0 le_rfl
    rw [iteratedDeriv_zero] at h0
    rw [faaDiBrunoBound_zero, iteratedDeriv_zero]
    exact h0
  | succ n ih =>
    -- `g` is differentiable near `x` and `F` near `g x`
    have hn0 : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by positivity
    have hgd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
      (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt hn0
    have hFd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F (g y) :=
      hg.continuousAt.tendsto.eventually
        ((hF.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt hn0)
    -- near `x` the derivative of the composition is the product `g' · (F' ∘ g)`
    have hd : deriv (F ∘ g) =ᶠ[𝓝 x] deriv g * (deriv F ∘ g) := by
      filter_upwards [hgd, hFd] with y hy hFy
      rw [deriv_comp y hFy hy, Pi.mul_apply, Function.comp_apply, mul_comm]
    -- both factors are `Cⁿ` at `x`
    have hdg : ContDiffAt ℝ n (deriv g) x := hg.derivWithin (by exact_mod_cast le_rfl)
    have hdF : ContDiffAt ℝ n (deriv F ∘ g) x :=
      (hF.derivWithin (by exact_mod_cast le_rfl)).comp x
        (hg.of_le (by exact_mod_cast Nat.le_succ n))
    rw [iteratedDeriv_succ', hd.iteratedDeriv_eq n, faaDiBrunoBound_succ]
    refine abs_iteratedDeriv_mul_le (A := fun i ↦ G (i + 1))
      (B := faaDiBrunoBound (fun j ↦ A (j + 1)) G) hdg hdF (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · -- the derivatives of `g'` are those of `g`, one order higher
      show |iteratedDeriv i (deriv g) x| ≤ G (i + 1)
      rw [← iteratedDeriv_succ']
      exact hG (i + 1) (by omega) (by omega)
    · -- the induction hypothesis for `F'`, with the bounds of `F` shifted by one order
      refine ih i hi (F := deriv F) (A := fun j ↦ A (j + 1))
        (hF.derivWithin (by exact_mod_cast Nat.succ_le_succ hi))
        (hg.of_le (by exact_mod_cast hi.trans (Nat.le_succ n))) (fun j hj ↦ ?_)
        (fun i' h1 hi' ↦ hG i' h1 (by omega))
      show |iteratedDeriv j (deriv F) (g x)| ≤ A (j + 1)
      rw [← iteratedDeriv_succ']
      exact hA (j + 1) (by omega)

/-! ### The partial Bell polynomials -/

/-- The partial Bell polynomial `B_{n,j} (x 1, x 2, …)`, by the recurrence
`B_{0,0} = 1`, `B_{n,0} = B_{0,j} = 0` otherwise, and
`B_{n+1,j+1} = ∑_{i ≤ n} C(n, i) · x (i + 1) · B_{n-i,j}`. The terms with `n - i < j` vanish
(`partialBell_eq_zero_of_lt`), so the sum runs in effect over `i ≤ n - j`. The value `x 0` is
not used. -/
def partialBell (x : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, j + 1 => ∑ i ∈ range (n + 1), (n.choose i : ℝ) * x (i + 1) * partialBell x (n - i) j

/-- `B_{0,0} = 1`. -/
theorem partialBell_zero_zero (x : ℕ → ℝ) : partialBell x 0 0 = 1 := by
  rw [partialBell]

/-- `B_{0,j} = 0` for `j ≥ 1`. -/
theorem partialBell_zero_succ (x : ℕ → ℝ) (j : ℕ) : partialBell x 0 (j + 1) = 0 := by
  rw [partialBell]

/-- `B_{n,0} = 0` for `n ≥ 1`. -/
theorem partialBell_succ_zero (x : ℕ → ℝ) (n : ℕ) : partialBell x (n + 1) 0 = 0 := by
  rw [partialBell]

/-- The recurrence `B_{n+1,j+1} = ∑_{i ≤ n} C(n, i) · x (i + 1) · B_{n-i,j}`. -/
theorem partialBell_succ_succ (x : ℕ → ℝ) (n j : ℕ) :
    partialBell x (n + 1) (j + 1) =
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * x (i + 1) * partialBell x (n - i) j := by
  rw [partialBell]

/-- `B_{n,j} = 0` for `j > n`: a derivative of order `n` has no term with more than `n` factors
of derivatives of `g`. -/
theorem partialBell_eq_zero_of_lt (x : ℕ → ℝ) {n j : ℕ} (h : n < j) : partialBell x n j = 0 := by
  induction n using Nat.case_strong_induction_on generalizing j with
  | zero =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact partialBell_zero_succ x j
  | succ n ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [partialBell_succ_succ]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [ih (n - i) (Nat.sub_le n i) (j := j) (by omega), mul_zero]

/-- **The bound is Faà di Bruno's formula with the Bell polynomials.** For `n ≤ N`,
`faaDiBrunoBound A G n = ∑_{j ≤ N} A j · B_{n,j} (G)`. For `n ≥ 1` the term `j = 0` vanishes and
the terms `j > n` vanish, so this is `∑_{j=1}^{n} A j · B_{n,j} (G 1, …, G (n - j + 1))`, the
bound of `(F ∘ g)⁽ⁿ⁾ = ∑ⱼ F⁽ʲ⁾ (g) B_{n,j} (g', g'', …)`. -/
theorem faaDiBrunoBound_eq_sum_partialBell (A G : ℕ → ℝ) {n N : ℕ} (hn : n ≤ N) :
    faaDiBrunoBound A G n = ∑ j ∈ range (N + 1), A j * partialBell G n j := by
  induction n using Nat.case_strong_induction_on generalizing A N with
  | zero =>
    rw [faaDiBrunoBound_zero, sum_range_succ']
    simp only [partialBell_zero_succ, partialBell_zero_zero, mul_zero, sum_const_zero, zero_add,
      mul_one]
  | succ n ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [sum_range_succ', partialBell_succ_zero, mul_zero, add_zero, faaDiBrunoBound_succ]
    simp only [partialBell_succ_succ, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [ih (n - i) (Nat.sub_le n i) (fun j ↦ A (j + 1)) (N := N) (by omega), mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring

end PDE.Analysis
