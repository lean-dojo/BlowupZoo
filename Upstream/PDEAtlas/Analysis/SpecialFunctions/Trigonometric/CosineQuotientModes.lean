/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Separable

/-!
# The quotient by the cosine of a table with replaced modes

## Motivation

A certificate evaluates a trigonometric table at a node with stored values of the modes
`cos (kβ)`, `sin (kβ)` in the place of the exact ones (`TrigPoly2.approxEval`). PDEAtlas says
which modes a derivative and a quotient by the sine need (`derivModes`, `divSinModes`). A table
that is odd about `π/2` can be divided by `cos β` (`TrigPoly2.divCosβ`). Which modes does this
quotient need, and what are they for an even and for an odd frequency?

## The idea

The quotient replaces each mode `m_i (kβ)` by `∑_{n < k} w(n, k) σ(n, k) m_i (nβ)`, with the
weights `trigQuotientWeight` and the signs `trigQuotientSign`, for cosines and sines alike. So
the value with replaced modes of the quotient is the value of the table with the modes
`divCosModes A`, where the same sum is taken over the stored modes. This is an exchange of two
finite sums; the weights vanish on and above the diagonal.

The nonzero weights of an even frequency `2j` sit at the odd indices `2s + 1`, with the value
`2` and the sign `(-1)^(j-1-s)`. Those of an odd frequency `2l + 1` sit at the even indices:
`1` with the sign `(-1)^l` at `0`, and `2` with the sign `(-1)^(l-1-s)` at `2s + 2`.

## Main results

* `TrigPoly2.divCosModes` (scope: all stored modes): the modes after the quotient by the
  cosine.
* `TrigPoly2.approxEval_divCosβ`, `TrigPoly2.approxEval_divCosθ` (all tables over a field with
  a map to the reals, all stored modes): the value with replaced modes of the quotient.
* `sum_range_two_mul` (all real sequences): a sum over `2j` indices in pairs.
* `sum_range_trigQuotientWeight_mul_sign_even`, `sum_range_trigQuotientWeight_mul_sign_odd`
  (all frequencies, all real sequences): the signed weights of an even and of an odd frequency.
* `TrigPoly2.divCosModes_even`, `TrigPoly2.divCosModes_odd` (all stored modes): the modes after
  the quotient at an even and at an odd frequency.

## Relations

These are the twins of PDEAtlas's `TrigPoly2.divSinModes`, `approxEval_divSinβ`,
`approxEval_divSinθ` (`TrigPoly2Separable.lean`) and of `sum_range_trigQuotientWeight_even`,
`sum_range_trigQuotientWeight_odd` (`QuotientWeightParity.lean`), next to which this module
belongs. The coefficients of the quotient are `TrigPoly2.coeffN_divCosβ` and
`coeffN_divCosθ`. The certificate of the eigenpair residual of Hou, Wang and Yang
(arXiv:2509.25116v3, (4.66)) divides the velocity by `cos β` in the eigenvalue term.

## What stays open

Nothing.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset

/-- A sum over `2j` indices in pairs: the even index `2s` and the odd index `2s + 1`, for every
real sequence. -/
theorem sum_range_two_mul (g : ℕ → ℝ) (j : ℕ) :
    ∑ n ∈ range (2 * j), g n = ∑ s ∈ range j, (g (2 * s) + g (2 * s + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- The weight of an index with the parity of the frequency vanishes. -/
private theorem trigQuotientWeight_of_even_sub {n k : ℕ} (h : (k - n) % 2 = 0) :
    trigQuotientWeight n k = 0 := by
  simp only [trigQuotientWeight]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h'.2 (by omega)

/-- The weight of a positive index below the frequency with the other parity is `2`. -/
private theorem trigQuotientWeight_of_odd_sub {n k : ℕ} (hn : n ≠ 0) (hk : n < k)
    (h : (k - n) % 2 = 1) : trigQuotientWeight n k = 2 := by
  simp only [trigQuotientWeight]
  rw [ite_eq_left ⟨hk, h⟩, ite_eq_right hn]

/-- **The signed quotient weights of an even frequency**:
`m (2j x) / cos x = 2 ∑_{s < j} (-1)^(j-1-s) m ((2s+1) x)`, for every real sequence `f` in the
place of the modes. -/
theorem sum_range_trigQuotientWeight_mul_sign_even (j : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ range (2 * j),
        ((trigQuotientWeight n (2 * j) * trigQuotientSign n (2 * j) : ℤ) : ℝ) * f n =
      ∑ s ∈ range j, 2 * (-1) ^ (j - 1 - s) * f (2 * s + 1) := by
  rw [sum_range_two_mul]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.mp hs
  have hσ : trigQuotientSign (2 * s + 1) (2 * j) = (-1) ^ (j - 1 - s) := by
    rw [trigQuotientSign, show (2 * j - 1 - (2 * s + 1)) / 2 = j - 1 - s by omega]
  rw [trigQuotientWeight_of_even_sub (by omega),
    trigQuotientWeight_of_odd_sub (by omega) (by omega) (by omega), hσ]
  push_cast
  ring

/-- **The signed quotient weights of an odd frequency**:
`m ((2l+1) x) / cos x = (-1)^l m (0) + 2 ∑_{s < l} (-1)^(l-1-s) m ((2s+2) x)`, for every real
sequence `f` in the place of the modes. -/
theorem sum_range_trigQuotientWeight_mul_sign_odd (l : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ range (2 * l + 1),
        ((trigQuotientWeight n (2 * l + 1) * trigQuotientSign n (2 * l + 1) : ℤ) : ℝ) * f n =
      (-1) ^ l * f 0 + ∑ s ∈ range l, 2 * (-1) ^ (l - 1 - s) * f (2 * s + 2) := by
  rw [sum_range_succ', sum_range_two_mul, add_comm]
  congr 1
  · have c : 0 < 2 * l + 1 ∧ (2 * l + 1 - 0) % 2 = 1 := ⟨by omega, by omega⟩
    have h0 : trigQuotientWeight 0 (2 * l + 1) = 1 := by
      simp only [trigQuotientWeight, c, and_self, ↓reduceIte]
    rw [h0, trigQuotientSign, show (2 * l + 1 - 1 - 0) / 2 = l by omega]
    push_cast
    ring
  · refine sum_congr rfl fun s hs ↦ ?_
    have hs' := mem_range.mp hs
    have hσ : trigQuotientSign (2 * s + 2) (2 * l + 1) = (-1) ^ (l - 1 - s) := by
      rw [trigQuotientSign, show (2 * l + 1 - 1 - (2 * s + 2)) / 2 = l - 1 - s by omega]
    rw [show 2 * s + 1 + 1 = 2 * s + 2 by omega, trigQuotientWeight_of_even_sub (by omega),
      trigQuotientWeight_of_odd_sub (by omega) (by omega) (by omega), hσ]
    push_cast
    ring

namespace TrigPoly2

variable {Mβ Mθ : ℕ} {R : Type} [Field R] [Algebra R ℝ]

/-- The modes after the quotient by the cosine: `m_i (kx)` becomes
`∑_{n < k} w(n, k) σ(n, k) m_i (nx)`, for cosines (`i = 0`) and sines (`i = 1`) alike. -/
def divCosModes (A : Fin 2 → ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  fun i k ↦ ∑ n ∈ range k, ((trigQuotientWeight n k * trigQuotientSign n k : ℤ) : ℝ) * A i n

/-- The modes after the quotient by the cosine at an even frequency `2j`. -/
theorem divCosModes_even (A : Fin 2 → ℕ → ℝ) (i : Fin 2) (j : ℕ) :
    divCosModes A i (2 * j) = ∑ s ∈ range j, 2 * (-1) ^ (j - 1 - s) * A i (2 * s + 1) :=
  sum_range_trigQuotientWeight_mul_sign_even j (A i)

/-- The modes after the quotient by the cosine at an odd frequency `2l + 1`. -/
theorem divCosModes_odd (A : Fin 2 → ℕ → ℝ) (i : Fin 2) (l : ℕ) :
    divCosModes A i (2 * l + 1) =
      (-1) ^ l * A i 0 + ∑ s ∈ range l, 2 * (-1) ^ (l - 1 - s) * A i (2 * s + 2) :=
  sum_range_trigQuotientWeight_mul_sign_odd l (A i)

/-- The signed weight vanishes on and above the diagonal. -/
private theorem signedWeight_eq_zero {n k : ℕ} (h : k ≤ n) :
    ((trigQuotientWeight n k * trigQuotientSign n k : ℤ) : ℝ) = 0 := by
  rw [trigQuotientWeight_eq_zero h, zero_mul, Int.cast_zero]

/-- A sum against the signed weights up to any index at least the frequency minus one is the
sum below the frequency. -/
private theorem sum_range_signedWeight_eq {K k : ℕ} (hk : k ≤ K + 1) (f : ℕ → ℝ) :
    ∑ n ∈ range (K + 1), ((trigQuotientWeight n k * trigQuotientSign n k : ℤ) : ℝ) * f n =
      ∑ n ∈ range k, ((trigQuotientWeight n k * trigQuotientSign n k : ℤ) : ℝ) * f n := by
  rcases Nat.lt_or_ge K k with h | h
  · obtain rfl : k = K + 1 := by omega
    rfl
  · refine (sum_subset (range_subset_range.mpr (by omega)) fun n hn hn' ↦ ?_).symm
    rw [signedWeight_eq_zero (by simpa using hn'), zero_mul]

/-- The exchange of the two sums of the quotient in the first variable. -/
private theorem sum_divCos_aux (M N : ℕ) (P : ℕ → ℕ → ℝ) (A B : ℕ → ℝ) :
    ∑ n ∈ range (M - 1 + 1), ∑ l ∈ range N,
        (∑ k ∈ range (M + 1),
          ((trigQuotientWeight n k * trigQuotientSign n k : ℤ) : ℝ) * P k l) * A n * B l =
      ∑ k ∈ range (M + 1), ∑ l ∈ range N,
        (P k l * ∑ n ∈ range k,
          ((trigQuotientWeight n k * trigQuotientSign n k : ℤ) : ℝ) * A n) * B l := by
  have h : ∀ k ∈ range (M + 1), ∀ l,
      (P k l * ∑ n ∈ range k,
        ((trigQuotientWeight n k * trigQuotientSign n k : ℤ) : ℝ) * A n) * B l =
      ∑ n ∈ range (M - 1 + 1),
        ((trigQuotientWeight n k * trigQuotientSign n k : ℤ) : ℝ) * P k l * A n * B l := by
    intro k hk l
    rw [← sum_range_signedWeight_eq (K := M - 1) (by have := mem_range.mp hk; omega), mul_sum,
      sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [sum_congr rfl fun k hk ↦ sum_congr rfl fun l _ ↦ h k hk l]
  simp only [sum_mul]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun l _ ↦ sum_comm) ?_
  exact sum_comm

/-- The exchange of the two sums of the quotient in the second variable. -/
private theorem sum_divCos_aux' (M N : ℕ) (P : ℕ → ℕ → ℝ) (A B : ℕ → ℝ) :
    ∑ k ∈ range N, ∑ n ∈ range (M - 1 + 1),
        (∑ l ∈ range (M + 1),
          ((trigQuotientWeight n l * trigQuotientSign n l : ℤ) : ℝ) * P k l) * A k * B n =
      ∑ k ∈ range N, ∑ l ∈ range (M + 1),
        P k l * A k * ∑ n ∈ range l,
          ((trigQuotientWeight n l * trigQuotientSign n l : ℤ) : ℝ) * B n := by
  refine sum_congr rfl fun k _ ↦ ?_
  have h := sum_divCos_aux M 1 (fun l _ ↦ P k l) B (fun _ ↦ A k)
  simp only [sum_range_one] at h
  calc _ = ∑ n ∈ range (M - 1 + 1), (∑ l ∈ range (M + 1),
        ((trigQuotientWeight n l * trigQuotientSign n l : ℤ) : ℝ) * P k l) * B n * A k :=
        sum_congr rfl fun _ _ ↦ by ring
    _ = _ := h
    _ = _ := sum_congr rfl fun _ _ ↦ by ring

/-- **The value with replaced modes of `divCosβ p`** is that of `p` with the modes
`divCosModes A` in `β`, for every table and all stored modes. -/
theorem approxEval_divCosβ (p : TrigPoly2 Mβ Mθ R) (A B : Fin 2 → ℕ → ℝ) :
    (divCosβ p).approxEval A B = p.approxEval (divCosModes A) B := by
  rw [approxEval_eq_sum_range, approxEval_eq_sum_range]
  simp only [coeffN_divCosβ, divCosModes, map_sum, map_mul, map_intCast]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
    sum_divCos_aux Mβ (Mθ + 1) (fun k l ↦ algebraMap R ℝ (p.coeffN i j k l)) (A i) (B j)

/-- **The value with replaced modes of `divCosθ p`** is that of `p` with the modes
`divCosModes B` in `θ`, for every table and all stored modes. -/
theorem approxEval_divCosθ (p : TrigPoly2 Mβ Mθ R) (A B : Fin 2 → ℕ → ℝ) :
    (divCosθ p).approxEval A B = p.approxEval A (divCosModes B) := by
  rw [approxEval_eq_sum_range, approxEval_eq_sum_range]
  simp only [coeffN_divCosθ, divCosModes, map_sum, map_mul, map_intCast]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
    sum_divCos_aux' Mθ (Mβ + 1) (fun k l ↦ algebraMap R ℝ (p.coeffN i j k l)) (A i) (B j)

end TrigPoly2

end PDE.Analysis
