/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Separable
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2CosineQuotient
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.CosineQuotientModes

/-!
# The quotient by the sine of a table of cosines, with replaced modes

## Motivation

A table of cosines in `β` that vanishes at `β = 0` and `β = π` can be divided by `sin β`
(`TrigPoly2.divSinβOfCos`). A field that does not vanish at the origin has such tables: the
difference of its radial factor and its value at the origin. A certificate evaluates the
quotient with stored values of the modes in the place of the exact ones
(`TrigPoly2.approxEval`). Which stored modes does the quotient need?

## The idea

The quotient replaces `cos (kβ)` by `∑_{n < N} c(n, k) sin (nβ)`, with the weights
`cosQuotientWeight` and `N` the degree of the table. So its value with replaced modes is the
value of the table with the modes `divSinOfCosModes N A`, where the same sum is taken over the
stored sine modes. This is an exchange of two finite sums. For an odd frequency `2m + 1` and an
odd degree the nonzero weights sit at the even indices `2s` with `s > m`, and they are `2`.

## Main results

* `TrigPoly2.divSinOfCosModes` (scope: all degrees, all stored modes): the modes after the
  quotient.
* `TrigPoly2.approxEval_divSinβOfCos` (all tables of degree at least one in `β` over a field
  with a map to the reals, all stored modes): the value with replaced modes of the quotient.
* `sum_range_cosQuotientWeight_odd` (all frequencies `2m + 1`, all degrees `2K + 1`, all real
  sequences): the weights of an odd frequency.
* `TrigPoly2.divSinOfCosModes_odd` (all stored modes): the modes after the quotient at an odd
  frequency, for an odd degree.

## Relations

This is the twin of PDEAtlas's `TrigPoly2.divSinModes` and `approxEval_divSinβ`
(`TrigPoly2Separable.lean`) for `TrigPoly2.divSinβOfCos` (`TrigPoly2CosineQuotient.lean`), next
to which the module belongs. The coefficients of the quotient are
`TrigPoly2.coeffN_divSinβOfCos`. The staged `sum_range_two_mul` pairs the indices. The
certificate of the eigenpair residual of Hou, Wang and Yang (arXiv:2509.25116v3, (4.66)) uses
it for the two origin quotients of the first spherical column.

## What stays open

The quotient in the second variable and even frequencies are not treated: nothing uses them.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset

/-- The weight of an even index at an odd frequency is `2` above the frequency and `0`
below. -/
private theorem cosQuotientWeight_even_odd (s m : ℕ) :
    cosQuotientWeight (2 * s) (2 * m + 1) = if m < s then 2 else 0 := by
  simp only [cosQuotientWeight]
  by_cases h : m < s
  · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (by omega)), ite_eq_right h]

/-- The weight of an odd index at an odd frequency vanishes. -/
private theorem cosQuotientWeight_odd_odd (s m : ℕ) :
    cosQuotientWeight (2 * s + 1) (2 * m + 1) = 0 := by
  simp only [cosQuotientWeight]
  exact ite_eq_right fun h ↦ by omega

/-- **The quotient weights of an odd frequency in an odd range**:
`(cos ((2m+1) x) - cos ((2K+1) x)) / sin x = 2 ∑_{m < s ≤ K} sin (2s x)`, for every real
sequence `f` in the place of the sine modes. -/
theorem sum_range_cosQuotientWeight_odd (m K : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ range (2 * K + 1), (cosQuotientWeight n (2 * m + 1) : ℝ) * f n =
      ∑ s ∈ range (K + 1), if m < s then 2 * f (2 * s) else 0 := by
  have h2 : ∀ s, (cosQuotientWeight (2 * s) (2 * m + 1) : ℝ) * f (2 * s) =
      if m < s then 2 * f (2 * s) else 0 := fun s ↦ by
    rw [cosQuotientWeight_even_odd]
    split_ifs <;> simp
  rw [sum_range_succ, sum_range_two_mul, sum_range_succ, h2]
  congr 1
  refine sum_congr rfl fun s _ ↦ ?_
  rw [h2, cosQuotientWeight_odd_odd, Int.cast_zero, zero_mul, add_zero]

namespace TrigPoly2

variable {Mβ Mθ : ℕ} {R : Type} [Field R] [Algebra R ℝ]

/-- The modes after the quotient by the sine of a table of cosines of degree `N`: `cos (kx)`
becomes `∑_{n < N} c(n, k) sin (nx)`; sines are dropped. -/
def divSinOfCosModes (N : ℕ) (A : Fin 2 → ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  fun i k ↦ if i = 0 then ∑ n ∈ range N, (cosQuotientWeight n k : ℝ) * A 1 n else 0

/-- The modes after the quotient at an odd frequency `2m + 1`, for an odd degree `2K + 1`:
twice the stored sine modes of the even frequencies `2s`, `m < s ≤ K`. -/
theorem divSinOfCosModes_odd (K : ℕ) (A : Fin 2 → ℕ → ℝ) (m : ℕ) :
    divSinOfCosModes (2 * K + 1) A 0 (2 * m + 1) =
      ∑ s ∈ range (K + 1), if m < s then 2 * A 1 (2 * s) else 0 := by
  rw [divSinOfCosModes, ite_eq_left rfl]
  exact sum_range_cosQuotientWeight_odd m K (A 1)

/-- The exchange of the two sums of the quotient. -/
private theorem sum_exchange_aux (w : ℕ → ℕ → ℝ) (s₁ s₂ s₃ : Finset ℕ) (P : ℕ → ℕ → ℝ)
    (A B : ℕ → ℝ) :
    ∑ n ∈ s₁, ∑ l ∈ s₃, (∑ k ∈ s₂, w n k * P k l) * A n * B l =
      ∑ k ∈ s₂, ∑ l ∈ s₃, P k l * (∑ n ∈ s₁, w n k * A n) * B l := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun l _ ↦ sum_comm) ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun n _ ↦ by ring

/-- **The value with replaced modes of `divSinβOfCos p`** is that of `p` with the modes
`divSinOfCosModes Mβ A` in `β`, for every table of degree at least one in `β` and all stored
modes. -/
theorem approxEval_divSinβOfCos (p : TrigPoly2 Mβ Mθ R) (hMβ : 1 ≤ Mβ)
    (A B : Fin 2 → ℕ → ℝ) :
    (divSinβOfCos p).approxEval A B = p.approxEval (divSinOfCosModes Mβ A) B := by
  rw [approxEval_eq_sum_range, approxEval_eq_sum_range, Nat.sub_add_cancel hMβ]
  have hL0 : ∀ j : Fin 2, ∑ k ∈ range Mβ, ∑ l ∈ range (Mθ + 1),
      algebraMap R ℝ ((divSinβOfCos p).coeffN 0 j k l) * A 0 k * B j l = 0 := fun j ↦
    sum_eq_zero fun k hk ↦ sum_eq_zero fun l _ ↦ by
      rw [coeffN_divSinβOfCos p 0 j k l (mem_range.mp hk), ite_eq_right (by decide),
        _root_.map_zero, zero_mul, zero_mul]
  have hR1 : ∀ j : Fin 2, ∑ k ∈ range (Mβ + 1), ∑ l ∈ range (Mθ + 1),
      algebraMap R ℝ (p.coeffN 1 j k l) * divSinOfCosModes Mβ A 1 k * B j l = 0 := fun j ↦
    sum_eq_zero fun k _ ↦ sum_eq_zero fun l _ ↦ by
      rw [divSinOfCosModes, ite_eq_right (by decide), mul_zero, zero_mul]
  have hL1 : ∀ j : Fin 2, ∑ k ∈ range Mβ, ∑ l ∈ range (Mθ + 1),
      algebraMap R ℝ ((divSinβOfCos p).coeffN 1 j k l) * A 1 k * B j l =
        ∑ k ∈ range (Mβ + 1), ∑ l ∈ range (Mθ + 1),
          algebraMap R ℝ (p.coeffN 0 j k l) * divSinOfCosModes Mβ A 0 k * B j l := fun j ↦ by
    have e : ∀ n ∈ range Mβ, ∀ l, algebraMap R ℝ ((divSinβOfCos p).coeffN 1 j n l) =
        ∑ k ∈ range (Mβ + 1), (cosQuotientWeight n k : ℝ) *
          algebraMap R ℝ (p.coeffN 0 j k l) := fun n hn l ↦ by
      rw [coeffN_divSinβOfCos p 1 j n l (mem_range.mp hn), ite_eq_left rfl, _root_.map_sum]
      exact sum_congr rfl fun k _ ↦ by rw [_root_.map_mul, map_intCast]
    calc ∑ k ∈ range Mβ, ∑ l ∈ range (Mθ + 1),
          algebraMap R ℝ ((divSinβOfCos p).coeffN 1 j k l) * A 1 k * B j l
        = ∑ n ∈ range Mβ, ∑ l ∈ range (Mθ + 1),
            (∑ k ∈ range (Mβ + 1), (cosQuotientWeight n k : ℝ) *
              algebraMap R ℝ (p.coeffN 0 j k l)) * A 1 n * B j l :=
          sum_congr rfl fun n hn ↦ sum_congr rfl fun l _ ↦ by rw [e n hn l]
      _ = ∑ k ∈ range (Mβ + 1), ∑ l ∈ range (Mθ + 1),
            algebraMap R ℝ (p.coeffN 0 j k l) *
              (∑ n ∈ range Mβ, (cosQuotientWeight n k : ℝ) * A 1 n) * B j l :=
          sum_exchange_aux _ _ _ _ _ _ _
      _ = _ := sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by
          rw [divSinOfCosModes, ite_eq_left rfl]
  conv_lhs => rw [Fin.sum_univ_two]
  conv_rhs => rw [Fin.sum_univ_two]
  simp only [hL0, hL1, hR1, sum_const_zero, zero_add, add_zero]

end TrigPoly2

end PDE.Analysis
