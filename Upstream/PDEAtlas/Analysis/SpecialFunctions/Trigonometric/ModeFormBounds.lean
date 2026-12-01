/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.CosineTableQuotientModes

/-!
# The forms of replaced modes: their change with the modes, and the exact modes

## Motivation

A certificate evaluates the derivative of a cosine, its second derivative, its quotient by
`cos β` and the quotient by `sin β` of a table of cosines with stored modes in the place of the
exact ones (`TrigPoly2.derivModes`, `divCosModes`, `divSinOfCosModes`). How much does each form
change when the modes change, and which function of `β` is the quotient by the cosine at the
exact modes?

## The idea

Each form at a frequency is a finite sum of modes with fixed weights. So two families of modes
within `r` of each other give values within `w r`, where `w` is the sum of the absolute values
of the weights: `k` for the derivative at the frequency `k`, `k²` for the second derivative,
`2l + 1` for the quotient by the cosine at the frequency `2l + 1` (the closed form
`divCosModes_odd`), and `2 (K + 1)` for the quotient by the sine of a table of degree `2K + 1`
(`divSinOfCosModes_odd`). Each form vanishes at the zero family, so the bound with the zero
family bounds the form itself. At the exact modes the quotient by the cosine satisfies the
recurrence of SymLean's `oddCosineQuotient`, `Q_{m+1} = 2 cos ((2m+2)β) - Q_m`.

## Main results

All for every two families of modes, every frequency and every angle (scope: all).

* `abs_sum_range_le_mul`, `sum_range_ite_lt`: a sum of `n` terms bounded by `c`, and a sum of
  the terms after an index.
* `TrigPoly2.abs_derivModes_zero_sub_le`, `TrigPoly2.abs_derivModes_derivModes_zero_sub_le`,
  `TrigPoly2.abs_divCosModes_odd_sub_le`, `TrigPoly2.abs_divSinOfCosModes_odd_sub_le`: the
  change of the four forms at a cosine.
* `TrigPoly2.derivModes_const_zero`, `TrigPoly2.derivModes_derivModes_const_zero`,
  `TrigPoly2.divCosModes_const_zero`, `TrigPoly2.divSinOfCosModes_const_zero`: the forms of
  the zero family.
* `TrigPoly2.oddCosineQuotient_eq_divCosModes`: `oddCosineQuotient m β` is `divCosModes` of
  the exact modes at the frequency `2m + 1`.

## Relations

The forms are PDEAtlas's `TrigPoly2.derivModes` (`TrigPoly2Separable.lean`) and the staged
`TrigPoly2.divCosModes` and `TrigPoly2.divSinOfCosModes`, with their closed forms
`divCosModes_odd` and `divSinOfCosModes_odd`; this module belongs next to them.
`CAS.Analysis.oddCosineQuotient` is SymLean's. The certificate of the eigenpair residual of
Hou, Wang and Yang (arXiv:2509.25116v3, (4.66)) uses the bounds for the ten numbers of the
first spherical column (`EigenResidual.FirstScalars`) and the first sum for the sizes of the
coefficients (`EigenResidual.BetaBounds`).

## What stays open

The forms at a sine, the quotient by the sine of a table of sines (`TrigPoly2.divSinModes`)
and even frequencies of the two quotients are not treated: nothing uses them.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset CAS.Analysis

/-! ### Sums -/

/-- A sum of `n` real terms that are each at most `c` in absolute value is at most `n c` in
absolute value. -/
theorem abs_sum_range_le_mul {f : ℕ → ℝ} {c : ℝ} (n : ℕ) (h : ∀ i, |f i| ≤ c) :
    |∑ i ∈ range n, f i| ≤ n * c :=
  (abs_sum_le_sum_abs _ _).trans <|
    calc ∑ i ∈ range n, |f i| ≤ ∑ _i ∈ range n, c := sum_le_sum fun i _ ↦ h i
      _ = n * c := by rw [sum_const, card_range, nsmul_eq_mul]

/-- A sum over `s ≤ K` of the terms with `m < s` is the sum of the `K - m` terms after `m`, for
every real sequence and `m ≤ K`. -/
theorem sum_range_ite_lt (g : ℕ → ℝ) {m K : ℕ} (hmK : m ≤ K) :
    ∑ s ∈ range (K + 1), (if m < s then g s else 0) = ∑ i ∈ range (K - m), g (m + 1 + i) := by
  induction K, hmK using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, sum_range_zero]
    exact sum_eq_zero fun s hs ↦ ite_eq_right (by have := mem_range.mp hs; omega)
  | succ K hmK ih =>
    rw [sum_range_succ, ih, ite_eq_left (Nat.lt_succ_of_le hmK), Nat.sub_add_comm hmK,
      sum_range_succ, show m + 1 + (K - m) = K + 1 by omega]

namespace TrigPoly2

/-! ### The forms of two families of modes -/

/-- The derivative form at a cosine changes by at most `k r`, if the modes change by at most
`r`: for all families of modes and every frequency `k`. -/
theorem abs_derivModes_zero_sub_le {X Y : Fin 2 → ℕ → ℝ} {r : ℝ}
    (h : ∀ i k, |X i k - Y i k| ≤ r) (k : ℕ) :
    |derivModes X 0 k - derivModes Y 0 k| ≤ (k : ℝ) * r := by
  have e : derivModes X 0 k - derivModes Y 0 k = -((k : ℝ) * (X 1 k - Y 1 k)) := by
    rw [derivModes_zero, derivModes_zero]
    ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_mul_of_nonneg_left (h 1 k) (Nat.cast_nonneg k)

/-- The second derivative form at a cosine changes by at most `k² r`, if the modes change by at
most `r`: for all families of modes and every frequency `k`. -/
theorem abs_derivModes_derivModes_zero_sub_le {X Y : Fin 2 → ℕ → ℝ} {r : ℝ}
    (h : ∀ i k, |X i k - Y i k| ≤ r) (k : ℕ) :
    |derivModes (derivModes X) 0 k - derivModes (derivModes Y) 0 k| ≤ (k : ℝ) ^ 2 * r := by
  have e : derivModes (derivModes X) 0 k - derivModes (derivModes Y) 0 k =
      -((k : ℝ) ^ 2 * (X 0 k - Y 0 k)) := by
    rw [derivModes_zero, derivModes_zero, derivModes_one, derivModes_one]
    ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_left (h 0 k) (by positivity)

/-- The quotient by the cosine at an odd frequency `2l+1` changes by at most `(2l+1) r`, if the
modes change by at most `r`: for all families of modes. -/
theorem abs_divCosModes_odd_sub_le {X Y : Fin 2 → ℕ → ℝ} {r : ℝ}
    (h : ∀ i k, |X i k - Y i k| ≤ r) (l : ℕ) :
    |divCosModes X 0 (2 * l + 1) - divCosModes Y 0 (2 * l + 1)| ≤ ((2 * l + 1 : ℕ) : ℝ) * r := by
  have e : divCosModes X 0 (2 * l + 1) - divCosModes Y 0 (2 * l + 1) =
      (-1) ^ l * (X 0 0 - Y 0 0) +
        ∑ s ∈ range l, 2 * (-1) ^ (l - 1 - s) * (X 0 (2 * s + 2) - Y 0 (2 * s + 2)) := by
    rw [divCosModes_odd, divCosModes_odd]
    simp only [mul_sub, sum_sub_distrib]
    ring
  have h0 : |(-1 : ℝ) ^ l * (X 0 0 - Y 0 0)| ≤ r := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact h 0 0
  have hs := abs_sum_range_le_mul
    (f := fun s ↦ 2 * (-1 : ℝ) ^ (l - 1 - s) * (X 0 (2 * s + 2) - Y 0 (2 * s + 2)))
    (c := 2 * r) l fun s ↦ by
      rw [abs_mul, abs_mul, abs_two, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left (h 0 (2 * s + 2)) (by norm_num)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  push_cast
  linarith

/-- The quotient by the sine of a table of cosines of degree `2K+1`, at an odd frequency
`2m+1`, changes by at most `2 (K+1) r`, if the modes change by at most `r`: for all families of
modes. -/
theorem abs_divSinOfCosModes_odd_sub_le {X Y : Fin 2 → ℕ → ℝ} {r : ℝ}
    (h : ∀ i k, |X i k - Y i k| ≤ r) (K m : ℕ) :
    |divSinOfCosModes (2 * K + 1) X 0 (2 * m + 1) -
        divSinOfCosModes (2 * K + 1) Y 0 (2 * m + 1)| ≤ ((K + 1 : ℕ) : ℝ) * 2 * r := by
  have e : divSinOfCosModes (2 * K + 1) X 0 (2 * m + 1) -
      divSinOfCosModes (2 * K + 1) Y 0 (2 * m + 1) =
        ∑ s ∈ range (K + 1), if m < s then 2 * (X 1 (2 * s) - Y 1 (2 * s)) else 0 := by
    rw [divSinOfCosModes_odd, divSinOfCosModes_odd, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> ring
  rw [e]
  refine (abs_sum_range_le_mul (c := 2 * r) (K + 1) fun s ↦ ?_).trans_eq
    (mul_assoc _ _ _).symm
  split_ifs
  · rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (h 1 (2 * s)) (by norm_num)
  · rw [abs_zero]
    have h0 := (abs_nonneg _).trans (h 0 0)
    linarith

/-- The derivative form of the zero family of modes is zero. -/
theorem derivModes_const_zero (i : Fin 2) (k : ℕ) :
    derivModes (fun _ _ ↦ (0 : ℝ)) i k = 0 := by
  simp [derivModes]

/-- The second derivative form of the zero family of modes is zero at a cosine. -/
theorem derivModes_derivModes_const_zero (k : ℕ) :
    derivModes (derivModes (fun _ _ ↦ (0 : ℝ))) 0 k = 0 := by
  rw [derivModes_zero, derivModes_const_zero, mul_zero]

/-- The quotient by the cosine of the zero family of modes is zero. -/
theorem divCosModes_const_zero (i : Fin 2) (k : ℕ) :
    divCosModes (fun _ _ ↦ (0 : ℝ)) i k = 0 := by
  simp [divCosModes]

/-- The quotient by the sine of the zero family of modes is zero, for every degree. -/
theorem divSinOfCosModes_const_zero (N : ℕ) (i : Fin 2) (k : ℕ) :
    divSinOfCosModes N (fun _ _ ↦ (0 : ℝ)) i k = 0 := by
  simp [divSinOfCosModes]

/-! ### The quotient by the cosine at the exact modes -/

/-- **The quotient of a mode by `cos β` is the stored form at the exact modes.** For every `m`
and `β`, SymLean's `oddCosineQuotient m β` is `divCosModes` of the exact modes at the frequency
`2m+1`, which is `(-1)^m + 2 ∑_{s < m} (-1)^(m-1-s) cos ((2s+2)β)`. By induction on `m` along
the recurrence `Q_{m+1} = 2 cos ((2m+2)β) - Q_m`. -/
theorem oddCosineQuotient_eq_divCosModes (m : ℕ) (β : ℝ) :
    oddCosineQuotient m β = divCosModes (trigModes β) 0 (2 * m + 1) := by
  induction m with
  | zero =>
    have h00 : trigModes β 0 0 = 1 := by
      change Real.cos (((0 : ℕ) : ℝ) * β) = 1
      rw [Nat.cast_zero, zero_mul, Real.cos_zero]
    rw [divCosModes_odd, sum_range_zero, pow_zero, one_mul, add_zero, h00]
    rfl
  | succ m ih =>
    have hT : trigModes β 0 (2 * m + 2) = Real.cos (2 * ((m + 1 : ℕ) : ℝ) * β) := by
      have hk : ((2 * m + 2 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      change Real.cos (((2 * m + 2 : ℕ) : ℝ) * β) = Real.cos (2 * ((m + 1 : ℕ) : ℝ) * β)
      rw [hk]
    have hsum : ∑ s ∈ range m, 2 * (-1 : ℝ) ^ (m + 1 - 1 - s) * trigModes β 0 (2 * s + 2) =
        -∑ s ∈ range m, 2 * (-1 : ℝ) ^ (m - 1 - s) * trigModes β 0 (2 * s + 2) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun s hs ↦ ?_
      have hs' := mem_range.mp hs
      rw [show m + 1 - 1 - s = m - 1 - s + 1 by omega, pow_succ]
      ring
    rw [divCosModes_odd] at ih
    rw [show oddCosineQuotient (m + 1) β =
        2 * Real.cos (2 * ((m + 1 : ℕ) : ℝ) * β) - oddCosineQuotient m β from rfl, ih,
      divCosModes_odd, sum_range_succ, hsum, show m + 1 - 1 - m = 0 by omega, pow_zero,
      pow_succ, hT]
    ring

end TrigPoly2

end PDE.Analysis
