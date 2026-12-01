/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurent

/-!
# Products of cosine series in exponential coefficients

For cosine series `laurentCos T φ θ = ∑_{i ≤ 2T} φ_i cos ((i - T) θ)`:

* the product of two series, the second with symmetric coefficients, is the series of the
  convolution on the window `2T` (`laurentCos_mul_laurentCos`);
* `2 cos θ` times a series is the series of `gₖ + gₖ₋₂` on the window `T + 1`
  (`two_cos_mul_laurentCos`), and its powers are the iterates (`two_cos_pow_mul_laurentCos`);
* moving the coefficients `e` places up gives the same series on the window `T + e`
  (LeanPDE's `laurentShift` and `laurentCos_widen`).

Symmetry and the parity of the indices are kept by all three (for `laurentShift`, LeanPDE's
`IsLaurentSymm.shift` and `HasLaurentParity.shift`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis Finset

/-- Rows that agree on the window `2T + 1` have the same cosine series. -/
theorem laurentCos_congr {T : ℕ} {φ ψ : ℕ → ℝ} (h : ∀ i < 2 * T + 1, φ i = ψ i) (θ : ℝ) :
    laurentCos T φ θ = laurentCos T ψ θ := by
  unfold laurentCos
  exact sum_congr rfl fun i hi ↦ by rw [h i (mem_range.mp hi)]

/-- A sum over `range N` of the indices `i, …, i + n - 1` is a sum over `range n`. -/
theorem sum_range_ite_shift {M : Type*} [AddCommMonoid M] {i n N : ℕ} (h : i + n ≤ N)
    (f : ℕ → M) :
    ∑ k ∈ range N, (if i ≤ k ∧ k - i < n then f k else 0) = ∑ j ∈ range n, f (i + j) := by
  rw [← sum_filter]
  have hs : (range N).filter (fun k ↦ i ≤ k ∧ k - i < n) = Ico i (i + n) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hs, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- The convolution of two coefficient rows of the window `T`, on the window `2T`. -/
def laurentConv (T : ℕ) (φ ψ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (2 * T + 1), if i ≤ k ∧ k - i < 2 * T + 1 then φ i * ψ (k - i) else 0

/-- `2 cos θ` times a series of the window `T`: `gₖ + gₖ₋₂` on the window `T + 1`. -/
def laurentCosStep (T : ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  (if k < 2 * T + 1 then g k else 0) + (if 2 ≤ k ∧ k - 2 < 2 * T + 1 then g (k - 2) else 0)

/-- The coefficients of `(2 cos θ)^e` times a series of the window `T`. -/
def laurentCosPow (T : ℕ) (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => g
  | e + 1 => laurentCosStep (T + e) (laurentCosPow T g e)

private theorem cos_mul_cos_eq (x y : ℝ) :
    Real.cos x * Real.cos y = (Real.cos (x + y) + Real.cos (x - y)) / 2 := by
  rw [Real.cos_add, Real.cos_sub]
  ring

/-- **The product of two cosine series**, the second with symmetric coefficients. -/
theorem laurentCos_mul_laurentCos {T : ℕ} (φ : ℕ → ℝ) {ψ : ℕ → ℝ} (hψ : IsLaurentSymm T ψ)
    (θ : ℝ) : laurentCos T φ θ * laurentCos T ψ θ = laurentCos (2 * T) (laurentConv T φ ψ) θ := by
  have hrefl : ∀ i : ℕ, ∑ j ∈ range (2 * T + 1), ψ j * Real.cos (((i : ℝ) - j) * θ) =
      ∑ j ∈ range (2 * T + 1), ψ j * Real.cos ((((i + j : ℕ) : ℝ) - (2 * T : ℕ)) * θ) := by
    intro i
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [show 2 * T + 1 - 1 - j = 2 * T - j by omega, hψ j hj, Nat.cast_sub (by omega)]
    push_cast
    ring_nf
  unfold laurentCos laurentConv
  rw [sum_mul_sum]
  have hL : ∀ i ∈ range (2 * T + 1), ∑ j ∈ range (2 * T + 1),
      φ i * Real.cos (((i : ℝ) - T) * θ) * (ψ j * Real.cos (((j : ℝ) - T) * θ)) =
      ∑ j ∈ range (2 * T + 1),
        φ i * (ψ j * Real.cos ((((i + j : ℕ) : ℝ) - (2 * T : ℕ)) * θ)) := by
    intro i _
    have h1 : ∀ j : ℕ, φ i * Real.cos (((i : ℝ) - T) * θ) * (ψ j * Real.cos (((j : ℝ) - T) * θ)) =
        φ i * (ψ j * Real.cos ((((i + j : ℕ) : ℝ) - (2 * T : ℕ)) * θ)) / 2 +
          φ i * (ψ j * Real.cos (((i : ℝ) - j) * θ)) / 2 := by
      intro j
      rw [show φ i * Real.cos (((i : ℝ) - T) * θ) * (ψ j * Real.cos (((j : ℝ) - T) * θ)) =
        φ i * ψ j * (Real.cos (((i : ℝ) - T) * θ) * Real.cos (((j : ℝ) - T) * θ)) by ring,
        cos_mul_cos_eq]
      push_cast
      ring_nf
    rw [sum_congr rfl fun j _ ↦ h1 j, sum_add_distrib, ← sum_div, ← sum_div, ← mul_sum,
      ← mul_sum, hrefl i]
    ring
  rw [sum_congr rfl hL]
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  have h2 := sum_range_ite_shift (i := i) (n := 2 * T + 1) (N := 2 * (2 * T) + 1) (by omega)
    (fun k ↦ φ i * (ψ (k - i) * Real.cos (((k : ℝ) - (2 * T : ℕ)) * θ)))
  simp only [Nat.add_sub_cancel_left] at h2
  rw [← h2]
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- **`2 cos θ` times a cosine series.** -/
theorem two_cos_mul_laurentCos (T : ℕ) (g : ℕ → ℝ) (θ : ℝ) :
    2 * Real.cos θ * laurentCos T g θ = laurentCos (T + 1) (laurentCosStep T g) θ := by
  unfold laurentCos laurentCosStep
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul]
  have h0 := sum_range_ite_shift (i := 0) (n := 2 * T + 1) (N := 2 * (T + 1) + 1) (by omega)
    (fun k ↦ g k * Real.cos (((k : ℝ) - (T + 1 : ℕ)) * θ))
  have h2 := sum_range_ite_shift (i := 2) (n := 2 * T + 1) (N := 2 * (T + 1) + 1) (by omega)
    (fun k ↦ g (k - 2) * Real.cos (((k : ℝ) - (T + 1 : ℕ)) * θ))
  simp only [zero_le, true_and, Nat.sub_zero, zero_add, Nat.add_sub_cancel_left] at h0 h2
  rw [h0, h2, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hc := cos_mul_cos_eq (((i : ℝ) - T) * θ) θ
  rw [show (((i : ℝ) - ((T + 1 : ℕ) : ℝ)) * θ) = ((i : ℝ) - T) * θ - θ by push_cast; ring,
    show ((((2 + i : ℕ) : ℝ) - ((T + 1 : ℕ) : ℝ)) * θ) = ((i : ℝ) - T) * θ + θ by push_cast; ring]
  linear_combination (2 * g i) * hc

/-- **Powers of `2 cos θ` times a cosine series.** -/
theorem two_cos_pow_mul_laurentCos (T : ℕ) (g : ℕ → ℝ) (e : ℕ) (θ : ℝ) :
    (2 * Real.cos θ) ^ e * laurentCos T g θ = laurentCos (T + e) (laurentCosPow T g e) θ := by
  induction e with
  | zero => simp [laurentCosPow]
  | succ e ih =>
    rw [pow_succ, mul_comm ((2 * Real.cos θ) ^ e), mul_assoc, ih, two_cos_mul_laurentCos,
      ← add_assoc]
    rfl

/-! ### Symmetry and parity -/

/-- Convolution of two symmetric Laurent rows is symmetric on the doubled window. -/
theorem isLaurentSymm_laurentConv {T : ℕ} {φ ψ : ℕ → ℝ} (hφ : IsLaurentSymm T φ)
    (hψ : IsLaurentSymm T ψ) : IsLaurentSymm (2 * T) (laurentConv T φ ψ) := by
  intro k hk
  unfold laurentConv
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [show 2 * T + 1 - 1 - i = 2 * T - i by omega]
  by_cases h : i ≤ k ∧ k - i < 2 * T + 1
  · rw [ite_eq_left (show 2 * T - i ≤ 2 * (2 * T) - k ∧ 2 * (2 * T) - k - (2 * T - i) < 2 * T + 1 by
      omega), ite_eq_left h, hφ i hi, show 2 * (2 * T) - k - (2 * T - i) = 2 * T - (k - i) by omega,
      hψ (k - i) h.2]
  · rw [ite_eq_right (show ¬ (2 * T - i ≤ 2 * (2 * T) - k ∧
      2 * (2 * T) - k - (2 * T - i) < 2 * T + 1) by omega), ite_eq_right h]

/-- Multiplication by `2 cos θ` preserves Laurent symmetry on the enlarged window. -/
theorem isLaurentSymm_laurentCosStep {T : ℕ} {g : ℕ → ℝ} (hg : IsLaurentSymm T g) :
    IsLaurentSymm (T + 1) (laurentCosStep T g) := by
  intro k hk
  unfold laurentCosStep
  have hA : (if 2 * (T + 1) - k < 2 * T + 1 then g (2 * (T + 1) - k) else 0) =
      (if 2 ≤ k ∧ k - 2 < 2 * T + 1 then g (k - 2) else 0) := by
    by_cases h : 2 ≤ k
    · rw [ite_eq_left (show 2 * (T + 1) - k < 2 * T + 1 by omega),
        ite_eq_left (show 2 ≤ k ∧ k - 2 < 2 * T + 1 by omega),
        show 2 * (T + 1) - k = 2 * T - (k - 2) by omega, hg (k - 2) (by omega)]
    · rw [ite_eq_right (show ¬ 2 * (T + 1) - k < 2 * T + 1 by omega),
        ite_eq_right (show ¬ (2 ≤ k ∧ k - 2 < 2 * T + 1) by omega)]
  have hB : (if 2 ≤ 2 * (T + 1) - k ∧ 2 * (T + 1) - k - 2 < 2 * T + 1 then
      g (2 * (T + 1) - k - 2) else 0) = (if k < 2 * T + 1 then g k else 0) := by
    by_cases h : k < 2 * T + 1
    · rw [ite_eq_left (show 2 ≤ 2 * (T + 1) - k ∧ 2 * (T + 1) - k - 2 < 2 * T + 1 by omega),
        ite_eq_left h, show 2 * (T + 1) - k - 2 = 2 * T - k by omega, hg k h]
    · rw [ite_eq_right (show ¬ (2 ≤ 2 * (T + 1) - k ∧ 2 * (T + 1) - k - 2 < 2 * T + 1) by omega),
        ite_eq_right h]
  rw [hA, hB, add_comm]

/-- Iterated multiplication by `2 cos θ` preserves Laurent symmetry. -/
theorem isLaurentSymm_laurentCosPow {T : ℕ} {g : ℕ → ℝ} (hg : IsLaurentSymm T g) (e : ℕ) :
    IsLaurentSymm (T + e) (laurentCosPow T g e) := by
  induction e with
  | zero => exact hg
  | succ e ih => exact isLaurentSymm_laurentCosStep ih

/-- Convolution adds the supported slot parities modulo two. -/
theorem hasLaurentParity_laurentConv {T r r' : ℕ} {φ ψ : ℕ → ℝ} (hφ : HasLaurentParity r φ)
    (hψ : HasLaurentParity r' ψ) : HasLaurentParity ((r + r') % 2) (laurentConv T φ ψ) := by
  intro k hk
  obtain ⟨i, _, hne⟩ := exists_ne_zero_of_sum_ne_zero hk
  by_cases h : i ≤ k ∧ k - i < 2 * T + 1
  · rw [ite_eq_left h] at hne
    have h1 := hφ i (left_ne_zero_of_mul hne)
    have h2 := hψ (k - i) (right_ne_zero_of_mul hne)
    omega
  · exact absurd (ite_eq_right h) hne

/-- The cosine step preserves supported slot parity in the shifted Laurent indexing. -/
theorem hasLaurentParity_laurentCosStep {T r : ℕ} {g : ℕ → ℝ} (hr : r < 2)
    (hg : HasLaurentParity r g) : HasLaurentParity r (laurentCosStep T g) := by
  intro k hk
  unfold laurentCosStep at hk
  by_cases h1 : k < 2 * T + 1 ∧ g k ≠ 0
  · exact hg k h1.2
  by_cases h2 : 2 ≤ k ∧ k - 2 < 2 * T + 1 ∧ g (k - 2) ≠ 0
  · have := hg (k - 2) h2.2.2
    omega
  refine absurd ?_ hk
  rw [show (if k < 2 * T + 1 then g k else 0) = 0 by split_ifs <;> tauto,
    show (if 2 ≤ k ∧ k - 2 < 2 * T + 1 then g (k - 2) else 0) = 0 by split_ifs <;> tauto,
    add_zero]

/-- Every iterated cosine step preserves supported slot parity in the shifted indexing. -/
theorem hasLaurentParity_laurentCosPow {T r : ℕ} {g : ℕ → ℝ} (hr : r < 2)
    (hg : HasLaurentParity r g) (e : ℕ) : HasLaurentParity r (laurentCosPow T g e) := by
  induction e with
  | zero => exact hg
  | succ e ih => exact hasLaurentParity_laurentCosStep hr ih

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
