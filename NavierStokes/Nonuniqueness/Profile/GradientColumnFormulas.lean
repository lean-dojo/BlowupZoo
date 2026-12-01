/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientCoefficients
public import NavierStokes.Nonuniqueness.Profile.GradientConversion
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2BlockMoments

/-!
# The gradient tables as column formulas

A sine series `f` in `β` with odd frequencies enters the gradient tables through
`cos² β (cos β ∂_β - sin β)` and `cos² β / sin β`. At even frequencies `2i` their coefficients are
`suffixDiffForm σ i / 4` and `suffixQuotForm σ i / 2` for the suffix sums
`σ n = ∑_{m ≥ n} f (2m + 1)` (`oddSuffix`), and they vanish at odd frequencies
(`cosShift_cosShift_diffShift_two_mul`, `cosShift_cosShift_quotShift_two_mul`). The coefficients
of the nine gradient entries are such operations on the coefficients of the velocity tables
(`gradient_zero_zero_coeffN`, …, `gradient_two_two_coeffN`, completing the three entries of
`GradientCoefficients`), and the radial and polar tables have the coefficient arrays
`radialArray` and `polarArray` (`radialTable_coeffN`, `polarTable_coeffN`). In the angle, the
quotient by `sin θ` followed by the product with `cos θ` sends `sin ((2l + 1) θ)` to the weights
`swirlWeight u l` at `cos ((2u + 1) θ)` (`cosShift_quotShift_swirl`) and `sin (2jθ)` to the
weights `[1 ≤ u ≤ j] + [u < j]` at `cos (2uθ)` (`cosShift_quotShift_polar`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset NavierStokes.SpectralProfile

/-! ### Sine series with odd frequencies -/

section OddSeries

variable {f : ℕ → ℚ} (hf : ∀ m, f (2 * m) = 0)
include hf

/-- For an odd-frequency sequence (all even entries zero), the radial derivative shift vanishes at
every odd output frequency. -/
theorem diffShift_two_mul_add_one (n : ℕ) : diffShift f (2 * n + 1) = 0 := by
  have h1 : f (2 * n + 1 + 1) = 0 := by rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring]; exact hf _
  have h2 : f (2 * n + 1 - 1) = 0 := by rw [show 2 * n + 1 - 1 = 2 * n by omega]; exact hf _
  have h0 : f 0 = 0 := hf 0
  simp only [diffShift, cosShift, sinShift, h1, h2, h0]
  split_ifs <;> simp

omit hf in
/-- The radial derivative coefficient shift is zero at frequency zero for any rational sequence;
no parity or support hypothesis is needed. -/
theorem diffShift_zero : diffShift f 0 = 0 := by
  simp [diffShift, cosShift, sinShift]

omit hf in
/-- At positive even frequency `2*(n+1)`, the radial derivative shift is `(n+1) * (f (2*n+3) + f
(2*n+1))`, with no parity hypothesis. -/
theorem diffShift_two_mul_succ (n : ℕ) :
    diffShift f (2 * (n + 1)) = (n + 1) * (f (2 * n + 3) + f (2 * n + 1)) := by
  have e1 : 2 * (n + 1) + 1 = 2 * n + 3 := by ring
  have e2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  simp only [diffShift, cosShift, sinShift, e1, e2, ite_eq_left (by omega : 1 ≤ 2 * (n + 1)),
    ite_eq_right (by omega : 2 * (n + 1) ≠ 1)]
  push_cast
  ring

/-- For an odd-frequency input, one cosine shift of the radial derivative shift vanishes at every
even frequency. -/
theorem cosShift_diffShift_two_mul (n : ℕ) : cosShift 1 (diffShift f) (2 * n) = 0 := by
  have h1 := diffShift_two_mul_add_one hf n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cosShift, diffShift_two_mul_add_one hf 0]
  · have h2 : diffShift f (2 * n - 1) = 0 := by
      rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega]; exact diffShift_two_mul_add_one hf _
    simp only [cosShift, h1, h2, ite_eq_right (by omega : 2 * n ≠ 1)]
    simp

omit hf in
/-- At odd output frequency, one cosine shift averages the derivative coefficients at the adjacent
even frequencies, including the lower boundary `n = 0`. -/
theorem cosShift_diffShift_two_mul_add_one (n : ℕ) :
    cosShift 1 (diffShift f) (2 * n + 1) =
      (diffShift f (2 * n + 2) + diffShift f (2 * n)) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cosShift, diffShift_zero]
  · simp only [cosShift, ite_eq_left (by omega : 1 ≤ 2 * n + 1),
      ite_eq_right (by omega : 2 * n + 1 ≠ 1),
      show 2 * n + 1 + 1 = 2 * n + 2 by ring, show 2 * n + 1 - 1 = 2 * n by omega]
    ring

omit hf in
/-- The cosine shift averages the adjacent coefficients; the lower term is omitted at zero and the
input zero mode receives the correction `σ * f 0` exactly at `K = 1`. -/
theorem cosShift_apply (σ : ℚ) (g : ℕ → ℚ) (K : ℕ) :
    cosShift σ g K = (g (K + 1) + (if 1 ≤ K then g (K - 1) else 0) +
      (if K = 1 then σ * g 0 else 0)) / 2 := rfl

/-- For an odd-frequency input, two cosine shifts of the radial derivative shift vanish at every
odd output frequency. -/
theorem cosShift_cosShift_diffShift_two_mul_add_one (n : ℕ) :
    cosShift 1 (cosShift 1 (diffShift f)) (2 * n + 1) = 0 := by
  have h1 : cosShift 1 (diffShift f) (2 * n + 1 + 1) = 0 := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring]; exact cosShift_diffShift_two_mul hf _
  have h2 : cosShift 1 (diffShift f) (2 * n + 1 - 1) = 0 := by
    rw [show 2 * n + 1 - 1 = 2 * n by omega]; exact cosShift_diffShift_two_mul hf _
  have h0 : cosShift 1 (diffShift f) 0 = 0 := cosShift_diffShift_two_mul hf 0
  rw [cosShift_apply, h1, h2, h0]
  simp

/-- `∑_{n ≤ m < N} f (2m + 1)`. -/
def oddSuffix (N : ℕ) (f : ℕ → ℚ) (n : ℕ) : ℚ := ∑ m ∈ Ico n N, f (2 * m + 1)

omit hf in
/-- If odd coefficients vanish from index `N` onward, the suffix beginning at `n` splits into `f
(2*n+1)` and the suffix beginning at `n+1`, even when `n ≥ N`. -/
theorem oddSuffix_eq_add {N : ℕ} (hN : ∀ m, N ≤ m → f (2 * m + 1) = 0) (n : ℕ) :
    oddSuffix N f n = f (2 * n + 1) + oddSuffix N f (n + 1) := by
  unfold oddSuffix
  rcases lt_or_ge n N with h | h
  · rw [Finset.sum_eq_sum_Ico_succ_bot h]
  · rw [hN n h, Ico_eq_empty_of_le h, Ico_eq_empty_of_le (by omega)]
    simp

omit hf in
/-- For a sequence whose odd coefficients vanish from index `N` onward, two cosine shifts of its
radial derivative equal `suffixDiffForm` of the odd suffixes divided by four at even frequency
`2*i`. No hypothesis on the even input coefficients is needed. -/
theorem cosShift_cosShift_diffShift_two_mul {N : ℕ} (hN : ∀ m, N ≤ m → f (2 * m + 1) = 0)
    (i : ℕ) :
    cosShift 1 (cosShift 1 (diffShift f)) (2 * i) = suffixDiffForm (oddSuffix N f) i / 4 := by
  have hx : ∀ m, f (2 * m + 1) = oddSuffix N f m - oddSuffix N f (m + 1) := fun m ↦ by
    rw [oddSuffix_eq_add hN m]; ring
  have hd : ∀ n, diffShift f (2 * n) = n * (oddSuffix N f (n - 1) - oddSuffix N f (n + 1)) := by
    intro n
    rcases n with _ | n
    · simp [diffShift_zero]
    · rw [diffShift_two_mul_succ, show 2 * n + 3 = 2 * (n + 1) + 1 by ring, hx, hx]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  rw [cosShift_apply]
  rcases i with _ | i
  · rw [ite_eq_right (by omega : ¬ 1 ≤ 2 * 0), ite_eq_right (by omega : 2 * 0 ≠ 1),
      show 2 * 0 + 1 = 2 * 0 + 1 from rfl, cosShift_diffShift_two_mul_add_one,
      show 2 * 0 + 2 = 2 * 1 by rfl, hd, hd, suffixDiffForm]
    simp
    ring
  · rw [ite_eq_left (by omega : 1 ≤ 2 * (i + 1)), ite_eq_right (by omega : 2 * (i + 1) ≠ 1),
      show 2 * (i + 1) - 1 = 2 * i + 1 by omega, cosShift_diffShift_two_mul_add_one,
      cosShift_diffShift_two_mul_add_one, show 2 * (i + 1) + 2 = 2 * (i + 2) by ring,
      show 2 * i + 2 = 2 * (i + 1) by ring, hd, hd, hd, suffixDiffForm]
    rcases i with _ | i
    · simp
      ring
    · simp only [Nat.add_sub_cancel, show i + 1 + 1 - 2 = i by omega,
        show i + 1 + 2 - 1 = i + 2 by omega]
      push_cast
      ring

omit hf in
private theorem sum_range_two_mul (g : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ range (2 * n), g k = ∑ m ∈ range n, (g (2 * m) + g (2 * m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- For an odd-frequency input supported below `N`, division by sine has even coefficient equal to
its odd suffix, with weight one at zero and two elsewhere. The truncation bound `2*N ≤ N' + 1`
retains every contributing input mode. -/
theorem quotShift_two_mul {N N' : ℕ} (hN : ∀ m, N ≤ m → f (2 * m + 1) = 0)
    (hN' : 2 * N ≤ N' + 1) (i : ℕ) :
    quotShift N' f (2 * i) = (if i = 0 then 1 else 2) * oddSuffix N f i := by
  have hzero : ∀ k, 2 * N ≤ k → f k = 0 := fun k hk ↦ by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul]; exact hf m
    · exact hN m (by omega)
  unfold quotShift
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 * N ≤ N' + 1),
    sum_eq_zero (s := Ico (2 * N) (N' + 1)) fun k hk ↦ by rw [hzero k (mem_Ico.mp hk).1, mul_zero],
    add_zero, sum_range_two_mul, oddSuffix, mul_sum]
  rw [← Finset.sum_range_add_sum_Ico _ (show min i N ≤ N by omega)]
  have hlow : ∑ m ∈ range (min i N), ((trigQuotientWeight (2 * i) (2 * m) : ℚ) * f (2 * m) +
      (trigQuotientWeight (2 * i) (2 * m + 1) : ℚ) * f (2 * m + 1)) = 0 := by
    refine sum_eq_zero fun m hm ↦ ?_
    have hm' := mem_range.mp hm
    rw [hf m, mul_zero, zero_add, trigQuotientWeight, ite_eq_right (by omega)]
    simp
  rw [hlow, zero_add]
  rcases le_total i N with h | h
  · rw [min_eq_left h]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm' := mem_Ico.mp hm
    rw [hf m, mul_zero, zero_add, trigQuotientWeight,
      ite_eq_left (show 2 * i < 2 * m + 1 ∧ (2 * m + 1 - 2 * i) % 2 = 1 by omega)]
    by_cases h0 : i = 0
    · simp [h0]
    · simp [h0]
  · rw [min_eq_right h, Ico_self, Ico_eq_empty_of_le h]
    simp

/-- Division by sine of an odd-frequency sequence has zero odd coefficients, independently of the
finite truncation length. -/
theorem quotShift_two_mul_add_one {N' : ℕ} (i : ℕ) : quotShift N' f (2 * i + 1) = 0 := by
  unfold quotShift
  refine sum_eq_zero fun k _ ↦ ?_
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, hf m, mul_zero]
  · rw [trigQuotientWeight, ite_eq_right (by omega)]
    simp

/-- For an odd-frequency input, one cosine shift after division by sine has zero even
coefficients. -/
theorem cosShift_quotShift_two_mul {N' : ℕ} (n : ℕ) : cosShift 1 (quotShift N' f) (2 * n) = 0 := by
  have h1 := quotShift_two_mul_add_one hf (N' := N') n
  rw [cosShift_apply, h1, ite_eq_right (by omega : 2 * n ≠ 1)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, quotShift_two_mul_add_one hf]
    simp

/-- For a finitely supported odd-frequency input, one cosine shift after division by sine adds the
adjacent odd suffixes. The bound on `N'` retains the full input support. -/
theorem cosShift_quotShift_two_mul_add_one {N N' : ℕ} (hN : ∀ m, N ≤ m → f (2 * m + 1) = 0)
    (hN' : 2 * N ≤ N' + 1) (n : ℕ) :
    cosShift 1 (quotShift N' f) (2 * n + 1) = oddSuffix N f n + oddSuffix N f (n + 1) := by
  rw [cosShift_apply, ite_eq_left (by omega : 1 ≤ 2 * n + 1),
    show 2 * n + 1 + 1 = 2 * (n + 1) by ring, show 2 * n + 1 - 1 = 2 * n by omega,
    quotShift_two_mul hf hN hN', quotShift_two_mul hf hN hN', ite_eq_right (by omega : n + 1 ≠ 0)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [quotShift_two_mul hf hN hN' 0]
    ring
  · rw [ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : 2 * n + 1 ≠ 1)]
    ring

/-- For a finitely supported odd-frequency input and a truncation covering its support, two cosine
shifts after division by sine give `suffixQuotForm` of the odd suffixes divided by two at
frequency `2*i`, including the separate zero-frequency rule. -/
theorem cosShift_cosShift_quotShift_two_mul {N N' : ℕ}
    (hN : ∀ m, N ≤ m → f (2 * m + 1) = 0) (hN' : 2 * N ≤ N' + 1) (i : ℕ) :
    cosShift 1 (cosShift 1 (quotShift N' f)) (2 * i) = suffixQuotForm (oddSuffix N f) i / 2 := by
  rw [cosShift_apply, ite_eq_right (by omega : 2 * i ≠ 1),
    cosShift_quotShift_two_mul_add_one hf hN hN', suffixQuotForm]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [ite_eq_left (by omega : 1 ≤ 2 * i), show 2 * i - 1 = 2 * (i - 1) + 1 by omega,
      cosShift_quotShift_two_mul_add_one hf hN hN', ite_eq_right (by omega : i ≠ 0),
      show i - 1 + 1 = i by omega]
    ring

/-- For an odd-frequency input, two cosine shifts after division by sine have zero odd output
coefficients. -/
theorem cosShift_cosShift_quotShift_two_mul_add_one {N' : ℕ} (i : ℕ) :
    cosShift 1 (cosShift 1 (quotShift N' f)) (2 * i + 1) = 0 := by
  rw [cosShift_apply, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, cosShift_quotShift_two_mul hf,
    show 2 * i + 1 - 1 = 2 * i by omega, cosShift_quotShift_two_mul hf]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [cosShift_quotShift_two_mul hf (N' := N') 0]
  · rw [ite_eq_right (by omega : 2 * i + 1 ≠ 1)]
    simp

end OddSeries

/-! ### Coefficients of the gradient entries -/

variable {Mβ Mθ Nβ Nθ : ℕ}

/-- The truncated division-by-sine coefficient operator is additive over rational sequences at
each output frequency. -/
theorem quotShift_add (N : ℕ) (f g : ℕ → ℚ) (n : ℕ) :
    quotShift N (fun k ↦ f k + g k) n = quotShift N f n + quotShift N g n := by
  simp only [quotShift, mul_add, sum_add_distrib]

/-- Under the hypotheses that `U 0` has only the sine–cosine block, the gradient entry has only
block `(0,0)`. Its coefficients are `1/s` times `cosShift 1` twice after the radial derivative
shift. The resize hypotheses retain the displayed frequencies; rational division also covers
`s = 0`. -/
theorem gradient_zero_zero_coeffN (s : ℚ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℚ)
    (h₁ : 1 + (1 + (1 + Mβ)) ≤ Nβ) (h₂ : Mθ ≤ Nθ) (hc : ∀ J k t, (U 0).coeffN 0 J k t = 0)
    (hs : ∀ k t, (U 0).coeffN 1 1 k t = 0) (I J : Fin 2) (K t : ℕ) :
    (gradient s U 0 0 : TrigPoly2 Nβ Nθ ℚ).coeffN I J K t =
      if I = 0 ∧ J = 0 then
        1 / s * cosShift 1 (cosShift 1 (diffShift fun k ↦ (U 0).coeffN 1 0 k t)) K
      else 0 := by
  simp only [gradient, Matrix.cons_val_zero, coeffN_smul]
  rw [coeffN_resize (by omega) (by omega)]
  simp only [coeffN_cosβ_mul_eq, coeffN_sub, coeffN_dβ]
  fin_cases I <;> fin_cases J
  · simp only [coeffN_sinβ_mul_zero, Fin.zero_eta, Fin.isValue, ↓reduceIte, and_self]
    rfl
  · simp [coeffN_sinβ_mul_zero, hs, sinShift]
  · simp [coeffN_sinβ_mul_one _ _ _ _ (fun k ↦ hc _ k _), hc]
  · simp [coeffN_sinβ_mul_one _ _ _ _ (fun k ↦ hc _ k _), hc]

/-- Under the hypotheses that `U 1` has only the sine–sine block, the gradient entry has only
block `(0,1)`. Its coefficients are `1/s` times `cosShift 1` twice after the radial derivative
shift. The resize hypotheses retain the displayed frequencies; rational division also covers
`s = 0`. -/
theorem gradient_one_zero_coeffN (s : ℚ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℚ)
    (h₁ : 1 + (1 + (1 + Mβ)) ≤ Nβ) (h₂ : Mθ ≤ Nθ) (hc : ∀ J k t, (U 1).coeffN 0 J k t = 0)
    (hs : ∀ k t, (U 1).coeffN 1 0 k t = 0) (I J : Fin 2) (K t : ℕ) :
    (gradient s U 1 0 : TrigPoly2 Nβ Nθ ℚ).coeffN I J K t =
      if I = 0 ∧ J = 1 then
        1 / s * cosShift 1 (cosShift 1 (diffShift fun k ↦ (U 1).coeffN 1 1 k t)) K
      else 0 := by
  simp only [gradient, Matrix.cons_val_one, Matrix.cons_val_zero, coeffN_smul]
  rw [coeffN_resize (by omega) (by omega)]
  simp only [coeffN_cosβ_mul_eq, coeffN_sub, coeffN_dβ]
  fin_cases I <;> fin_cases J
  · simp [coeffN_sinβ_mul_zero, hs, sinShift]
  · simp only [coeffN_sinβ_mul_zero, Fin.zero_eta, Fin.isValue, Fin.mk_one, ↓reduceIte, and_self]
    rfl
  · simp [coeffN_sinβ_mul_one _ _ _ _ (fun k ↦ hc _ k _), hc]
  · simp [coeffN_sinβ_mul_one _ _ _ _ (fun k ↦ hc _ k _), hc]

/-- Under the hypotheses that `(U 0)₁₁ = 0` and `(U 1)₁₀ = 0`, the gradient entry has only block
`(0,1)`. Its coefficients are `1/s` times two cosine shifts after division by `sin β`, applied
to `-t * (U 0)₁₀ - (U 1)₁₁`. The resize hypotheses retain the displayed frequencies; rational
division also covers `s = 0`. -/
theorem gradient_zero_one_coeffN (s : ℚ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℚ)
    (h₁ : 1 + (1 + (Mβ - 1)) ≤ Nβ) (h₂ : Mθ ≤ Nθ) (h0 : ∀ k t, (U 0).coeffN 1 1 k t = 0)
    (h1 : ∀ k t, (U 1).coeffN 1 0 k t = 0) (I J : Fin 2) (K t : ℕ) :
    (gradient s U 0 1 : TrigPoly2 Nβ Nθ ℚ).coeffN I J K t =
      if I = 0 ∧ J = 1 then
        1 / s * cosShift 1 (cosShift 1 (quotShift Mβ fun k ↦
          -(t : ℚ) * (U 0).coeffN 1 0 k t - (U 1).coeffN 1 1 k t)) K
      else 0 := by
  simp only [gradient, Matrix.cons_val_zero, Matrix.cons_val_one, coeffN_smul]
  rw [coeffN_resize (by omega) (by omega)]
  simp only [coeffN_cosβ_mul_eq, coeffN_sub, coeffN_dθ, coeffN_divSinβ]
  fin_cases I <;> fin_cases J
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, h0, h1, mul_zero, sum_const_zero,
      sub_zero, cosShift_zero, mul_zero]
    rw [ite_eq_right (by decide)]
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, ↓reduceIte, and_self]
    congr 3
    funext n
    congr 1
    funext k
    rw [ite_eq_right (show ¬ ((1 : Fin 2) = 0) by decide)]
    simp only [quotShift, mul_sub, sum_sub_distrib]
    congr 1
    rw [mul_neg, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  · simp
  · simp

/-- Under the hypotheses that `(U 0)₁₁ = 0` and `(U 1)₁₀ = 0`, the gradient entry has only block
`(0,0)`. Its coefficients are `1/s` times two cosine shifts after division by `sin β`, applied
to `t * (U 1)₁₁ + (U 0)₁₀`. The resize hypotheses retain the displayed frequencies; rational
division also covers `s = 0`. -/
theorem gradient_one_one_coeffN (s : ℚ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℚ)
    (h₁ : 1 + (1 + (Mβ - 1)) ≤ Nβ) (h₂ : Mθ ≤ Nθ) (h0 : ∀ k t, (U 0).coeffN 1 1 k t = 0)
    (h1 : ∀ k t, (U 1).coeffN 1 0 k t = 0) (I J : Fin 2) (K t : ℕ) :
    (gradient s U 1 1 : TrigPoly2 Nβ Nθ ℚ).coeffN I J K t =
      if I = 0 ∧ J = 0 then
        1 / s * cosShift 1 (cosShift 1 (quotShift Mβ fun k ↦
          (t : ℚ) * (U 1).coeffN 1 1 k t + (U 0).coeffN 1 0 k t)) K
      else 0 := by
  simp only [gradient, Matrix.cons_val_one, Matrix.cons_val_zero, coeffN_smul]
  rw [coeffN_resize (by omega) (by omega)]
  simp only [coeffN_cosβ_mul_eq, coeffN_add, coeffN_dθ, coeffN_divSinβ]
  fin_cases I <;> fin_cases J
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, and_self]
    congr 3
    funext n
    congr 1
    funext k
    simp only [quotShift, mul_add, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun k _ ↦ by ring
  · simp [h0, h1]
  · simp
  · simp

/-- Multiplication by `cos θ` acts on the angular coefficient sequence by `cosShift`, with
zero-mode correction `+1` in the cosine block and `-1` in the sine block. -/
theorem coeffN_cosθ_mul_eq (p : TrigPoly2 Mβ Mθ ℚ) (I J : Fin 2) (K L : ℕ) :
    ((cosθ : TrigPoly2 0 1 ℚ).mul p).coeffN I J K L =
      cosShift (if J = 0 then 1 else -1) (fun l ↦ p.coeffN I J K l) L := by
  rw [coeffN_cosθ_mul, cosShift]

/-- The cosine multiplication shift is additive over rational coefficient sequences, including its
zero-mode correction. -/
theorem cosShift_add (σ : ℚ) (f g : ℕ → ℚ) (K : ℕ) :
    cosShift σ (fun k ↦ f k + g k) K = cosShift σ f K + cosShift σ g K := by
  unfold cosShift
  split_ifs <;> ring

/-- The cosine multiplication shift commutes with every finite sum of rational coefficient
sequences. -/
theorem cosShift_sum {ι : Type*} (σ : ℚ) (s : Finset ι) (g : ι → ℕ → ℚ) (K : ℕ) :
    cosShift σ (fun k ↦ ∑ x ∈ s, g x k) K = ∑ x ∈ s, cosShift σ (g x) K := by
  unfold cosShift
  split_ifs <;> simp only [add_zero, ← sum_div, sum_add_distrib, mul_sum]

/-- `cosShift` of a quotient by `sin β` in the second variable commutes with the quotient. -/
private theorem cosShift_quot_comm (N Nl : ℕ) (g : ℕ → ℕ → ℚ) (t n : ℕ) :
    cosShift 1 (fun u ↦ ∑ l ∈ range (Nl + 1), (trigQuotientWeight u l : ℚ) *
        ∑ k ∈ range (N + 1), (trigQuotientWeight n k : ℚ) * g k l) t =
      quotShift N (fun k ↦ cosShift 1 (fun u ↦ ∑ l ∈ range (Nl + 1),
        (trigQuotientWeight u l : ℚ) * g k l) t) n := by
  have h : (fun u ↦ ∑ l ∈ range (Nl + 1), (trigQuotientWeight u l : ℚ) *
      ∑ k ∈ range (N + 1), (trigQuotientWeight n k : ℚ) * g k l) =
      fun u ↦ ∑ k ∈ range (N + 1), (trigQuotientWeight n k : ℚ) *
        ∑ l ∈ range (Nl + 1), (trigQuotientWeight u l : ℚ) * g k l := by
    funext u
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring
  rw [h, cosShift_sum, quotShift]
  exact sum_congr rfl fun k _ ↦ cosShift_smul _ _ _ _

/-- Under the hypotheses that `U` is arbitrary, the gradient entry has only block `(0,0)`. Its
coefficients are negative `1/s` times two cosine shifts after division by `sin β`, with the
angular `cos θ / sin θ` coefficient transform of `(U 2)₁₁`. The resize hypotheses retain the
displayed frequencies; rational division also covers `s = 0`. -/
theorem gradient_one_two_coeffN (s : ℚ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℚ)
    (h₁ : 1 + (1 + (0 + (Mβ - 1))) ≤ Nβ) (h₂ : 0 + (0 + (1 + (Mθ - 1))) ≤ Nθ)
    (I J : Fin 2) (K t : ℕ) :
    (gradient s U 1 2 : TrigPoly2 Nβ Nθ ℚ).coeffN I J K t =
      if I = 0 ∧ J = 0 then
        -(1 / s) * cosShift 1 (cosShift 1 (quotShift Mβ fun k ↦ cosShift 1 (fun u ↦
          ∑ l ∈ range (Mθ + 1), (trigQuotientWeight u l : ℚ) * (U 2).coeffN 1 1 k l) t)) K
      else 0 := by
  simp only [gradient, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, coeffN_smul]
  rw [coeffN_resize (by omega) (by omega)]
  simp only [coeffN_cosβ_mul_eq, coeffN_cosθ_mul_eq, swirlDivSinβθ, coeffN_divSinθ,
    coeffN_divSinβ]
  fin_cases I <;> fin_cases J
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, and_self]
    congr 3
    funext n
    congr 1
    funext k
    exact cosShift_quot_comm _ _ _ _ _
  · simp
  · simp
  · simp

/-- Under the hypotheses that the sine–sine block of `U 0` vanishes, the gradient entry has only
block `(0,0)`. Its coefficients are `1/s` times two cosine shifts after division by `sin β`,
applied to `(U 0)₁₀` plus the angular `cos θ / sin θ` transform of `(U 1)₁₁`. The resize
hypotheses retain the displayed frequencies; rational division also covers `s = 0`. -/
theorem gradient_two_two_coeffN (s : ℚ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℚ)
    (h₁ : 1 + (1 + (0 + (Mβ - 1))) ≤ Nβ) (h₂ : 0 + (0 + (1 + (Mθ - 1))) ≤ Nθ)
    (h₃ : 1 + (1 + (Mβ - 1)) ≤ Nβ) (h₄ : Mθ ≤ Nθ) (h0 : ∀ k t, (U 0).coeffN 1 1 k t = 0)
    (I J : Fin 2) (K t : ℕ) :
    (gradient s U 2 2 : TrigPoly2 Nβ Nθ ℚ).coeffN I J K t =
      if I = 0 ∧ J = 0 then
        1 / s * cosShift 1 (cosShift 1 (quotShift Mβ fun k ↦ (U 0).coeffN 1 0 k t +
          cosShift 1 (fun u ↦ ∑ l ∈ range (Mθ + 1), (trigQuotientWeight u l : ℚ) *
            (U 1).coeffN 1 1 k l) t)) K
      else 0 := by
  simp only [gradient, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, coeffN_smul,
    coeffN_add]
  rw [coeffN_resize (by omega) (by omega), coeffN_resize (by omega) (by omega)]
  simp only [coeffN_cosβ_mul_eq, coeffN_cosθ_mul_eq, polarDivSinβθ, coeffN_divSinθ,
    coeffN_divSinβ]
  fin_cases I <;> fin_cases J
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, and_self]
    congr 1
    rw [← cosShift_add]
    congr 1
    funext n
    rw [← cosShift_add]
    congr 1
    funext k
    rw [cosShift_quot_comm, quotShift_add]
    rfl
  · simp [h0]
  · simp
  · simp

/-! ### Coefficients of the radial and polar tables -/

/-- The coefficient at `(I, J, k, t)` of `∑_m ∑_j monomial I₀ J₀ (2m + 1) (2j) (g m j)`. -/
theorem coeffN_sum_monomial_odd_even {Mβ Mθ P Q : ℕ} (g : Fin P → Fin Q → ℚ) (I₀ J₀ : Fin 2)
    (hP : 2 * P ≤ Mβ + 1) (hQ : 2 * Q ≤ Mθ + 2) (I J : Fin 2) (k t : ℕ) :
    (∑ m : Fin P, ∑ j : Fin Q, monomial I₀ J₀ ⟨2 * m + 1, by omega⟩ ⟨2 * j, by omega⟩ (g m j) :
        TrigPoly2 Mβ Mθ ℚ).coeffN I J k t =
      if I = I₀ ∧ J = J₀ then
        (if h : k % 2 = 1 ∧ k / 2 < P ∧ t % 2 = 0 ∧ t / 2 < Q then g ⟨k / 2, h.2.1⟩ ⟨t / 2, h.2.2.2⟩
          else 0)
      else 0 := by
  simp only [coeffN_sum, coeffN_monomial]
  split_ifs with hIJ h
  · simp only [hIJ, true_and]
    rw [Fintype.sum_eq_single ⟨k / 2, h.2.1⟩ fun m hm ↦ sum_eq_zero fun j _ ↦ by
      rw [ite_eq_right_iff]; intro hk; exact absurd (Fin.ext (by simp at hk ⊢; omega)) hm]
    rw [Fintype.sum_eq_single ⟨t / 2, h.2.2.2⟩ fun j hj ↦ by
      rw [ite_eq_right_iff]; intro hk; exact absurd (Fin.ext (by simp at hk ⊢; omega)) hj]
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨by simp; omega, by simp; omega⟩ hn]
  · exact sum_eq_zero fun m _ ↦ sum_eq_zero fun j _ ↦ by
      rw [ite_eq_right_iff]
      intro hk
      obtain ⟨_, _, hk1, hk2⟩ := hk
      have hm := m.isLt
      have hj := j.isLt
      rw [Fin.val_mk] at hk1 hk2
      exact absurd ⟨by omega, by omega, by omega, by omega⟩ h
  · exact sum_eq_zero fun m _ ↦ sum_eq_zero fun j _ ↦ by
      rw [ite_eq_right_iff]
      intro hk
      exact absurd ⟨hk.1, hk.2.1⟩ hIJ

variable {M L : ℕ}

/-- The coefficient array of a radial table at natural frequencies. -/
def radialArray (a : Fin M → Fin L → ℚ) (k t : ℕ) : ℚ :=
  if h : k % 2 = 1 ∧ k / 2 < M ∧ t % 2 = 0 ∧ t / 2 < L + 1 then
    ∑ l : Fin L, a ⟨k / 2, h.2.1⟩ l * evenAngularConversion L l ⟨t / 2, h.2.2.2⟩
  else 0

/-- The coefficient array of a polar table at natural frequencies. -/
def polarArray (a : Fin (M + 1) → Fin L → ℚ) (k t : ℕ) : ℚ :=
  if h : k % 2 = 1 ∧ k / 2 < M + 1 ∧ t % 2 = 0 ∧ t / 2 < L + 1 then
    ∑ l : Fin L, a ⟨k / 2, h.2.1⟩ l * (2 * ((t / 2 : ℕ) : ℚ) *
      evenAngularConversion L l ⟨t / 2, h.2.2.2⟩)
  else 0

/-- The radial table has only the sine–cosine block. Its odd radial and even angular coefficients
are the radial array converted by `conversionNumerator / 2^(4*L)`; all other natural
frequencies and parity blocks vanish. -/
theorem radialTable_coeffN (a : Fin M → Fin L → ℚ) (I J : Fin 2) (k t : ℕ) :
    (radialTable a).coeffN I J k t = if I = 1 ∧ J = 0 then radialArray a k t else 0 := by
  unfold radialTable
  rw [coeffN_sum, sum_congr rfl fun l _ ↦ coeffN_sum_monomial_odd_even (Mβ := 2 * M + 1)
    (Mθ := 2 * L) (fun m j ↦ a m l * ((evenAngularConversion L l j : ℚ) : ℚ)) 1 0 (by omega)
    (by omega) I J k t]
  split_ifs with hIJ h
  · unfold radialArray
    rw [dite_eq_left h]
  · unfold radialArray
    rw [dite_eq_right h]
    simp
  · simp

/-- The polar table has only the sine–sine block. Its odd radial and even angular coefficients are
the polar array converted by `2*j * conversionNumerator / 2^(4*L)`; all other natural
frequencies and parity blocks vanish. -/
theorem polarTable_coeffN (a : Fin (M + 1) → Fin L → ℚ) (I J : Fin 2) (k t : ℕ) :
    (polarTable a).coeffN I J k t = if I = 1 ∧ J = 1 then polarArray a k t else 0 := by
  unfold polarTable
  rw [coeffN_sum, sum_congr rfl fun l _ ↦ coeffN_sum_monomial_odd_even (Mβ := 2 * M + 1)
    (Mθ := 2 * L) (fun m j ↦ a m l * (2 * ((j : ℕ) : ℚ) * ((evenAngularConversion L l j : ℚ) : ℚ)))
    1 1 (by omega) (by omega) I J k t]
  split_ifs with hIJ h
  · unfold polarArray
    rw [dite_eq_left h]
  · unfold polarArray
    rw [dite_eq_right h]
    simp
  · simp

/-! ### Angular quotients -/

/-- The swirl weights from the suffix sums: `σ u + σ (u + 1) = ∑_l swirlWeight u l g (2l + 1)`. -/
theorem oddSuffix_add_oddSuffix_eq {L : ℕ} (g : ℕ → ℚ) (u : ℕ) :
    oddSuffix L g u + oddSuffix L g (u + 1) =
      ∑ l ∈ range L, (swirlWeight u l : ℚ) * g (2 * l + 1) := by
  simp only [oddSuffix, swirlWeight]
  push_cast
  simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, ← sum_filter]
  congr 1 <;> congr 1 <;> ext l <;> simp only [mem_Ico, mem_filter, mem_range] <;> omega

/-- `cos θ · g / sin θ` at odd frequencies for a sine series `g` with odd frequencies. -/
theorem cosShift_quotShift_swirl {L Mθ : ℕ} {g : ℕ → ℚ} (hg : ∀ m, g (2 * m) = 0)
    (hL : ∀ m, L ≤ m → g (2 * m + 1) = 0) (hM : 2 * L ≤ Mθ + 1) (u : ℕ) :
    cosShift 1 (quotShift Mθ g) (2 * u + 1) =
      ∑ l ∈ range L, (swirlWeight u l : ℚ) * g (2 * l + 1) := by
  rw [cosShift_quotShift_two_mul_add_one hg hL hM, oddSuffix_add_oddSuffix_eq]

/-- `∑_{u < j ≤ L} g (2j)`. -/
def evenTail (L : ℕ) (g : ℕ → ℚ) (v : ℕ) : ℚ := ∑ j ∈ Ioc v L, g (2 * j)

section EvenSeries

variable {L Mθ : ℕ} {g : ℕ → ℚ} (hg : ∀ m, g (2 * m + 1) = 0)
include hg

/-- For an even-frequency sequence (all odd entries zero), division by sine has zero even output
coefficients for every truncation length. -/
theorem quotShift_two_mul_even (n : ℕ) : quotShift Mθ g (2 * n) = 0 := by
  unfold quotShift
  refine sum_eq_zero fun k _ ↦ ?_
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [trigQuotientWeight, ite_eq_right (by omega)]
    simp
  · rw [hg m, mul_zero]

omit hg in
private theorem sum_range_eq_of_zero {f : ℕ → ℚ} {n a b : ℕ} (hf : ∀ k, n ≤ k → f k = 0)
    (ha : n ≤ a) (hb : n ≤ b) : ∑ k ∈ range a, f k = ∑ k ∈ range b, f k := by
  rw [← Finset.sum_range_add_sum_Ico _ ha, ← Finset.sum_range_add_sum_Ico _ hb,
    sum_eq_zero (s := Ico n a) fun k hk ↦ hf k (mem_Ico.mp hk).1,
    sum_eq_zero (s := Ico n b) fun k hk ↦ hf k (mem_Ico.mp hk).1]

/-- For an even-frequency sequence supported through `2*L`, division by sine at odd frequency
`2*v+1` is twice the even tail from `v+1` through `L`. The condition `2*L ≤ Mθ` retains the
entire support. -/
theorem quotShift_two_mul_add_one_even (hL : ∀ j, L < j → g (2 * j) = 0) (hM : 2 * L ≤ Mθ)
    (v : ℕ) : quotShift Mθ g (2 * v + 1) = 2 * evenTail L g v := by
  have hzero : ∀ k, 2 * L + 1 ≤ k → (trigQuotientWeight (2 * v + 1) k : ℚ) * g k = 0 :=
    fun k hk ↦ by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, hL m (by omega), mul_zero]
      · rw [hg m, mul_zero]
  have hsplit : ∀ P, ∑ k ∈ range (2 * P), (trigQuotientWeight (2 * v + 1) k : ℚ) * g k =
      ∑ j ∈ range P, (trigQuotientWeight (2 * v + 1) (2 * j) : ℚ) * g (2 * j) := by
    intro P
    induction P with
    | zero => simp
    | succ P ih =>
      rw [show 2 * (P + 1) = 2 * P + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, hg P, mul_zero, add_zero]
  unfold quotShift evenTail
  rw [sum_range_eq_of_zero hzero (by omega : 2 * L + 1 ≤ Mθ + 1)
    (by omega : 2 * L + 1 ≤ 2 * (L + 1)), hsplit, mul_sum]
  have hw : ∀ j, (trigQuotientWeight (2 * v + 1) (2 * j) : ℚ) = if v < j then 2 else 0 := by
    intro j
    unfold trigQuotientWeight
    by_cases h : v < j
    · rw [ite_eq_left (show 2 * v + 1 < 2 * j ∧ (2 * j - (2 * v + 1)) % 2 = 1 by omega),
        ite_eq_right (by omega : 2 * v + 1 ≠ 0), ite_eq_left h]
      norm_num
    · rw [ite_eq_right (by omega), ite_eq_right h]
      simp
  simp only [hw, ite_mul, zero_mul]
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range, mem_Ioc]
  omega

/-- For an even-frequency input, one cosine shift after division by sine has zero odd output
coefficients. -/
theorem cosShift_quotShift_two_mul_add_one_even (u : ℕ) :
    cosShift 1 (quotShift Mθ g) (2 * u + 1) = 0 := by
  rw [cosShift_apply, show 2 * u + 1 + 1 = 2 * (u + 1) by ring, quotShift_two_mul_even hg,
    show 2 * u + 1 - 1 = 2 * u by omega, quotShift_two_mul_even hg, quotShift_two_mul_even hg 0]
  simp

/-- `cos θ · g / sin θ` at even frequencies for a sine series `g` with even frequencies:
`∑_j c'(u, j) g (2j)` with `c'(u, j) = [1 ≤ u ≤ j] + [u < j]`. -/
theorem cosShift_quotShift_polar (hL : ∀ j, L < j → g (2 * j) = 0) (hM : 2 * L ≤ Mθ) (u : ℕ) :
    cosShift 1 (quotShift Mθ g) (2 * u) = ∑ j ∈ range (L + 1),
      (((if 1 ≤ u ∧ u ≤ j then 1 else 0) + (if u < j then 1 else 0) : ℕ) : ℚ) * g (2 * j) := by
  rw [cosShift_apply, quotShift_two_mul_add_one_even hg hL hM,
    ite_eq_right (by omega : 2 * u ≠ 1)]
  have htail : ∀ v, evenTail L g v = ∑ j ∈ range (L + 1), (if v < j then 1 else 0) * g (2 * j) :=
    fun v ↦ by
      simp only [evenTail, ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter, mem_range, mem_Ioc]
      omega
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [ite_eq_right (by omega), htail, add_zero, add_zero, mul_sum, sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
  · rw [ite_eq_left (by omega : 1 ≤ 2 * u), show 2 * u - 1 = 2 * (u - 1) + 1 by omega,
      quotShift_two_mul_add_one_even hg hL hM, htail, htail, mul_sum, mul_sum, ← sum_add_distrib,
      add_zero, sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> first | (exfalso; omega) | (push_cast; ring)

end EvenSeries

end NavierStokes.SpectralProfile.CompactifiedTrig
