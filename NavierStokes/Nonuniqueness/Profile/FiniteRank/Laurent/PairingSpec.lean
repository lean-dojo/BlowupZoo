/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.GramSpec
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Product
public import PDE.Analysis.SpecialFunctions.Trigonometric.QuarterSinGram

/-!
# The pairings of the Gram series

With the moment row `⌊2^{r₀} / (d² - 1)⌋` (`laurentMoment`) and `c₀ = 2^{r₀}`, the weight of a
pair of slots in the moment form is within `1` of `2^{r₀}` times the moment of the quarter sine
rule (`abs_kernelWeight_sub_le`). The program's pairing of two rows is the double sum against
these weights (`sum_mul_uVal_eq`), so it is within `2^{-r₀} (∑ |ξ|)(∑ |η|)` of the node sum of
the product of the two cosine series (`abs_sum_kernelWeight_sub_le`).

For the cosine parts `φ_{jv} = cosPartVal / 2^p` of the fields, the Gram series
`G_{vv'}(θ) = ∑ⱼ φ_{jv}(θ) φ_{jv'}(θ)` (`gramReal`) has the coefficients `gramVal / 2^{2p}`
(`gramReal_eq`), and the program's pairing of the Gram rows `(v₁, v₂)` and `(v₃, v₄)` with
`(2 cos θ)^e` is the node sum of `cos^e θ G_{v₁v₂} G_{v₃v₄}` up to the moment error
(`abs_pairing_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis CAS.Numerics Finset
open CAS.Analysis

/-- The negated moment `⌊2^{r₀} / (d² - 1)⌋` at the slot `r = q - 1 ± d`, `d` even and nonzero. -/
def laurentMoment (r₀ q r : ℕ) : ℕ :=
  if r + 1 = q ∨ (r + 1 + q) % 2 = 1 then 0
  else 2 ^ r₀ / ((if r + 1 < q then q - 1 - r else r + 1 - q) ^ 2 - 1)

/-- Every encoded Laurent moment is at most its scale `2^r₀`. -/
theorem laurentMoment_le (r₀ q r : ℕ) : laurentMoment r₀ q r ≤ 2 ^ r₀ := by
  unfold laurentMoment
  split_ifs <;> first | exact Nat.zero_le _ | exact Nat.div_le_self _ _

namespace LaurentKernel

variable {K : LaurentKernel} {Dmax Lmax : ℕ}

variable (K) in
/-- The weight of the pair of slots `(t, s)` in the moment form. -/
def kernelWeight (t s : ℕ) : ℤ :=
  (if s = K.qp - 1 - t then (K.c0 : ℤ) else 0) - K.momentVal (2 * K.qp - 2 - t - s)

/-- Decoding the specified packed moment row returns the corresponding Laurent moment throughout its
`2 * qp - 1` slots. -/
theorem momentVal_eq {r₀ : ℕ}
    (hmom : K.moment = packSlots K.Wp (2 * K.qp - 1) (laurentMoment r₀ K.qp)) (hW : r₀ < K.Wp)
    {r : ℕ} (hr : r < 2 * K.qp - 1) : K.momentVal r = laurentMoment r₀ K.qp r := by
  unfold momentVal
  rw [hmom, slot_packed_eq (fun k _ ↦ (laurentMoment_le r₀ K.qp k).trans_lt
    (Nat.pow_lt_pow_right (by norm_num) hW)), ite_eq_left hr]

/-- **The weights of the moment form.** -/
theorem abs_kernelWeight_sub_le {r₀ : ℕ}
    (hmom : K.moment = packSlots K.Wp (2 * K.qp - 1) (laurentMoment r₀ K.qp)) (hW : r₀ < K.Wp)
    (hc0 : K.c0 = 2 ^ r₀) {t s : ℕ} (ht : t < K.qp) (hs : s < K.qp) (hts : (t + s) % 2 = 0) :
    |(K.kernelWeight t s : ℝ) - 2 ^ r₀ *
      quarterSinLaurentMoment (((t + s : ℕ) : ℤ) - 2 * K.Tp)| ≤ 1 := by
  have hq : K.qp = 2 * K.Tp + 1 := rfl
  have hr : 2 * K.qp - 2 - t - s < 2 * K.qp - 1 := by omega
  unfold kernelWeight
  rw [momentVal_eq hmom hW hr, hc0]
  have hp : (0 : ℝ) < 2 ^ r₀ := by positivity
  by_cases h0 : s = K.qp - 1 - t
  · have hf : laurentMoment r₀ K.qp (2 * K.qp - 2 - t - s) = 0 := by
      unfold laurentMoment; rw [ite_eq_left (Or.inl (by omega))]
    rw [ite_eq_left h0, hf]
    have hu : (((t + s : ℕ) : ℤ) - 2 * K.Tp) = 0 := by omega
    rw [hu]
    simp [quarterSinLaurentMoment]
  · rw [ite_eq_right h0]
    set d := (if 2 * K.qp - 2 - t - s + 1 < K.qp then K.qp - 1 - (2 * K.qp - 2 - t - s)
      else 2 * K.qp - 2 - t - s + 1 - K.qp) with hd
    have hd2 : 2 ≤ d ∧ d % 2 = 0 ∧ ((((t + s : ℕ) : ℤ) - 2 * K.Tp).natAbs = d) := by
      simp only [hd]; split_ifs <;> omega
    have hf : laurentMoment r₀ K.qp (2 * K.qp - 2 - t - s) = 2 ^ r₀ / (d ^ 2 - 1) := by
      unfold laurentMoment
      rw [ite_eq_right (by omega)]
    rw [hf]
    set D := d ^ 2 - 1 with hD
    have hD3 : 3 ≤ D := by
      have : 4 ≤ d ^ 2 := by nlinarith [hd2.1]
      omega
    have hDr : (D : ℝ) = (d : ℝ) ^ 2 - 1 := by
      rw [hD, Nat.cast_sub (by nlinarith [hd2.1]), Nat.cast_pow, Nat.cast_one]
    have hν : quarterSinLaurentMoment (((t + s : ℕ) : ℤ) - 2 * K.Tp) = -1 / D := by
      unfold quarterSinLaurentMoment
      rw [hd2.2.2]
      have hk : ((d / 2 : ℕ) : ℝ) = (d : ℝ) / 2 := by
        rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero hd2.2.1) (by norm_num)]
        norm_num
      rw [hk, hDr]
      have h1 : (1 : ℝ) - 4 * ((d : ℝ) / 2) ^ 2 = -((d : ℝ) ^ 2 - 1) := by ring
      rw [h1, div_neg, neg_div]
    rw [hν]
    have hn1 := Nat.div_mul_le_self (2 ^ r₀) D
    have hn2 := Nat.lt_div_mul_add (a := 2 ^ r₀) (b := D) (by omega)
    have hDp : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have h1 : ((2 ^ r₀ / D : ℕ) : ℝ) * D ≤ 2 ^ r₀ := by exact_mod_cast hn1
    have h2 : (2 : ℝ) ^ r₀ < ((2 ^ r₀ / D : ℕ) : ℝ) * D + D := by exact_mod_cast hn2
    have key : (((0 : ℤ) - ((2 ^ r₀ / D : ℕ) : ℤ) : ℤ) : ℝ) - 2 ^ r₀ * (-1 / D) =
        (2 ^ r₀ - ((2 ^ r₀ / D : ℕ) : ℝ) * D) / D := by
      rw [Int.cast_sub, Int.cast_zero, Int.cast_natCast]
      field_simp
      ring
    rw [key, abs_div, abs_of_nonneg (by linarith), abs_of_pos hDp, div_le_one hDp]
    linarith

/-- The program's pairing of two rows as the double sum against the weights. -/
theorem sum_mul_uVal_eq (ξ η : ℕ → ℤ) :
    ∑ t ∈ range K.qp, ξ t * K.uVal η (K.qp - 1 - t) =
      ∑ t ∈ range K.qp, ∑ s ∈ range K.qp, ξ t * η s * K.kernelWeight t s := by
  refine sum_congr rfl fun t ht ↦ ?_
  rw [mem_range] at ht
  unfold uVal kernelWeight
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero]
  rw [sum_ite_eq' (range K.qp) (K.qp - 1 - t), ite_eq_left (mem_range.mpr (by omega)), mul_sum]
  congr 1
  · ring
  · refine sum_congr rfl fun s hs ↦ ?_
    rw [mem_range] at hs
    rw [show K.qp - 1 - t + (K.qp - 1) - s = 2 * K.qp - 2 - t - s by omega]
    ring

/-- **The moment form against the node sum.** -/
theorem abs_sum_kernelWeight_sub_le {r₀ : ℕ}
    (hmom : K.moment = packSlots K.Wp (2 * K.qp - 1) (laurentMoment r₀ K.qp)) (hW : r₀ < K.Wp)
    (hc0 : K.c0 = 2 ^ r₀) {P : ℕ} (hP : 0 < P) (hTP : K.Tp ≤ P) {ξ η : ℕ → ℤ} {r : ℕ}
    (hξ : ∀ t, ξ t ≠ 0 → t % 2 = r) (hη : ∀ s, η s ≠ 0 → s % 2 = r)
    (hsym : ∀ s < 2 * K.Tp + 1, η (2 * K.Tp - s) = η s) {A B : ℝ}
    (hA : ∑ t ∈ range K.qp, |(ξ t : ℝ)| ≤ A) (hB : ∑ s ∈ range K.qp, |(η s : ℝ)| ≤ B) :
    |(((∑ t ∈ range K.qp, ∑ s ∈ range K.qp, ξ t * η s * K.kernelWeight t s : ℤ) : ℝ)) / 2 ^ r₀ -
      ∑ n : Fin (P + 1), quarterSinWeight P n *
        (laurentCos K.Tp (fun t ↦ (ξ t : ℝ)) (n * Real.pi / (2 * P)) *
          laurentCos K.Tp (fun s ↦ (η s : ℝ)) (n * Real.pi / (2 * P)))| ≤ A * B / 2 ^ r₀ := by
  have hq : K.qp = 2 * K.Tp + 1 := rfl
  have hp : (0 : ℝ) < 2 ^ r₀ := by positivity
  rw [sum_quarterSinWeight_mul_laurentCos hP hTP (r := r)
    (fun t h ↦ hξ t (by exact_mod_cast h)) (fun s h ↦ hη s (by exact_mod_cast h))
    (fun s hs ↦ by simp only [hsym s hs])]
  rw [← hq]
  push_cast
  rw [sum_div, ← sum_sub_distrib]
  have hterm : ∀ t ∈ range K.qp, |(∑ s ∈ range K.qp, (ξ t : ℝ) * η s * K.kernelWeight t s) /
      2 ^ r₀ - ∑ s ∈ range K.qp, (ξ t : ℝ) * η s *
        quarterSinLaurentMoment (((t + s : ℕ) : ℤ) - 2 * K.Tp)| ≤
      |(ξ t : ℝ)| * (∑ s ∈ range K.qp, |(η s : ℝ)|) / 2 ^ r₀ := by
    intro t ht
    rw [mem_range] at ht
    rw [sum_div, ← sum_sub_distrib, mul_sum, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs ↦ ?_)
    rw [mem_range] at hs
    rw [show (ξ t : ℝ) * η s * K.kernelWeight t s / 2 ^ r₀ - (ξ t : ℝ) * η s *
        quarterSinLaurentMoment (((t + s : ℕ) : ℤ) - 2 * K.Tp) =
        (ξ t : ℝ) * η s * (((K.kernelWeight t s : ℝ) - 2 ^ r₀ *
          quarterSinLaurentMoment (((t + s : ℕ) : ℤ) - 2 * K.Tp)) / 2 ^ r₀) by
      field_simp]
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hp]
    by_cases h0 : ξ t = 0 ∨ η s = 0
    · rcases h0 with h0 | h0 <;> simp [h0]
    push Not at h0
    have hts : (t + s) % 2 = 0 := by
      have := hξ t h0.1
      have := hη s h0.2
      omega
    have hk := abs_kernelWeight_sub_le hmom hW hc0 ht hs hts
    calc |(ξ t : ℝ)| * |(η s : ℝ)| * (|(K.kernelWeight t s : ℝ) - 2 ^ r₀ *
          quarterSinLaurentMoment (((t + s : ℕ) : ℤ) - 2 * K.Tp)| / 2 ^ r₀)
        ≤ |(ξ t : ℝ)| * |(η s : ℝ)| * (1 / 2 ^ r₀) := by
          gcongr
      _ = |(ξ t : ℝ)| * |(η s : ℝ)| / 2 ^ r₀ := by ring
  calc _ ≤ ∑ t ∈ range K.qp, |(ξ t : ℝ)| * (∑ s ∈ range K.qp, |(η s : ℝ)|) / 2 ^ r₀ :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
    _ = (∑ t ∈ range K.qp, |(ξ t : ℝ)|) * (∑ s ∈ range K.qp, |(η s : ℝ)|) / 2 ^ r₀ := by
        rw [← sum_div, ← sum_mul]
    _ ≤ A * B / 2 ^ r₀ := by
        gcongr
        exact (sum_nonneg fun t _ ↦ abs_nonneg _).trans hA

end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
