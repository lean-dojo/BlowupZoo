/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Coefficients
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ThetaModeForms
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurent
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Quotient
import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Product
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The angular parts as cosine series in exponential coefficients

At the exact modes in `θ` every angular part of the even velocity tables is `sin^σ θ` times a
cosine series of one of the six cosine kinds of `Coefficients`:

* the radial part, the `θ`-derivative of the polar part, the `θ`-derivative of the swirl part
  and the swirl part over `sin θ` are cosine series (`σ = 0`);
* the `θ`-derivative of the radial part, the polar part and the swirl part are `sin θ` times
  cosine series (`σ = 1`).

On the window `T = 2L` the coefficients are `laurentExact` (`radialPart_eq_laurent`,
`polarPart_eq_laurent` and the other `*_eq_laurent` theorems).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis PDE.Analysis.TrigPoly2 NavierStokes.SpectralProfile Finset

/-- The exact Laurent coefficient of index `i` of the cosine kind `κ` on the window `T`: the
cosine coefficient at the frequency `0`, half of it at the frequencies `≠ 0`. -/
def laurentExact (L T κ l i : ℕ) : ℝ :=
  if freqOf T i = 0 then (cosSign κ : ℝ) * (cosNumer L κ l 0 : ℝ) / (cosDenom L κ : ℝ)
  else (cosSign κ : ℝ) * (cosNumer L κ l (freqOf T i) : ℝ) / (cosDenom L κ : ℝ) / 2

/-- Every slot in the centered Laurent window `0 ≤ i ≤ 2T` represents an absolute frequency at most
`T`. -/
theorem freqOf_le {T i : ℕ} (hi : i < 2 * T + 1) : freqOf T i ≤ T := by
  unfold freqOf; split_ifs <;> omega

/-- The `cosLaurent` coefficients of all frequencies `f ≤ T` at the index `i`. -/
theorem sum_cosLaurent_apply (T : ℕ) (a : ℕ → ℝ) {i : ℕ} (hi : i < 2 * T + 1) :
    ∑ f ∈ range (T + 1), cosLaurent T f (a f) i =
      if freqOf T i = 0 then a 0 else a (freqOf T i) / 2 := by
  rcases lt_trichotomy i T with h | h | h
  · have hF : freqOf T i = T - i := by unfold freqOf; rw [ite_eq_right (by omega)]
    rw [hF, ite_eq_right (by omega), sum_eq_single (T - i)]
    · unfold cosLaurent; rw [ite_eq_right (by omega), ite_eq_left (Or.inr (by omega))]
    · intro f _ hf
      unfold cosLaurent
      split_ifs with h1 h2 h3 <;> first | rfl | omega
    · intro hh; exact absurd (mem_range.mpr (by omega)) hh
  · subst h
    have hF : freqOf i i = 0 := by unfold freqOf; simp
    rw [hF, ite_eq_left rfl, sum_eq_single 0]
    · unfold cosLaurent; simp
    · intro f _ hf
      unfold cosLaurent
      split_ifs with h1 h2 <;> first | rfl | omega
    · intro hh; exact absurd (mem_range.mpr (by omega)) hh
  · have hF : freqOf T i = i - T := by unfold freqOf; rw [ite_eq_left (by omega)]
    rw [hF, ite_eq_right (by omega), sum_eq_single (i - T)]
    · unfold cosLaurent; rw [ite_eq_right (by omega), ite_eq_left (Or.inl (by omega))]
    · intro f _ hf
      unfold cosLaurent
      split_ifs with h1 h2 h3 <;> first | rfl | omega
    · intro hh; exact absurd (mem_range.mpr (by omega)) hh

/-- A cosine sum over the frequencies `f < T + 1` is a Laurent series on the window `T`. -/
theorem sum_cos_eq_laurentCos (T : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    ∑ f ∈ range (T + 1), a f * Real.cos (f * θ) =
      laurentCos T (fun i ↦ if freqOf T i = 0 then a 0 else a (freqOf T i) / 2) θ := by
  have h1 : ∑ f ∈ range (T + 1), a f * Real.cos (f * θ) =
      ∑ f ∈ range (T + 1), laurentCos T (cosLaurent T f (a f)) θ :=
    sum_congr rfl fun f hf ↦ (laurentCos_cosLaurent (by have := mem_range.mp hf; omega) _ _).symm
  rw [h1, ← laurentCos_sum]
  exact laurentCos_congr (fun i hi ↦ sum_cosLaurent_apply T a hi) θ

/-- A sum over `f < 2K + 1` splits into the even and the odd indices. -/
theorem sum_range_two_mul_add_one (K : ℕ) (F : ℕ → ℝ) :
    ∑ f ∈ range (2 * K + 1), F f =
      ∑ k ∈ range (K + 1), F (2 * k) + ∑ k ∈ range K, F (2 * k + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun k ↦ F (2 * k)) (K + 1), sum_range_succ (fun k ↦ F (2 * k + 1)) K,
      show 2 * K + 1 + 1 = 2 * (K + 1) by ring]
    ring

/-- The cosine coefficients of the kind `κ` as a function of the frequency. -/
def cosCoeff (L κ l f : ℕ) : ℝ := (cosSign κ : ℝ) * (cosNumer L κ l f : ℝ) / (cosDenom L κ : ℝ)

/-- The symmetric Laurent encoding evaluates to the cosine series with coefficients `cosCoeff`
through frequency `T`. -/
theorem laurentCos_laurentExact (L T κ l : ℕ) (θ : ℝ) :
    laurentCos T (laurentExact L T κ l) θ =
      ∑ f ∈ range (T + 1), cosCoeff L κ l f * Real.cos (f * θ) := by
  rw [sum_cos_eq_laurentCos]
  rfl

/-- The cosine sum of a kind with only even frequencies. -/
theorem sum_cosCoeff_even {L κ l : ℕ} (h : ∀ f, f % 2 = 1 → cosCoeff L κ l f = 0) (θ : ℝ) :
    ∑ f ∈ range (2 * L + 1), cosCoeff L κ l f * Real.cos (f * θ) =
      ∑ k ∈ range (L + 1), cosCoeff L κ l (2 * k) * Real.cos ((2 * k : ℕ) * θ) := by
  rw [sum_range_two_mul_add_one, add_eq_left]
  exact sum_eq_zero fun k _ ↦ by rw [h _ (by omega), zero_mul]

/-- The cosine sum of a kind with only odd frequencies. -/
theorem sum_cosCoeff_odd {L κ l : ℕ} (h : ∀ f, f % 2 = 0 → cosCoeff L κ l f = 0) (θ : ℝ) :
    ∑ f ∈ range (2 * L + 1), cosCoeff L κ l f * Real.cos (f * θ) =
      ∑ k ∈ range L, cosCoeff L κ l (2 * k + 1) * Real.cos ((2 * k + 1 : ℕ) * θ) := by
  rw [sum_range_two_mul_add_one, add_eq_right]
  exact sum_eq_zero fun k _ ↦ by rw [h _ (by omega), zero_mul]

/-- Angular kinds 0, 3 and 5 have zero coefficients at odd frequencies. -/
theorem cosCoeff_odd_zero {L l f : ℕ} (κ : ℕ) (hκ : κ = 0 ∨ κ = 3 ∨ κ = 5) (hf : f % 2 = 1) :
    cosCoeff L κ l f = 0 := by
  unfold cosCoeff cosNumer
  rcases hκ with rfl | rfl | rfl <;> simp [hf]

/-- Angular kinds 1 and 2 have zero coefficients at even frequencies. -/
theorem cosCoeff_even_zero {L l f : ℕ} (κ : ℕ) (hκ : κ = 1 ∨ κ = 2) (hf : f % 2 = 0) :
    cosCoeff L κ l f = 0 := by
  unfold cosCoeff cosNumer
  rcases hκ with rfl | rfl <;> simp [hf]

/-- The sine as `sin θ` times the quotient modes. -/
theorem trigModes_sin_eq (θ : ℝ) (k : ℕ) :
    trigModes θ 1 k = Real.sin θ * divSinModes (trigModes θ) 1 k := by
  simp only [trigModes, divSinModes, trigMode_one, trigMode_zero, Fin.isValue, one_ne_zero,
    ↓reduceIte]
  rw [sin_mul_sum_trigQuotientWeight]

/-- At even frequencies, kind 0 has the angular conversion coefficients at scale `2^(4L)`. -/
theorem cosCoeff_zero_even (L l k : ℕ) :
    cosCoeff L 0 l (2 * k) = (conversionNumerator L l k : ℝ) / 2 ^ (4 * L) := by
  simp [cosCoeff, cosNumer, cosSign, cosDenom]

/-- At frequency `2k`, kind 3 multiplies the radial conversion coefficient by `4k²`. -/
theorem cosCoeff_three_even (L l k : ℕ) :
    cosCoeff L 3 l (2 * k) = (4 * (k : ℝ) ^ 2) * (conversionNumerator L l k : ℝ) / 2 ^ (4 * L) := by
  have h : (2 * k) % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  have hn : cosNumer L 3 l (2 * k) = (2 * k) ^ 2 * conversionNumerator L l k := by
    simp only [cosNumer, h, h2, ↓reduceIte]
  have hs : cosSign 3 = 1 := rfl
  have hd : cosDenom L 3 = 2 ^ (4 * L) := by unfold cosDenom; rw [ite_eq_left (by norm_num)]
  unfold cosCoeff
  rw [hn, hs, hd]
  push_cast
  ring

/-- At odd frequencies, kind 1 has the negative quotient-conversion coefficients at scale
`2^(4L)`. -/
theorem cosCoeff_one_odd (L l s : ℕ) :
    cosCoeff L 1 l (2 * s + 1) = -(quotientConversionNumerator L l s : ℝ) / 2 ^ (4 * L) := by
  have h : (2 * s + 1) / 2 = s := by omega
  simp [cosCoeff, cosNumer, cosSign, cosDenom, h]

/-- At odd frequencies, kind 2 has the positive quotient-conversion coefficients at scale
`2^(4L)`. -/
theorem cosCoeff_two_odd (L l s : ℕ) :
    cosCoeff L 2 l (2 * s + 1) = (quotientConversionNumerator L l s : ℝ) / 2 ^ (4 * L) := by
  have h : (2 * s + 1) / 2 = s := by omega
  simp [cosCoeff, cosNumer, cosSign, cosDenom, h]

/-- At even frequencies, kind 5 has the integer swirl-quotient weights. -/
theorem cosCoeff_five_even (L l t : ℕ) :
    cosCoeff L 5 l (2 * t) = (swirlQuotientWeight l t : ℝ) := by
  simp [cosCoeff, cosNumer, cosSign, cosDenom]

/-- Kind 4 has its sole cosine coefficient `2l + 1` at frequency `2l + 1`. -/
theorem cosCoeff_four (L l f : ℕ) :
    cosCoeff L 4 l f = if f = 2 * l + 1 then (2 * (l : ℝ) + 1) else 0 := by
  unfold cosCoeff cosNumer cosSign cosDenom
  split_ifs <;> simp_all

variable {L : ℕ} (l : Fin L) (θ : ℝ)

/-- The radial angular factor equals the kind-0 Laurent series on the window `2L`. -/
theorem radialPart_eq_laurent :
    radialPart L (trigModes θ) l = laurentCos (2 * L) (laurentExact L (2 * L) 0 l) θ := by
  rw [laurentCos_laurentExact, sum_cosCoeff_even (fun f hf ↦ cosCoeff_odd_zero 0 (Or.inl rfl) hf),
    radialPart_eq_modes]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [cosCoeff_zero_even]
  simp [trigModes]

/-- The polar θ-derivative angular factor equals the kind-3 Laurent series on the window `2L`. -/
theorem polarDθPart_eq_laurent :
    polarDθPart L (trigModes θ) l = laurentCos (2 * L) (laurentExact L (2 * L) 3 l) θ := by
  rw [laurentCos_laurentExact,
    sum_cosCoeff_even (fun f hf ↦ cosCoeff_odd_zero 3 (Or.inr (Or.inl rfl)) hf),
    polarDθPart_eq_modes]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [cosCoeff_three_even]
  simp only [trigModes, trigMode_zero, Fin.isValue]
  push_cast
  ring

/-- The swirl θ-derivative angular factor equals the kind-4 Laurent series on the window `2L`. -/
theorem swirlDθPart_eq_laurent :
    swirlDθPart (trigModes θ) l = laurentCos (2 * L) (laurentExact L (2 * L) 4 l) θ := by
  rw [laurentCos_laurentExact, sum_eq_single (2 * (l : ℕ) + 1)]
  · rw [cosCoeff_four, ite_eq_left rfl]
    simp [swirlDθPart, trigModes]
  · intro f _ hf
    rw [cosCoeff_four, ite_eq_right hf, zero_mul]
  · intro h; exact absurd (mem_range.mpr (by have := l.isLt; omega)) h

/-- The kind-5 cosine series reduces to its even-frequency swirl-quotient terms. -/
theorem sum_cosCoeff_five :
    ∑ f ∈ range (2 * L + 1), cosCoeff L 5 l f * Real.cos (f * θ) =
      ∑ t ∈ range L, (swirlQuotientWeight l t : ℝ) * Real.cos ((2 * t : ℕ) * θ) := by
  rw [sum_cosCoeff_even (fun f hf ↦ cosCoeff_odd_zero 5 (Or.inr (Or.inr rfl)) hf),
    sum_range_succ]
  have hL : swirlQuotientWeight l L = 0 := by
    unfold swirlQuotientWeight
    rw [ite_eq_right (by have := l.isLt; omega), ite_eq_right (by have := l.isLt; omega)]
  rw [cosCoeff_five_even, hL]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  exact sum_congr rfl fun t _ ↦ by rw [cosCoeff_five_even]

/-- The swirl factor divided by sine is represented by the kind-5 Laurent series. -/
theorem swirlDivSinPart_eq_laurent :
    swirlDivSinPart (trigModes θ) l = laurentCos (2 * L) (laurentExact L (2 * L) 5 l) θ := by
  rw [laurentCos_laurentExact, sum_cosCoeff_five, swirlDivSinPart_eq_modes]
  refine sum_congr rfl fun t _ ↦ ?_
  have : (swirlQuotientCoeff l t : ℝ) = (swirlQuotientWeight l t : ℝ) := by
    unfold swirlQuotientCoeff swirlQuotientWeight
    split_ifs <;> simp_all
  rw [this]
  simp [trigModes]

/-- The swirl angular factor is `sin θ` times its kind-5 Laurent series. -/
theorem swirlPart_eq_laurent :
    swirlPart (trigModes θ) l =
      Real.sin θ * laurentCos (2 * L) (laurentExact L (2 * L) 5 l) θ := by
  rw [laurentCos_laurentExact, sum_cosCoeff_five]
  unfold swirlPart
  rw [trigModes_sin_eq, divSinModes_swirl_eq l]
  simp [trigModes]

/-- The quotient sums of the radial and polar kinds. -/
theorem sum_conv_two_mul_sin :
    ∑ j : Fin (L + 1), (evenAngularConversion L l j : ℝ) * (2 * (j : ℝ) *
        (trigModes θ) 1 (2 * j)) =
      Real.sin θ * ∑ s ∈ range L, (quotientConversionNumerator L l s : ℝ) / 2 ^ (4 * L) *
        Real.cos ((2 * s + 1 : ℕ) * θ) := by
  have h := sum_conversion_two_mul_divSinModes l (trigModes θ)
  simp only [trigModes, trigMode_zero, Fin.isValue] at h
  calc _ = ∑ j : Fin (L + 1), Real.sin θ * ((conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
          (2 * (j : ℝ) * divSinModes (trigModes θ) 1 (2 * j))) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [evenAngularConversion_eq_conversionNumerator, trigModes_sin_eq]
        push_cast
        ring
    _ = _ := by rw [← mul_sum, h]

/-- The polar angular factor is `sin θ` times its kind-2 Laurent series. -/
theorem polarPart_eq_laurent :
    polarPart L (trigModes θ) l =
      Real.sin θ * laurentCos (2 * L) (laurentExact L (2 * L) 2 l) θ := by
  rw [laurentCos_laurentExact, sum_cosCoeff_odd (fun f hf ↦ cosCoeff_even_zero 2 (Or.inr rfl) hf)]
  have : polarPart L (trigModes θ) l = ∑ j : Fin (L + 1), (evenAngularConversion L l j : ℝ) *
      (2 * (j : ℝ) * (trigModes θ) 1 (2 * j)) := by
    unfold polarPart; exact sum_congr rfl fun j _ ↦ by ring
  rw [this, sum_conv_two_mul_sin]
  congr 1
  exact sum_congr rfl fun s _ ↦ by rw [cosCoeff_two_odd]

/-- The radial θ-derivative angular factor is `sin θ` times its kind-1 Laurent series. -/
theorem radialDθPart_eq_laurent :
    radialDθPart L (trigModes θ) l =
      Real.sin θ * laurentCos (2 * L) (laurentExact L (2 * L) 1 l) θ := by
  rw [laurentCos_laurentExact, sum_cosCoeff_odd (fun f hf ↦ cosCoeff_even_zero 1 (Or.inl rfl) hf)]
  have : radialDθPart L (trigModes θ) l = -∑ j : Fin (L + 1), (evenAngularConversion L l j : ℝ) *
      (2 * (j : ℝ) * (trigModes θ) 1 (2 * j)) := by
    unfold radialDθPart; rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ ↦ by ring
  rw [this, sum_conv_two_mul_sin, ← mul_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun s _ ↦ by rw [cosCoeff_one_odd]; ring

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
