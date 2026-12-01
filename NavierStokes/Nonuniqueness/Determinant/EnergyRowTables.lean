/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.EnergyTables
public import PDE.Analysis.SpecialFunctions.Legendre.IntegerCosineSeries

/-!
# Integer tables of the angular rows of the energy kernel

Every angular row of `energyFamily` is, at the slot `t`, a rational number `rowNum / rowDen` read
from the distance `|t - T|` of the slot to the middle `T = 2L` and from the integer cosine
coefficients `oddCosineInt` of the odd Legendre polynomials (`energyFamily_eq_rowNum`). The kernel
rows are the symmetric roundings `rowInt` of `2^{qK}` times these numbers: within `1/2`, zero where
the row is zero, of the parity of the family and symmetric or antisymmetric like it, so packed
rows whose entries fit their slots satisfy the row and shape hypotheses of the kernel
(`rowsSpec_of_rowInt`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis CAS.Numerics Finset FiniteRank
open NavierStokes.SpectralProfile.Eigenpair (angularConversion)

/-- The distance `|t - T|` of a slot to the middle. -/
def tDist (T t : ℕ) : ℕ := if T ≤ t then t - T else T - t

/-- A centered cosine coefficient is read from its distance to the center: a nonzero frequency is
split equally between the two matching slots, while frequency zero occupies the center once. -/
theorem cosLaurent_eq_tDist (T f : ℕ) (a : ℝ) (t : ℕ) :
    cosLaurent T f a t = if f = 0 then (if t = T then a else 0)
      else (if tDist T t = f then a / 2 else 0) := by
  unfold cosLaurent tDist
  split_ifs <;> first | rfl | omega

/-- The sum of cosine terms of the odd frequencies `2j + 1`, `j < L`, at one slot. -/
theorem sum_cosLaurent_odd (T L : ℕ) (a : Fin L → ℝ) (t : ℕ) :
    ∑ j : Fin L, cosLaurent T (2 * j + 1) (a j) t =
      if h : tDist T t % 2 = 1 ∧ tDist T t / 2 < L then a ⟨tDist T t / 2, h.2⟩ / 2 else 0 := by
  simp only [cosLaurent_eq_tDist, show ∀ j : Fin L, 2 * (j : ℕ) + 1 ≠ 0 from fun _ ↦ by omega,
    ↓reduceIte]
  split_ifs with h
  · rw [sum_eq_single ⟨tDist T t / 2, h.2⟩]
    · rw [ite_eq_left (by simp only; omega)]
    · intro j _ hj
      rw [ite_eq_right fun he ↦ hj (Fin.ext (by simp only; omega))]
    · simp
  · refine sum_eq_zero fun j _ ↦ ite_eq_right fun he ↦ h ⟨by omega, by omega⟩

/-- The sum of sine terms of the odd frequencies `2j + 1`, `j < L`, at one slot. -/
theorem sum_sinLaurent_odd (T L : ℕ) (a : Fin L → ℝ) (t : ℕ) :
    ∑ j : Fin L, sinLaurent T (2 * j + 1) (a j) t =
      if h : tDist T t % 2 = 1 ∧ tDist T t / 2 < L then
        (if T ≤ t then a ⟨tDist T t / 2, h.2⟩ / 2 else -(a ⟨tDist T t / 2, h.2⟩ / 2)) else 0 := by
  have hs : ∀ j : Fin L, sinLaurent T (2 * j + 1) (a j) t =
      if tDist T t = 2 * j + 1 then (if T ≤ t then a j / 2 else -(a j / 2)) else 0 := by
    intro j
    unfold sinLaurent tDist
    rw [ite_eq_right (show ¬ (2 * (j : ℕ) + 1 = 0) by omega)]
    by_cases h1 : t = T + (2 * j + 1)
    · rw [ite_eq_left h1, ite_eq_left (show T ≤ t by omega), ite_eq_left (by omega),
        ite_eq_left (show T ≤ t by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : t + (2 * j + 1) = T
      · rw [ite_eq_left h2, ite_eq_right (show ¬ T ≤ t by omega), ite_eq_left (by omega),
          ite_eq_right (show ¬ T ≤ t by omega)]
      · rw [ite_eq_right h2]
        by_cases h3 : T ≤ t
        · rw [ite_eq_left h3, ite_eq_right (by omega)]
        · rw [ite_eq_right h3, ite_eq_right (by omega)]
  simp only [hs]
  by_cases h : tDist T t % 2 = 1 ∧ tDist T t / 2 < L
  · rw [dite_eq_left h, sum_eq_single ⟨tDist T t / 2, h.2⟩]
    · rw [ite_eq_left (by simp only; omega)]
    · intro j _ hj
      rw [ite_eq_right fun he ↦ hj (Fin.ext (by simp only; omega))]
    · simp
  · rw [dite_eq_right h]
    exact sum_eq_zero fun j _ ↦ ite_eq_right fun he ↦ h ⟨by omega, by omega⟩

/-- The real odd Legendre conversion coefficient is the integer cosine coefficient divided by
`4^(2*l+1)`, exposing its exact rational denominator. -/
theorem angularConversion_eq_int (L : ℕ) (l j : Fin L) :
    (angularConversion L l j : ℝ) = (oddCosineInt l j : ℝ) / 4 ^ (2 * (l : ℕ) + 1) := by
  rw [angularConversion, oddCosineCoefficient_eq]
  push_cast
  rfl

/-! ### The rows as quotients of integers -/

/-- `2 · 4^{2l+1}`, the denominator of the conversion coefficients over two. -/
def convDen (l : ℕ) : ℕ := 2 * 4 ^ (2 * l + 1)

/-- `2μ_l = 2 (2l+1)(2l+2)`. -/
def muDen (l : ℕ) : ℕ := 2 * ((2 * l + 1) * (2 * l + 2))

/-- Whether the slot `t` carries the odd frequency `2k+1`, `k < L`. -/
def oddSlot (L t : ℕ) : Prop := tDist (2 * L) t % 2 = 1 ∧ tDist (2 * L) t / 2 < L

instance (L t : ℕ) : Decidable (oddSlot L t) := by unfold oddSlot; infer_instance

/-- `1` right of the middle, `-1` left of it. -/
def slotSide (L t : ℕ) : ℤ := if 2 * L ≤ t then 1 else -1

/-- The numerators of the angular rows. -/
def rowNum (L f l t : ℕ) : ℤ :=
  let k := tDist (2 * L) t / 2
  match f with
  | 0 => if oddSlot L t then oddCosineInt l k else 0
  | 1 => if oddSlot L t then slotSide L t * tDist (2 * L) t * oddCosineInt l k else 0
  | 2 => if oddSlot L t then -(slotSide L t * tDist (2 * L) t * oddCosineInt l k) else 0
  | 3 => if oddSlot L t then -((tDist (2 * L) t : ℤ) ^ 2 * oddCosineInt l k) else 0
  | 4 => if oddSlot L t then -((tDist (2 * L) t : ℤ) * oddCosineInt l k +
      2 * ∑ j ∈ Ioo k L, (2 * (j : ℤ) + 1) * oddCosineInt l j) else 0
  | 5 => if tDist (2 * L) t = 2 * l + 2 then slotSide L t else 0
  | 6 => if tDist (2 * L) t = 2 * l + 2 then (l + 1 : ℤ) else 0
  | _ => if tDist (2 * L) t = 0 then 2
      else if tDist (2 * L) t % 2 = 0 ∧ tDist (2 * L) t / 2 ≤ l then 2
      else if tDist (2 * L) t = 2 * l + 2 then 1 else 0

/-- The denominators of the angular rows. -/
def rowDen (f l : ℕ) : ℕ :=
  match f with
  | 0 => convDen l
  | 1 => convDen l
  | 2 => convDen l * muDen l
  | 3 => convDen l * muDen l
  | 4 => convDen l * muDen l
  | 5 => 2
  | 6 => 1
  | _ => 2

/-- Every angular energy family has a strictly positive integer denominator, including the fallback
family and angular index zero. -/
theorem rowDen_pos (f l : ℕ) : 0 < rowDen f l := by
  unfold rowDen convDen muDen
  split <;> positivity

/-! ### The rows are the quotients -/

section Values

variable {L : ℕ}

/-- For odd `d`, `2 ⌊d / 2⌋ + 1 = d` in `ℝ`. -/
theorem two_mul_half_add_one {d : ℕ} (h : d % 2 = 1) :
    2 * ((d / 2 : ℕ) : ℝ) + 1 = d := by
  have : 2 * (d / 2) + 1 = d := by omega
  exact_mod_cast this

private theorem conv_cast (l : Fin L) (k : ℕ) (hk : k < L) :
    ((angularConversion L l ⟨k, hk⟩ : ℚ) : ℝ) = (oddCosineInt l k : ℝ) / 4 ^ (2 * (l : ℕ) + 1) :=
  angularConversion_eq_int L l ⟨k, hk⟩

/-- The scalar odd-Legendre cosine row has its exact integer numerator over the conversion
denominator, with half of each positive frequency at either reflected slot. -/
theorem energyFamily_zero (l : Fin L) (t : ℕ) :
    energyFamily L 0 l t = rowNum L 0 l t / rowDen 0 l := by
  simp only [energyFamily, scalarLaurent, rowNum, rowDen, convDen]
  rw [sum_cosLaurent_odd]
  unfold oddSlot
  split_ifs with h
  · rw [conv_cast l _ h.2]
    push_cast
    field_simp
  · simp

/-- The polar derivative sine row is the signed frequency-weighted integer cosine coefficient over
the conversion denominator. -/
theorem energyFamily_one (l : Fin L) (t : ℕ) :
    energyFamily L 1 l t = rowNum L 1 l t / rowDen 1 l := by
  simp only [energyFamily, polarLaurent, rowNum, rowDen, convDen, slotSide]
  rw [sum_sinLaurent_odd]
  unfold oddSlot
  split_ifs with h h'
  · rw [conv_cast l _ h.2]
    simp only [two_mul_half_add_one h.1]
    push_cast
    field_simp
  · rw [conv_cast l _ h.2]
    simp only [two_mul_half_add_one h.1]
    push_cast
    field_simp
  · simp

private theorem muDen_cast (l : Fin L) : (muDen l : ℝ) = 2 * angularMu l := by
  simp only [muDen, angularMu]
  push_cast
  ring

/-- The normalized polar sine row divides its signed frequency-weighted conversion numerator by the
additional angular eigenvalue factor. -/
theorem energyFamily_two (l : Fin L) (t : ℕ) :
    energyFamily L 2 l t = rowNum L 2 l t / rowDen 2 l := by
  have h1 := energyFamily_one l t
  simp only [energyFamily] at h1 ⊢
  rw [h1]
  simp only [rowNum, rowDen]
  have hm : (0 : ℝ) < muDen l := by unfold muDen; positivity
  rw [Nat.cast_mul, ← muDen_cast]
  split_ifs
  · push_cast
    field_simp
  · simp

/-- The polar derivative cosine row uses the negative squared-frequency numerator with the angular
eigenvalue normalization. -/
theorem energyFamily_three (l : Fin L) (t : ℕ) :
    energyFamily L 3 l t = rowNum L 3 l t / rowDen 3 l := by
  simp only [energyFamily, polarDerivLaurent, rowNum, rowDen, convDen]
  rw [sum_cosLaurent_odd]
  unfold oddSlot
  have hm : (0 : ℝ) < muDen l := by unfold muDen; positivity
  split_ifs with h
  · rw [conv_cast l _ h.2]
    simp only [two_mul_half_add_one h.1]
    rw [Nat.cast_mul, ← muDen_cast]
    push_cast
    field_simp
  · simp

/-- The swirl sine row occupies only the two slots at frequency `2*l+2`, with opposite signs and
denominator two. -/
theorem energyFamily_five (l : Fin L) (t : ℕ) :
    energyFamily L 5 l t = rowNum L 5 l t / rowDen 5 l := by
  simp only [energyFamily, swirlLaurent, rowNum, rowDen, slotSide, sinLaurent, tDist]
  have hl := l.isLt
  split_ifs <;> first | omega | contradiction | (push_cast; ring)

/-- The swirl derivative cosine row occupies the two slots at frequency `2*l+2`, each with
coefficient `l+1`. -/
theorem energyFamily_six (l : Fin L) (t : ℕ) :
    energyFamily L 6 l t = rowNum L 6 l t / rowDen 6 l := by
  simp only [energyFamily, swirlDerivLaurent, rowNum, rowDen, cosLaurent_eq_tDist]
  split_ifs <;> first | omega | contradiction | (push_cast; ring)

private theorem polarQuotient_bracket (t j : ℕ) :
    cosLaurent (2 * L) (2 * j + 1) 1 t + ∑ k ∈ range j, cosLaurent (2 * L) (2 * k + 1) 2 t =
      (if tDist (2 * L) t = 2 * j + 1 then 1 / 2 else 0) +
        (if tDist (2 * L) t % 2 = 1 ∧ tDist (2 * L) t / 2 < j then 1 else 0) := by
  simp only [cosLaurent_eq_tDist, show ∀ k : ℕ, 2 * k + 1 ≠ 0 from fun _ ↦ by omega,
    ↓reduceIte]
  congr 1
  split_ifs with h
  · rw [sum_eq_single (tDist (2 * L) t / 2)]
    · rw [ite_eq_left (by omega)]
      norm_num
    · intro k _ hk
      exact ite_eq_right fun he ↦ hk (by omega)
    · intro hn
      exact absurd (mem_range.mpr h.2) hn
  · exact sum_eq_zero fun k hk ↦ ite_eq_right fun he ↦ h ⟨by omega, by
      have := mem_range.mp hk; omega⟩

/-- The polar quotient row has an exact integer numerator consisting of the local frequency term and
twice its higher-frequency tail, over the angular conversion and eigenvalue denominator. -/
theorem energyFamily_four (l : Fin L) (t : ℕ) :
    energyFamily L 4 l t = rowNum L 4 l t / rowDen 4 l := by
  simp only [energyFamily, polarQuotientLaurent, angularConversion_eq_int, rowNum, rowDen,
    convDen, polarQuotient_bracket]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (2 * (j : ℝ) + 1) *
    ((oddCosineInt l j : ℝ) / 4 ^ (2 * (l : ℕ) + 1)) *
    ((if tDist (2 * L) t = 2 * j + 1 then 1 / 2 else 0) +
      (if tDist (2 * L) t % 2 = 1 ∧ tDist (2 * L) t / 2 < j then 1 else 0))) L]
  unfold oddSlot
  set d := tDist (2 * L) t
  set c : ℝ := 4 ^ (2 * (l : ℕ) + 1)
  have hc : 0 < c := by positivity
  have hm : (0 : ℝ) < muDen l := by unfold muDen; positivity
  simp only [mul_add, sum_add_distrib]
  have hA : ∑ j ∈ range L, (2 * (j : ℝ) + 1) * ((oddCosineInt l j : ℝ) / c) *
      (if d = 2 * j + 1 then 1 / 2 else 0) =
      if d % 2 = 1 ∧ d / 2 < L then (d : ℝ) * oddCosineInt l (d / 2) / (2 * c) else 0 := by
    split_ifs with h
    · rw [sum_eq_single (d / 2)]
      · rw [ite_eq_left (by omega), two_mul_half_add_one h.1]
        field_simp
      · intro j _ hj
        rw [ite_eq_right fun he ↦ hj (by omega), mul_zero]
      · intro hn
        exact absurd (mem_range.mpr h.2) hn
    · exact sum_eq_zero fun j hj ↦ by
        rw [ite_eq_right fun he ↦ h ⟨by omega, by have := mem_range.mp hj; omega⟩, mul_zero]
  have hB : ∑ j ∈ range L, (2 * (j : ℝ) + 1) * ((oddCosineInt l j : ℝ) / c) *
      (if d % 2 = 1 ∧ d / 2 < j then 1 else 0) =
      if d % 2 = 1 then (∑ j ∈ Ioo (d / 2) L, (2 * (j : ℝ) + 1) * oddCosineInt l j) / c
      else 0 := by
    split_ifs with h
    · simp only [h, true_and, mul_ite, mul_one, mul_zero]
      rw [← sum_filter, sum_div]
      refine sum_congr ?_ fun j _ ↦ by ring
      ext j
      simp only [mem_filter, mem_range, mem_Ioo]
      omega
    · simp [h]
  rw [hA, hB, Nat.cast_mul, muDen_cast]
  split_ifs with h h'
  · push_cast
    field_simp
    ring
  · exact absurd h.1 h'
  · have he : Ioo (d / 2) L = ∅ := Finset.Ioo_eq_empty (by omega)
    rw [he, sum_empty]
    simp
  · simp

private theorem sum_range_ite_eq (n : ℕ) (g : ℕ → ℕ) (d : ℕ) (c : ℝ)
    (hg : ∀ k₁ k₂, g k₁ = g k₂ → k₁ = k₂) :
    ∑ k ∈ range n, (if d = g k then c else 0) =
      if ∃ k < n, d = g k then c else 0 := by
  split_ifs with h
  · obtain ⟨k₀, hk₀, hd⟩ := h
    rw [sum_eq_single k₀]
    · rw [ite_eq_left hd]
    · intro k _ hk
      rw [ite_eq_right fun he ↦ hk (hg _ _ (he.symm.trans hd))]
    · intro hk; exact absurd (mem_range.mpr hk₀) hk
  · exact sum_eq_zero fun k hk ↦ ite_eq_right fun he ↦ h ⟨k, mem_range.mp hk, he⟩

/-- The swirl quotient row is supported on even frequencies through `2*l+2`: its constant and
interior terms have full weight and its outer pair has half weight. -/
theorem energyFamily_seven (l : Fin L) (t : ℕ) :
    energyFamily L 7 l t = rowNum L 7 l t / rowDen 7 l := by
  simp only [energyFamily, swirlQuotientLaurent, rowNum, rowDen, cosLaurent_eq_tDist,
    sum_add_distrib]
  have h1 : ∀ k : ℕ, (if 2 * k = 0 then (if t = 2 * L then (1 : ℝ) else 0)
      else (if tDist (2 * L) t = 2 * k then 1 / 2 else 0)) =
      (if tDist (2 * L) t = 2 * k then (if k = 0 then 1 else 1 / 2) else 0) := by
    intro k
    unfold tDist
    split_ifs <;> first | rfl | omega
  have h2 : ∀ k : ℕ, (if 2 * k + 2 = 0 then (if t = 2 * L then (1 : ℝ) else 0)
      else (if tDist (2 * L) t = 2 * k + 2 then 1 / 2 else 0)) =
      (if tDist (2 * L) t = 2 * k + 2 then 1 / 2 else 0) := fun k ↦ by
    rw [ite_eq_right (by omega)]
  simp only [h1, h2]
  rw [sum_range_ite_eq _ (fun k ↦ 2 * k + 2) _ _ (fun a b (h : 2 * a + 2 = 2 * b + 2) ↦ by omega)]
  set d := tDist (2 * L) t
  have he : (∃ k < (l : ℕ) + 1, d = 2 * k + 2) ↔ (d % 2 = 0 ∧ 2 ≤ d ∧ d ≤ 2 * l + 2) :=
    ⟨fun ⟨k, hk, hd⟩ ↦ by omega, fun h ↦ ⟨d / 2 - 1, by omega, by omega⟩⟩
  simp only [he]
  have hs : ∑ k ∈ range ((l : ℕ) + 1), (if d = 2 * k then (if k = 0 then (1 : ℝ) else 1 / 2)
      else 0) = if d = 0 then 1 else if d % 2 = 0 ∧ d / 2 ≤ l then 1 / 2 else 0 := by
    by_cases hd : d % 2 = 0 ∧ d / 2 ≤ l
    · rw [sum_eq_single (d / 2)]
      · rw [ite_eq_left (by omega)]
        by_cases h0 : d = 0
        · rw [ite_eq_left (by omega), ite_eq_left h0]
        · rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_left hd]
      · intro k _ hk; rw [ite_eq_right (by omega)]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    · rw [ite_eq_right (by omega), ite_eq_right hd]
      exact sum_eq_zero fun k hk ↦ ite_eq_right fun he ↦ hd ⟨by omega, by
        have := mem_range.mp hk; omega⟩
  rw [hs]
  split_ifs <;> first | omega | (push_cast; norm_num)

/-- **The angular rows.** Every family at every slot is `rowNum / rowDen`. -/
theorem energyFamily_eq_rowNum (f : ℕ) (l : Fin L) (t : ℕ) :
    energyFamily L f l t = rowNum L f l t / rowDen f l :=
  match f with
  | 0 => energyFamily_zero l t
  | 1 => energyFamily_one l t
  | 2 => energyFamily_two l t
  | 3 => energyFamily_three l t
  | 4 => energyFamily_four l t
  | 5 => energyFamily_five l t
  | 6 => energyFamily_six l t
  | _ + 7 => energyFamily_seven l t

end Values

/-! ### Rounding -/

/-- `a / b` rounded to the nearest integer, halves away from zero. -/
def symRound (a : ℤ) (b : ℕ) : ℤ :=
  if 0 ≤ a then (2 * a + b) / (2 * b) else -((2 * -a + b) / (2 * b))

/-- Symmetric rounding of zero by a positive denominator is exact. -/
theorem symRound_zero {b : ℕ} (hb : 0 < b) : symRound 0 b = 0 := by
  rw [symRound, ite_eq_left le_rfl, mul_zero, zero_add]
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- Rounding halves away from zero commutes with negation for every positive denominator, preserving
antisymmetry of sine rows. -/
theorem symRound_neg (a : ℤ) {b : ℕ} (hb : 0 < b) : symRound (-a) b = -symRound a b := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [symRound, symRound, ite_eq_left (by omega), ite_eq_right (by omega), neg_neg]
  · rw [h, neg_zero, symRound_zero hb, neg_zero]
  · rw [symRound, symRound, ite_eq_right (by omega), ite_eq_left (by omega), neg_neg]

private theorem abs_div_sub_round_le (x : ℤ) {b : ℕ} (hb : 0 < b) :
    |(x : ℝ) / b - ((2 * x + b) / (2 * b) : ℤ)| ≤ 1 / 2 := by
  set r : ℤ := (2 * x + b) / (2 * b)
  have h2b : (0 : ℤ) < 2 * b := by omega
  have h1 := Int.emod_nonneg (2 * x + b) h2b.ne'
  have h2 := Int.emod_lt_of_pos (2 * x + b) h2b
  have h3 := Int.mul_ediv_add_emod (2 * x + b) (2 * b)
  have lo : (2 * b * r : ℤ) ≤ 2 * x + b := by linarith
  have hi : 2 * x + b < (2 * b * r : ℤ) + 2 * b := by linarith
  have lo' : (2 * b * r : ℝ) ≤ 2 * x + b := by exact_mod_cast lo
  have hi' : (2 * x + b : ℝ) < 2 * b * r + 2 * b := by exact_mod_cast hi
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [show (x : ℝ) / b - r = (2 * x - 2 * b * r) / (2 * b) by field_simp, abs_div,
    abs_of_pos (show (0 : ℝ) < 2 * b by positivity), div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith

/-- Symmetric integer rounding approximates a quotient by a positive natural denominator within half
a unit, including negative inputs and ties. -/
theorem abs_div_sub_symRound_le (a : ℤ) {b : ℕ} (hb : 0 < b) :
    |(a : ℝ) / b - symRound a b| ≤ 1 / 2 := by
  unfold symRound
  split_ifs with h
  · exact abs_div_sub_round_le a hb
  · have := abs_div_sub_round_le (-a) hb
    rw [show (a : ℝ) / b - ((-((2 * -a + b) / (2 * b)) : ℤ) : ℝ) =
      -((((-a : ℤ)) : ℝ) / b - (((2 * -a + b) / (2 * b) : ℤ) : ℝ)) by push_cast; ring, abs_neg]
    exact this

/-- The kernel entry of family `f`, index `l`, at the slot `t`: `2^{qK}` times the row, rounded. -/
def rowInt (L qK f l t : ℕ) : ℤ := symRound (2 ^ qK * rowNum L f l t) (rowDen f l)

section Rows

variable {L : ℕ}

/-- Each rounded angular numerator differs from the exact energy-family coefficient scaled by `2^qK`
by at most half a unit. -/
theorem abs_rowInt_sub_le (qK f : ℕ) (l : Fin L) (t : ℕ) :
    |(rowInt L qK f l t : ℝ) - 2 ^ qK * energyFamily L f l t| ≤ 1 / 2 := by
  rw [energyFamily_eq_rowNum, abs_sub_comm]
  have := abs_div_sub_symRound_le (2 ^ qK * rowNum L f l t) (rowDen_pos f l)
  push_cast at this
  rwa [mul_div_assoc] at this

private theorem tDist_reflect {t : ℕ} (ht : t ≤ 4 * L) :
    tDist (2 * L) (4 * L - t) = tDist (2 * L) t := by
  unfold tDist
  split_ifs <;> omega

/-- Within the `4*L+1` angular window, reflecting a numerator row about `2*L` multiplies it by the
cosine/sine family sign, including the central position. -/
theorem rowNum_reflect {f : ℕ} (hf : f < 8) (l t : ℕ) (ht : t ≤ 4 * L) :
    rowNum L f l (4 * L - t) = familySign f * rowNum L f l t := by
  by_cases h0 : t = 2 * L
  · subst h0
    have h2 : 4 * L - 2 * L = 2 * L := by omega
    have hd : tDist (2 * L) (2 * L) = 0 := by simp [tDist]
    rw [h2]
    interval_cases f <;> simp [rowNum, oddSlot, familySign, hd]
  · have hd := tDist_reflect ht
    have hs : slotSide L (4 * L - t) = -slotSide L t := by
      unfold slotSide
      split_ifs <;> first | rfl | omega
    interval_cases f <;> simp only [rowNum, oddSlot, familySign, hd, hs] <;> split_ifs <;> ring

/-- Angular numerator rows vanish at positions of the wrong family parity, even outside the nominal
row window. -/
theorem rowNum_parity {f : ℕ} (hf : f < 8) (l t : ℕ) (ht : t % 2 ≠ familyParity f) :
    rowNum L f l t = 0 := by
  have hd : tDist (2 * L) t % 2 = t % 2 := by
    unfold tDist
    split_ifs <;> omega
  unfold familyParity at ht
  interval_cases f <;> norm_num at ht <;> simp only [rowNum, oddSlot] <;> split_ifs <;>
    first | rfl | omega

/-- Symmetric rounding preserves each of the eight angular families' exact signed reflection
symmetry about position `2*L`. -/
theorem rowInt_reflect (qK : ℕ) {f : ℕ} (hf : f < 8) (l t : ℕ) (ht : t ≤ 4 * L) :
    rowInt L qK f l (4 * L - t) = familySign f * rowInt L qK f l t := by
  unfold rowInt
  rw [rowNum_reflect hf l t ht]
  have hs : familySign f = 1 ∨ familySign f = -1 := by
    unfold familySign
    split <;> simp
  rcases hs with h | h
  · rw [h, one_mul, one_mul]
  · rw [h, show (2 : ℤ) ^ qK * (-1 * rowNum L f l t) = -(2 ^ qK * rowNum L f l t) by ring,
      symRound_neg _ (rowDen_pos f l)]
    ring

/-- An exactly zero angular numerator remains zero after scaling and symmetric rounding, since every
family denominator is positive. -/
theorem rowInt_eq_zero (qK f l t : ℕ) (h : rowNum L f l t = 0) : rowInt L qK f l t = 0 := by
  rw [rowInt, h, mul_zero, symRound_zero (rowDen_pos f l)]

/-- **The kernel rows.** Rows packed from `rowInt`, with entries that fit their slots, satisfy
the row and shape hypotheses of the energy kernel. -/
theorem rowsSpec_of_rowInt {K : EnergyKernel} (hL : K.L = L) (qK : ℕ)
    (hrows : ∀ f < 8, ∀ l : Fin L, K.rows f l = biasedPack K.W K.q (rowInt L qK f l))
    (hfit : ∀ f < 8, ∀ l : Fin L, ∀ t < K.q, FitsSlot K.W (rowInt L qK f l t)) :
    K.RowsSpec (L := L) qK ∧ K.Shape L := by
  have hq : K.q = 4 * L + 1 := by rw [EnergyKernel.q, hL]
  have hslot : ∀ f < 8, ∀ l : Fin L, ∀ t < K.q,
      signedSlot K.W t (K.rows f l) = rowInt L qK f l t := fun f hf l t ht ↦ by
    rw [hrows f hf l, signedSlot_biasedPack ht (hfit f hf l t ht)]
  refine ⟨⟨hL, fun f hf l t ht ↦ ?_⟩, ⟨fun f hf l t ht h0 ↦ ?_, fun f hf l t ht hp ↦ ?_,
    fun f hf l t ht ↦ ?_⟩⟩
  · rw [hslot f hf l t ht]
    exact (abs_rowInt_sub_le qK f l t).trans (by norm_num)
  · rw [hslot f hf l t ht]
    refine rowInt_eq_zero qK f l t ?_
    rw [energyFamily_eq_rowNum, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact_mod_cast h0
    · exact absurd h0 (by have := rowDen_pos f l; positivity)
  · rw [hslot f hf l t ht]
    exact rowInt_eq_zero qK f l t (rowNum_parity hf l t hp)
  · rw [hslot f hf l (K.q - 1 - t) (by omega), hslot f hf l t ht,
      show K.q - 1 - t = 4 * L - t by omega]
    exact rowInt_reflect qK hf l t (by omega)

end Rows

end NavierStokes.Nonuniqueness.Determinant
