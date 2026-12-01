/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.AngularConversionRows
public import PDE.Analysis.SpecialFunctions.Trigonometric.QuotientWeightParity
public import CAS.Numerics.MatrixPositivity

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.AngularConversionRows -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# Conversion rows of the angular quotient families

The angular parts of the factor tables with a quotient by `sin θ` (`ResidualFactorModes`)
regroup by the frequencies of the result. For the radial and polar tables the coefficient of the
odd frequency `2s + 1` is `Σ_{j>s} 4j conversionNumerator L l j` over `2 ^ (4L)`
(`quotientConversionNumerator`; `sum_conversion_derivModes_divSinModes`,
`sum_conversion_two_mul_divSinModes`), and for the swirl mode `2l + 1` the coefficient of the
even frequency `2t` is `1`, `2` or `0` (`swirlQuotientWeight`; `divSinModes_swirl_eq`).

For `L = 150` the quotient numerators are stored in `150` rows of `150` biased slots of `856`
bits (`quotientConversionLiteral150`), the swirl weights and the identity in slots of `240` bits
(`swirlQuotientLiteral150`, `identityLiteral150`): the conversion rows of the second stage of
`factorRow` for the quotient families and for the single modes. The stored quotient rows are
checked by the suffix recurrence `q(s) = q(s + 1) + 4 (s + 1) conversionNumerator l (s + 1)`
(`quotientConversionRowCheck`), which determines them (`signedSlot_of_quotientConversionRowCheck`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset

/-- The numerator of the coefficient of `cos ((2s+1) θ)` in the quotient by `sin θ` of the polar
series `l`: `Σ_{j>s} 4j conversionNumerator L l j`. -/
def quotientConversionNumerator (L l s : ℕ) : ℕ :=
  ∑ j ∈ range (L + 1), if s < j then 4 * j * conversionNumerator L l j else 0

/-- The coefficient of `cos (2tθ)` in `sin ((2l+1) θ) / sin θ`. -/
def swirlQuotientWeight (l t : ℕ) : ℕ := if t = 0 then 1 else if t ≤ l then 2 else 0

private theorem sum_conversion_quotient {L : ℕ} (l : Fin L) (g : ℕ → ℝ) :
    ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) * (2 * (j : ℝ) *
        ∑ n ∈ range (2 * j), (trigQuotientWeight n (2 * j) : ℝ) * g n) =
      ∑ s ∈ range L, (quotientConversionNumerator L l s : ℝ) / 2 ^ (4 * L) * g (2 * s + 1) := by
  rw [sum_mul_two_mul_quotient_even (fun j ↦ (conversionNumerator L l j : ℝ) / 2 ^ (4 * L)) g]
  refine sum_congr rfl fun s _ ↦ ?_
  congr 1
  rw [quotientConversionNumerator, Nat.cast_sum, sum_div,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ ((if s < j then 4 * j * conversionNumerator L l j
      else 0 : ℕ) : ℝ) / 2 ^ (4 * L))]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> push_cast <;> ring

/-- The radial quotient families: `Σ_j c_j (derivModes (divSinModes Y)) 0 (2j)` regrouped by the
odd frequencies. -/
theorem sum_conversion_derivModes_divSinModes {L : ℕ} (l : Fin L) (Y : Fin 2 → ℕ → ℝ) :
    ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
        (derivModes (divSinModes Y)) 0 (2 * j) =
      -∑ s ∈ range L, (quotientConversionNumerator L l s : ℝ) / 2 ^ (4 * L) * Y 0 (2 * s + 1) := by
  rw [← sum_conversion_quotient l (Y 0), ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [derivModes, divSinModes, Fin.isValue, ↓reduceIte, one_ne_zero]
  push_cast
  ring

/-- The polar quotient families: `Σ_j c_j 2j (divSinModes Y) 1 (2j)` regrouped by the odd
frequencies. -/
theorem sum_conversion_two_mul_divSinModes {L : ℕ} (l : Fin L) (Y : Fin 2 → ℕ → ℝ) :
    ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
        (2 * (j : ℝ) * (divSinModes Y) 1 (2 * j)) =
      ∑ s ∈ range L, (quotientConversionNumerator L l s : ℝ) / 2 ^ (4 * L) * Y 0 (2 * s + 1) := by
  rw [← sum_conversion_quotient l (Y 0)]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [divSinModes, Fin.isValue, one_ne_zero, ↓reduceIte]

/-- The swirl quotient families: `(divSinModes Y) 1 (2l+1)` regrouped by the even frequencies. -/
theorem divSinModes_swirl_eq {L : ℕ} (l : Fin L) (Y : Fin 2 → ℕ → ℝ) :
    (divSinModes Y) 1 (2 * l + 1) =
      ∑ t ∈ range L, (swirlQuotientWeight l t : ℝ) * Y 0 (2 * t) := by
  simp only [divSinModes, Fin.isValue, one_ne_zero, ↓reduceIte]
  rw [sum_quotient_odd_eq l.isLt]
  refine sum_congr rfl fun t _ ↦ ?_
  unfold swirlQuotientWeight
  split_ifs <;> simp

/-- The quotient-conversion numerator vanishes at angular indices from `L` onward. -/
theorem quotientConversionNumerator_of_le {L l s : ℕ} (hs : L ≤ s) :
    quotientConversionNumerator L l s = 0 :=
  sum_eq_zero fun j hj ↦ by
    have := mem_range.mp hj
    rw [ite_eq_right_iff]
    intro h
    omega

/-- A quotient-conversion numerator equals the next suffix numerator plus `4(s+1)` times the next
conversion coefficient. -/
theorem quotientConversionNumerator_succ {L l s : ℕ} (hs : s < L) :
    quotientConversionNumerator L l s =
      quotientConversionNumerator L l (s + 1) + 4 * (s + 1) * conversionNumerator L l (s + 1) := by
  unfold quotientConversionNumerator
  rw [← sum_erase_add _ _ (mem_range.mpr (show s + 1 < L + 1 by omega)),
    ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  congr 1
  rw [← sum_erase_add (range (L + 1)) (fun j ↦ if s + 1 < j then 4 * j * conversionNumerator L l j
    else 0) (mem_range.mpr (show s + 1 < L + 1 by omega)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), add_zero]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := (mem_erase.mp hj).1
  by_cases h : s + 1 < j
  · simp only [h, show s < j by omega, ↓reduceIte]
  · simp only [h, show ¬ s < j by omega, ↓reduceIte]

/-! ### Stored rows for `L = 150` -/

/-- The quotient numerator by its definition, natural-number operations only. -/
def quotientConversionNumeratorFast (l s : ℕ) : ℕ :=
  natSum 151 fun j ↦ cond (Nat.blt s j) (Nat.mul (Nat.mul 4 j) (conversionNumeratorFast 150 l j)) 0

/-- The quotient numerators of the polar series `l < 150` in one literal, rows of `150` biased
slots of `856` bits. -/
def quotientConversionLiteral150 : ℕ :=
  nat_literal% (packSlots (856 * 150) 150 fun l ↦ packSlots 856 150 fun s ↦
    Nat.add (quotientConversionNumeratorFast l s) (slotBias 856))

/-- Row `l` of the stored quotient numerators. -/
def quotientConversionRow150 (l : ℕ) : ℕ := slot (856 * 150) l quotientConversionLiteral150

/-- The bound `2 ^ 618` of the quotient numerators. -/
def quotientConversionBound : ℕ := 2 ^ 618

/-- The suffix recurrence of the stored row `l` and the bound `2 ^ 618` of its entries. -/
def quotientConversionRowCheck (l : ℕ) : Bool :=
  natAll 150 fun s ↦
    Nat.beq (slot 856 s (quotientConversionRow150 l))
        (Nat.add (cond (Nat.blt (s + 1) 150) (slot 856 (s + 1) (quotientConversionRow150 l))
          (slotBias 856)) (Nat.mul (Nat.mul 4 (s + 1)) (conversionNumeratorFast 150 l (s + 1)))) &&
      Nat.blt (slot 856 s (quotientConversionRow150 l))
        (Nat.add (slotBias 856) quotientConversionBound)

/-- The swirl weights `swirlQuotientWeight l t`, rows `l < 150` of `150` biased slots of `240`
bits. -/
def swirlQuotientLiteral150 : ℕ :=
  nat_literal% (packSlots (240 * 150) 150 fun l ↦ packSlots 240 150 fun t ↦
    Nat.add (swirlQuotientWeight l t) (slotBias 240))

/-- The identity, rows `l < 150` of `150` biased slots of `240` bits. -/
def identityLiteral150 : ℕ :=
  nat_literal% (packSlots (240 * 150) 150 fun l ↦ packSlots 240 150 fun t ↦
    Nat.add (cond (Nat.beq t l) 1 0) (slotBias 240))

/-- A passing recurrence check of row `l` determines the row: every slot is the quotient numerator
over the bias, and below `2 ^ 618`. -/
theorem signedSlot_of_quotientConversionRowCheck
    (hcb : ∀ n < 303, slot 640 n centralBinomLiteral = centralBinomRec n) {l : ℕ} (hl : l < 150)
    (h : quotientConversionRowCheck l = true) {s : ℕ} (hs : s < 150) :
    signedSlot 856 s (quotientConversionRow150 l) = quotientConversionNumerator 150 l s ∧
      quotientConversionNumerator 150 l s < quotientConversionBound := by
  set r := quotientConversionRow150 l
  have hrec : ∀ s < 150, slot 856 s r = (if s + 1 < 150 then slot 856 (s + 1) r else slotBias 856) +
      4 * (s + 1) * conversionNumerator 150 l (s + 1) ∧
        slot 856 s r < slotBias 856 + quotientConversionBound := by
    intro s hs
    have h0 := natAll_spec h hs
    rw [Bool.and_eq_true] at h0
    obtain ⟨h1, h2⟩ := h0
    have h1' := Nat.eq_of_beq_eq_true h1
    have h2' := Nat.blt_eq.mp h2
    rw [conversionNumeratorFast_eq hcb (by omega)] at h1'
    refine ⟨?_, by simpa only [Nat.add_eq] using h2'⟩
    rw [h1', Nat.add_eq, Nat.mul_eq, Nat.mul_eq]
    by_cases hs1 : s + 1 < 150
    · rw [show Nat.blt (s + 1) 150 = true from Nat.blt_eq.mpr hs1, Bool.cond_true,
        ite_eq_left_iff.mpr (fun h ↦ absurd hs1 h)]
    · rw [show Nat.blt (s + 1) 150 = false from Bool.eq_false_iff.mpr
        fun e ↦ hs1 (Nat.blt_eq.mp e), Bool.cond_false, ite_eq_right_iff.mpr (fun h ↦ absurd h hs1)]
  have key : ∀ k ≤ 149, slot 856 (149 - k) r = slotBias 856 +
      quotientConversionNumerator 150 l (149 - k) := by
    intro k hk
    induction k with
    | zero =>
      rw [(hrec 149 (by norm_num)).1, quotientConversionNumerator_succ (by norm_num),
        quotientConversionNumerator_of_le (le_refl 150)]
      simp
    | succ k ih =>
      have e : 149 - k = (149 - (k + 1)) + 1 := by omega
      rw [(hrec (149 - (k + 1)) (by omega)).1, quotientConversionNumerator_succ (by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), ← e, ih (by omega), e]
      ring
  have hs' := key (149 - s) (by omega)
  rw [show 149 - (149 - s) = s by omega] at hs'
  have hb := (hrec s hs).2
  refine ⟨?_, by omega⟩
  rw [signedSlot, hs']
  push_cast
  ring

end NavierStokes.SpectralProfile
