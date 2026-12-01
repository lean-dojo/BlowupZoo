/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddRowTests
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddForms

/-!
# What the tests of the rows of the odd conversion tables give

## Motivation

`OddTables.Sound` asks that every slot of every stored row of the odd layout is the number it
stands for. The tables for 150 angular modes hold 90,000 slots. Which finite tests, run by the
kernel on the stored rows, give `Sound`?

## The idea

Each row has a definition or a test in natural-number operations that the kernel can evaluate.

* A conversion row is `oddConvRowOf`: the numerators come from a table of central binomial
  coefficients (`oddConversionNumeratorOf_eq`). The kernel compares the stored row with the
  definition and checks that every numerator is below a power of two (`oddConvRowBound`).
* A quotient row holds suffix sums, so comparing with the definition would cost a sum for each
  slot. The kernel checks the recurrence of the suffix sums on the stored row instead
  (`oddQuotRowCheck`). The recurrence determines the row, by induction from the last slot down
  (`signedSlot_of_oddQuotRowCheck`): the slot `s ≥ 1` is the bias plus twice the suffix sum
  `oddSuffixNumerator L l s`, and the slot `0` is the bias plus the suffix sum from `0`.
* The swirl and identity rows are `oddSwirlRowOf` and `identRowOf`. The kernel compares the
  stored rows with these definitions.

`OddTables.sound_of_rowChecks` collects the checks into `Sound`.

## Main results

All for every `L`, every row index and every width (scope: all).

* `oddConversionNumeratorOf_eq`, `oddConversionNumerator_lt_of_rowBound`,
  `signedSlot_oddConvRowOf`, `oddConvRowOf_lt`: the conversion rows.
* `oddSuffixNumerator`, `oddQuotientNumerator_eq`, `oddSuffixNumerator_of_le`,
  `oddSuffixNumerator_succ`: the suffix sums and their recurrence.
* `lt_of_oddQuotRowCheck`, `signedSlot_of_oddQuotRowCheck`: the quotient rows.
* `signedSlot_oddSwirlRowOf`, `oddSwirlRowOf_lt`: the swirl rows.
* `OddTables.sound_of_rowChecks`: `O.Sound` from the checks.

## Relations

These are the twins of `conversionNumeratorOf_eq`, `signedSlot_convRowOf`,
`signedSlot_of_quotRowCheck`, `signedSlot_swirlRowOf` and `ThetaTables.sound_of_rowChecks` of
`Residual.TableRows`. The tests are in `EigenResidual.OddRowTests`. The slot lemmas are
`CAS.Numerics.signedSlot_packSlots_add_slotBias` and `packSlots_add_slotBias_lt`; the identity
rows use `signedSlot_identRowOf` and `identRowOf_lt` as they are. `EigenResidual.OddSound`
applies the result to the stored tables.

## What stays open

`oddQuotRowOf`, which produced the stored quotient rows, is not proved equal to the quotient
numerators. The recurrence check of the stored rows is what the proof uses.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics Finset NavierStokes.Nonuniqueness.Exact.Residual

/-! ### Conversion rows -/

/-- If the first `nb` slots of the table are the central binomial coefficients and
`l + j + 1 < nb`, the program gives the conversion numerator `oddConversionNumerator L l j`. -/
theorem oddConversionNumeratorOf_eq {wb lit nb L l j : ℕ}
    (hcb : ∀ k < nb, slot wb k lit = centralBinomRec k) (hl : l + j + 1 < nb) :
    oddConversionNumeratorOf wb lit L l j = oddConversionNumerator L l j := by
  unfold oddConversionNumeratorOf oddConversionNumerator oddCosineInt
  by_cases h : j ≤ l
  · rw [show Nat.ble j l = true from Nat.ble_eq.mpr h, Bool.cond_true, hcb _ hl,
      hcb _ (by omega), centralBinomRec_eq, centralBinomRec_eq]
    have hs : Nat.shiftLeft 1 ((Nat.mul 4 L).sub ((Nat.mul 4 l).add 2)) =
        2 ^ (4 * L - 4 * l - 2) := by
      change 1 <<< (4 * L - (4 * l + 2)) = _
      rw [Nat.shiftLeft_eq, one_mul, Nat.sub_sub]
    rw [hs]
    simp only [h, ↓reduceIte, Nat.mul_eq]
  · rw [show Nat.ble j l = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.ble_eq.mp e),
      Bool.cond_false]
    simp [h]

/-- If the table holds the central binomial coefficients below `nb ≥ 2 L` and the row `l < L`
passes the size test with `2^v`, every conversion numerator of the row is below `2^v`. -/
theorem oddConversionNumerator_lt_of_rowBound {wb lit nb v L l : ℕ}
    (hcb : ∀ k < nb, slot wb k lit = centralBinomRec k) (hn : 2 * L ≤ nb) (hl : l < L)
    (hall : oddConvRowBound wb lit v L l = true) {j : ℕ} (hj : j < L) :
    oddConversionNumerator L l j < 2 ^ v := by
  have h := Nat.blt_eq.mp (natAll_spec hall hj)
  rw [oddConversionNumeratorOf_eq hcb (by omega)] at h
  exact h

/-- If the table holds the central binomial coefficients below `nb ≥ 2 L` and the numerators
of the row `l < L` are below `2^v` with `v ≤ w`, slot `j < L` of the row of width `w + 1` is
the conversion numerator. -/
theorem signedSlot_oddConvRowOf {wb lit nb w v L l : ℕ}
    (hcb : ∀ k < nb, slot wb k lit = centralBinomRec k) (hn : 2 * L ≤ nb) (hl : l < L)
    (hv : v ≤ w) (hall : oddConvRowBound wb lit v L l = true) {j : ℕ} (hj : j < L) :
    signedSlot (w + 1) j (oddConvRowOf wb lit (w + 1) L l) = oddConversionNumerator L l j := by
  have hf : ∀ k < L, oddConversionNumeratorOf wb lit L l k < 2 ^ w := fun k hk ↦
    (Nat.blt_eq.mp (natAll_spec hall hk)).trans_le (Nat.pow_le_pow_right Nat.two_pos hv)
  rw [oddConvRowOf, signedSlot_packSlots_add_slotBias hf hj,
    oddConversionNumeratorOf_eq hcb (by omega)]

/-- If the numerators of the row `l` are below `2^v` with `v ≤ w`, the row of width `w + 1`
fits its `L` slots. -/
theorem oddConvRowOf_lt {wb lit w v L l : ℕ} (hv : v ≤ w)
    (hall : oddConvRowBound wb lit v L l = true) :
    oddConvRowOf wb lit (w + 1) L l < 2 ^ ((w + 1) * L) :=
  packSlots_add_slotBias_lt (f := oddConversionNumeratorOf wb lit L l) fun _ hk ↦
    (Nat.blt_eq.mp (natAll_spec hall hk)).trans_le (Nat.pow_le_pow_right Nat.two_pos hv)

/-! ### Quotient rows -/

/-- The suffix sum of a row of the odd layout: the sum of `(2j+1)` times the conversion
numerators over `s ≤ j < L`. -/
def oddSuffixNumerator (L l s : ℕ) : ℕ :=
  ∑ j ∈ range L, if s ≤ j then (2 * j + 1) * oddConversionNumerator L l j else 0

/-- The quotient numerator is the suffix sum for `s = 0` and twice the suffix sum otherwise,
for every `L`, `l` and `s`. -/
theorem oddQuotientNumerator_eq (L l s : ℕ) :
    oddQuotientNumerator L l s = (if s = 0 then 1 else 2) * oddSuffixNumerator L l s := rfl

/-- The suffix sum vanishes from `L` on. -/
theorem oddSuffixNumerator_of_le {L l s : ℕ} (h : L ≤ s) : oddSuffixNumerator L l s = 0 := by
  unfold oddSuffixNumerator
  refine sum_eq_zero fun j hj ↦ ?_
  have hj' := mem_range.mp hj
  exact ite_eq_right (show ¬s ≤ j by omega)

/-- The recurrence of the suffix sums: for `s < L` the sum from `s` is the sum from `s + 1`
plus the term of `s`. -/
theorem oddSuffixNumerator_succ {L l s : ℕ} (hs : s < L) :
    oddSuffixNumerator L l s =
      oddSuffixNumerator L l (s + 1) + (2 * s + 1) * oddConversionNumerator L l s := by
  unfold oddSuffixNumerator
  have h : ∀ j ∈ range L,
      (if s ≤ j then (2 * j + 1) * oddConversionNumerator L l j else 0) =
        (if s + 1 ≤ j then (2 * j + 1) * oddConversionNumerator L l j else 0) +
          if j = s then (2 * j + 1) * oddConversionNumerator L l j else 0 := by
    intro j _
    by_cases h1 : s + 1 ≤ j
    · rw [ite_eq_left h1, ite_eq_left (show s ≤ j by omega),
        ite_eq_right (show ¬j = s by omega), add_zero]
    · by_cases h2 : j = s
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (show s ≤ j by omega), zero_add]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (show ¬s ≤ j by omega), add_zero]
  rw [sum_congr rfl h, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr hs)]

/-- A choice on the Boolean test `s = 0` is the choice on the proposition. -/
private theorem cond_beq_zero (s a b : ℕ) :
    cond (Nat.beq s 0) a b = if s = 0 then a else b := by
  by_cases h : s = 0
  · rw [show Nat.beq s 0 = true from Nat.beq_eq.mpr h, Bool.cond_true, ite_eq_left h]
  · rw [show Nat.beq s 0 = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.eq_of_beq_eq_true e),
      Bool.cond_false, ite_eq_right h]

/-- A choice on the Boolean test `a < b` is the choice on the proposition. -/
private theorem cond_blt (a b x y : ℕ) :
    cond (Nat.blt a b) x y = if a < b then x else y := by
  by_cases h : a < b
  · rw [show Nat.blt a b = true from Nat.blt_eq.mpr h, Bool.cond_true, ite_eq_left h]
  · rw [show Nat.blt a b = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.blt_eq.mp e),
      Bool.cond_false, ite_eq_right h]

/-- A row that passes `oddQuotRowCheck` fits its `L` slots. -/
theorem lt_of_oddQuotRowCheck {wb lit wq qb L l row : ℕ}
    (h : oddQuotRowCheck wb lit wq qb L l row = true) : row < 2 ^ (wq * L) :=
  Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1

/-- **A passing recurrence check determines a quotient row of the odd layout.** If the table
holds the central binomial coefficients below `nb ≥ 2 L` and the row of the index `l < L`
passes `oddQuotRowCheck`, every slot `s < L` is the quotient numerator
`oddQuotientNumerator L l s`, and the numerator is below `qb`. -/
theorem signedSlot_of_oddQuotRowCheck {wb lit nb wq qb L l row : ℕ}
    (hcb : ∀ k < nb, slot wb k lit = centralBinomRec k) (hn : 2 * L ≤ nb) (hl : l < L)
    (h : oddQuotRowCheck wb lit wq qb L l row = true) {s : ℕ} (hs : s < L) :
    signedSlot wq s row = oddQuotientNumerator L l s ∧ oddQuotientNumerator L l s < qb := by
  have hall := (Bool.and_eq_true_iff.mp h).2
  have hrec : ∀ s < L, (if s = 0 then 2 else 1) * slot wq s row =
      (if s + 1 < L then slot wq (s + 1) row else slotBias wq) +
          (if s = 0 then slotBias wq else 0) +
        2 * ((2 * s + 1) * oddConversionNumerator L l s) ∧
      slot wq s row < slotBias wq + qb := by
    intro s hs
    have h0 := natAll_spec hall hs
    rw [Bool.and_eq_true] at h0
    obtain ⟨h1, h2⟩ := h0
    have h1' := Nat.eq_of_beq_eq_true h1
    have h2' := Nat.blt_eq.mp h2
    rw [oddConversionNumeratorOf_eq hcb (by omega)] at h1'
    simp only [Nat.add_eq, Nat.mul_eq] at h1'
    rw [cond_beq_zero, cond_beq_zero, cond_blt] at h1'
    exact ⟨h1', by simpa only [Nat.add_eq] using h2'⟩
  have key : ∀ d t, t + d = L → 1 ≤ t →
      (if t < L then slot wq t row else slotBias wq) =
        slotBias wq + 2 * oddSuffixNumerator L l t := by
    intro d
    induction d with
    | zero =>
      intro t htd _
      rw [ite_eq_right (show ¬t < L by omega), oddSuffixNumerator_of_le (show L ≤ t by omega),
        mul_zero, add_zero]
    | succ d ih =>
      intro t htd ht
      have ht0 : ¬t = 0 := by omega
      have hr := (hrec t (by omega)).1
      rw [ite_eq_right ht0, ite_eq_right ht0, ih (t + 1) (by omega) (by omega)] at hr
      rw [ite_eq_left (show t < L by omega), oddSuffixNumerator_succ (show t < L by omega)]
      omega
  have hr := (hrec s hs).1
  rw [key (L - (s + 1)) (s + 1) (by omega) (by omega)] at hr
  have hq : slot wq s row = slotBias wq + oddQuotientNumerator L l s := by
    rw [oddQuotientNumerator_eq, oddSuffixNumerator_succ hs]
    by_cases h0 : s = 0
    · rw [ite_eq_left h0, ite_eq_left h0] at hr
      rw [ite_eq_left h0]
      omega
    · rw [ite_eq_right h0, ite_eq_right h0] at hr
      rw [ite_eq_right h0]
      omega
  have hb := (hrec s hs).2
  refine ⟨?_, by omega⟩
  rw [signedSlot]
  omega

/-! ### Swirl rows -/

/-- An entry of a swirl row, `2` or `0`, fits a slot. -/
private theorem oddSwirlEntry_lt (l t : ℕ) : cond (Nat.ble t l) 2 0 < 2 ^ 239 := by
  cases Nat.ble t l <;> norm_num

/-- Slot `t < L` of the swirl row `l` of the odd layout is `2` for `t ≤ l` and `0` otherwise,
for every `L` and `l`. -/
theorem signedSlot_oddSwirlRowOf (L l : ℕ) {t : ℕ} (ht : t < L) :
    signedSlot 240 t (oddSwirlRowOf L l) = if t ≤ l then 2 else 0 := by
  rw [oddSwirlRowOf,
    signedSlot_packSlots_add_slotBias (w := 239) (fun k _ ↦ oddSwirlEntry_lt l k) ht]
  by_cases h : t ≤ l
  · rw [show Nat.ble t l = true from Nat.ble_eq.mpr h, ite_eq_left h]
    simp
  · rw [show Nat.ble t l = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.ble_eq.mp e),
      ite_eq_right h]
    simp

/-- The swirl row `l` of the odd layout fits its `L` slots, for every `L` and `l`. -/
theorem oddSwirlRowOf_lt (L l : ℕ) : oddSwirlRowOf L l < 2 ^ (240 * L) :=
  packSlots_add_slotBias_lt (w := 239) (f := fun t ↦ cond (Nat.ble t l) 2 0)
    fun k _ ↦ oddSwirlEntry_lt l k

/-! ### The tables from their checks -/

/-- **Soundness of the odd conversion tables from kernel checks.** The tables `O` satisfy
`O.Sound`, for every `L`, if a table `blit` holds the central binomial coefficients below
`nb ≥ 2 L`, the conversion rows are `oddConvRowOf` with numerators below `2^v`, where `v + 1`
is at most the width of a slot, the quotient rows pass `oddQuotRowCheck`, and the swirl and
identity rows are `oddSwirlRowOf` and `identRowOf`. -/
theorem OddTables.sound_of_rowChecks {L : ℕ} (O : OddTables L) {wb blit nb w v qb : ℕ}
    (hcb : ∀ k < nb, slot wb k blit = centralBinomRec k) (hn : 2 * L ≤ nb)
    (hwc : O.wc = w + 1) (hv : v ≤ w)
    (hconv : ∀ l < L, O.conv l = oddConvRowOf wb blit O.wc L l ∧
      oddConvRowBound wb blit v L l = true)
    (hquot : ∀ l < L, oddQuotRowCheck wb blit O.wq qb L l (O.quot l) = true)
    (hswirl : ∀ l < L, O.swirl l = oddSwirlRowOf L l)
    (hident : ∀ l < L, O.ident l = identRowOf L l) : O.Sound where
  conv_lt := fun l hl ↦ by
    rw [(hconv l hl).1, hwc]
    exact oddConvRowOf_lt hv (hconv l hl).2
  conv_slot := fun l hl k hk ↦ by
    rw [(hconv l hl).1, hwc]
    exact signedSlot_oddConvRowOf hcb hn hl hv (hconv l hl).2 hk
  quot_lt := fun l hl ↦ lt_of_oddQuotRowCheck (hquot l hl)
  quot_slot := fun l hl _ hs ↦ (signedSlot_of_oddQuotRowCheck hcb hn hl (hquot l hl) hs).1
  swirl_lt := fun l hl ↦ (hswirl l hl).trans_lt (oddSwirlRowOf_lt L l)
  swirl_slot := fun l hl t ht ↦ by
    rw [hswirl l hl]
    exact signedSlot_oddSwirlRowOf L l ht
  ident_lt := fun l hl ↦ (hident l hl).trans_lt (identRowOf_lt L l)
  ident_slot := fun l hl t ht ↦ by
    rw [hident l hl]
    exact signedSlot_identRowOf L l ht

end NavierStokes.Nonuniqueness.Exact.EigenResidual
