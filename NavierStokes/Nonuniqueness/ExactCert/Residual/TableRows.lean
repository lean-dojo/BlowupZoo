/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Tables
public import Upstream.SymLean.Numerics.BiasedSlots
public import Upstream.SymLean.Numerics.PackedWordEntry
public import CAS.Numerics.MatrixPositivity
public import CAS.Numerics.SinWeightBounds

/-!
# The rows of the angular tables and their checks

## Motivation

`ThetaTables.Sound` asks that every slot of every stored row is the number it stands for. The
tables for 350 angular modes hold about a million slots. Which finite tests, run by the kernel
on the stored rows, give `Sound`?

## The idea

Each row has a definition in natural-number operations that compiled code evaluates once, when
the module that stores the row is elaborated, and that the kernel can evaluate again.

* A conversion row is `convRowOf`: the numerators come from a table of central binomial
  coefficients, checked against the recurrence. The kernel compares the stored row with the
  definition and checks that every numerator is below half a slot (`convRowBound`).
* A quotient row is `quotRowOf`. Its entries are suffix sums, so comparing with the definition
  would cost a sum for each slot. The kernel checks the recurrence
  `q(s) = q(s+1) + 4 (s+1) c(s+1)` on the stored row instead (`quotRowCheck`), which determines
  it (`signedSlot_of_quotRowCheck`).
* The swirl and identity rows are `swirlRowOf` and `identRowOf`, and the node rows are
  `nodeRowOf`, the words of the trigonometric literal moved to slots of 352 bits. The kernel
  compares the stored rows with these definitions.
* The stored weights are `sinWeightUpper` of the cosine words `cosWord`.

`ThetaTables.sound_of_rowChecks` collects the checks into `Sound`.

## Main results

All for every `L` and `P` and every width (scope: all).

* `conversionNumeratorOf`, `conversionNumeratorOf_eq`: the conversion numerator from a table.
* `convRowOf`, `convRowBound`, `signedSlot_convRowOf`, `convRowOf_lt`.
* `quotRowOf`, `quotRowCheck`, `signedSlot_of_quotRowCheck`, `lt_of_quotRowCheck`.
* `swirlRowOf`, `identRowOf`, `nodeRowOf` with their slots and sizes.
* `cosWord`, `quarterSinWeight_le_sinWeightUpper_cosWord`.
* `ThetaTables.sound_of_rowChecks`: `T.Sound` from the checks.

## Relations

These are the general forms of level 8's `conversionNumeratorFast` (the link is
`conversionNumeratorFast_eq_conversionNumeratorOf`), `conversionRow150`,
`quotientConversionRowCheck`, `signedSlot_of_quotientConversionRowCheck`,
`swirlQuotientLiteral150`, `identityLiteral150`, `thetaCosRow`, `thetaSinRow`, `thetaCosWord`
and `quarterSinWeight_le_sinWeightUpper_thetaCosWord` of `NavierStokes.SpectralProfile`. The
slot lemmas are `CAS.Numerics.signedSlot_packSlots_add_slotBias` and
`CAS.Numerics.signedSlot_packSlots_rebias`.

## What stays open

`quotRowOf` is not proved equal to the quotient numerators. It only produces the stored row,
and the recurrence check of the stored row is what the proof uses.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis Finset NavierStokes.SpectralProfile

/-! ### Conversion rows -/

/-- The conversion numerator over `2^(4L)` from a table `lit` of central binomial coefficients
in slots of `wb` bits, with natural-number operations only. For every `L`, `l` and `j`. -/
def conversionNumeratorOf (wb lit L l j : ℕ) : ℕ :=
  cond (Nat.ble j (l + 1))
    (Nat.mul (Nat.mul (Nat.mul (cond (Nat.beq j 0) 1 2)
      (slot wb (l + 1 + j) lit)) (slot wb (l + 1 - j) lit))
      (Nat.shiftLeft 1 (Nat.sub (Nat.mul 4 L) (Nat.mul 4 (l + 1))))) 0

/-- Level 8's numerator program is the instance with its table of 640-bit slots. -/
theorem conversionNumeratorFast_eq_conversionNumeratorOf (L l j : ℕ) :
    conversionNumeratorFast L l j = conversionNumeratorOf 640 centralBinomLiteral L l j := rfl

/-- If the first `nb` slots of the table are the central binomial coefficients and
`l + 1 + j < nb`, the program gives the conversion numerator `conversionNumerator L l j`. -/
theorem conversionNumeratorOf_eq {wb lit nb L l j : ℕ}
    (hcb : ∀ k < nb, slot wb k lit = centralBinomRec k) (hl : l + 1 + j < nb) :
    conversionNumeratorOf wb lit L l j = conversionNumerator L l j := by
  unfold conversionNumeratorOf conversionNumerator
  by_cases h : j ≤ l + 1
  · rw [show Nat.ble j (l + 1) = true from Nat.ble_eq.mpr h, Bool.cond_true,
      hcb _ hl, hcb _ (by omega), centralBinomRec_eq, centralBinomRec_eq]
    have hs : Nat.shiftLeft 1 ((Nat.mul 4 L).sub (Nat.mul 4 (l + 1))) =
        2 ^ (4 * L - 4 * (l + 1)) := by
      change 1 <<< (4 * L - 4 * (l + 1)) = _
      rw [Nat.shiftLeft_eq, one_mul]
    rw [hs]
    simp only [h, ↓reduceIte, Nat.mul_eq]
    by_cases h0 : j = 0
    · simp [h0]
    · rw [show Nat.beq j 0 = false from
        Bool.eq_false_iff.mpr fun e ↦ h0 (Nat.eq_of_beq_eq_true e)]
      simp [h0]
  · rw [show Nat.ble j (l + 1) = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.ble_eq.mp e),
      Bool.cond_false]
    simp [h]

/-- The biased row `l` of conversion numerators over `2^(4L)`: `L + 1` slots of width `wc`. -/
def convRowOf (wb lit wc L l : ℕ) : ℕ :=
  packSlots wc (L + 1) fun j ↦ conversionNumeratorOf wb lit L l j + slotBias wc

/-- The finite test that every conversion numerator of the row `l` is below `2^w`. -/
def convRowBound (wb lit w L l : ℕ) : Bool :=
  natAll (L + 1) fun j ↦ Nat.blt (conversionNumeratorOf wb lit L l j) (2 ^ w)

/-- If the table holds the central binomial coefficients below `nb > 2 L` and the numerators of
the row `l < L` are below `2^w`, slot `j ≤ L` of the row of width `w + 1` is the conversion
numerator. -/
theorem signedSlot_convRowOf {wb lit nb w L l : ℕ}
    (hcb : ∀ k < nb, slot wb k lit = centralBinomRec k) (hn : 2 * L < nb) (hl : l < L)
    (hall : convRowBound wb lit w L l = true) {j : ℕ} (hj : j < L + 1) :
    signedSlot (w + 1) j (convRowOf wb lit (w + 1) L l) = conversionNumerator L l j := by
  rw [convRowOf, signedSlot_packSlots_add_slotBias
    (fun k hk ↦ Nat.blt_eq.mp (natAll_spec hall hk)) hj,
    conversionNumeratorOf_eq hcb (by omega)]

/-- If the numerators of the row `l` are below `2^w`, the row of width `w + 1` fits its `L + 1`
slots. -/
theorem convRowOf_lt {wb lit w L l : ℕ} (hall : convRowBound wb lit w L l = true) :
    convRowOf wb lit (w + 1) L l < 2 ^ ((w + 1) * (L + 1)) :=
  packSlots_add_slotBias_lt fun _ hk ↦ Nat.blt_eq.mp (natAll_spec hall hk)

/-! ### Quotient rows -/

/-- One step of the suffix sums of a quotient row. From the numerator of `s + 1` and the packed
slots above `s`, it gives the numerator of `s` and the packed slots from `s` on. -/
def quotRowStep (wb lit wq L l s : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let q := acc.1 + 4 * (s + 1) * conversionNumeratorOf wb lit L l (s + 1)
  (q, acc.2 + Nat.shiftLeft (q + slotBias wq) (wq * s))

/-- The suffix sums of a quotient row after `i` steps, from `s = L - 1` downward. -/
def quotRowAux (wb lit wq L l : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i + 1 => quotRowStep wb lit wq L l (L - 1 - i) (quotRowAux wb lit wq L l i)

/-- The biased row `l` of quotient numerators over `2^(4L)`: `L` slots of width `wq`, by the
recurrence `q(s) = q(s+1) + 4 (s+1) c(s+1)` from `q(L) = 0`. Only the stored rows are made with
it; `quotRowCheck` tests them. -/
def quotRowOf (wb lit wq L l : ℕ) : ℕ := (quotRowAux wb lit wq L l L).2

/-- The finite test of a stored quotient row `row` of the index `l`: it fits its `L` slots of
width `wq`, its slots satisfy the suffix recurrence, and its entries are below `qb`. -/
def quotRowCheck (wb lit wq qb L l row : ℕ) : Bool :=
  Nat.blt row (2 ^ (wq * L)) &&
    natAll L fun s ↦
      Nat.beq (slot wq s row)
          (Nat.add (cond (Nat.blt (s + 1) L) (slot wq (s + 1) row) (slotBias wq))
            (Nat.mul (Nat.mul 4 (s + 1)) (conversionNumeratorOf wb lit L l (s + 1)))) &&
        Nat.blt (slot wq s row) (Nat.add (slotBias wq) qb)

/-- A row that passes `quotRowCheck` fits its `L` slots. -/
theorem lt_of_quotRowCheck {wb lit wq qb L l row : ℕ}
    (h : quotRowCheck wb lit wq qb L l row = true) : row < 2 ^ (wq * L) :=
  Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1

/-- **A passing recurrence check determines a quotient row.** If the table holds the central
binomial coefficients below `nb > 2 L` and the row of the index `l < L` passes `quotRowCheck`,
every slot `s < L` is the quotient numerator `quotientConversionNumerator L l s`, and the
numerator is below `qb`. -/
theorem signedSlot_of_quotRowCheck {wb lit nb wq qb L l row : ℕ}
    (hcb : ∀ k < nb, slot wb k lit = centralBinomRec k) (hn : 2 * L < nb) (hl : l < L)
    (h : quotRowCheck wb lit wq qb L l row = true) {s : ℕ} (hs : s < L) :
    signedSlot wq s row = quotientConversionNumerator L l s ∧
      quotientConversionNumerator L l s < qb := by
  have hall := (Bool.and_eq_true_iff.mp h).2
  have hrec : ∀ s < L, slot wq s row =
      (if s + 1 < L then slot wq (s + 1) row else slotBias wq) +
        4 * (s + 1) * conversionNumerator L l (s + 1) ∧
      slot wq s row < slotBias wq + qb := by
    intro s hs
    have h0 := natAll_spec hall hs
    rw [Bool.and_eq_true] at h0
    obtain ⟨h1, h2⟩ := h0
    have h1' := Nat.eq_of_beq_eq_true h1
    have h2' := Nat.blt_eq.mp h2
    rw [conversionNumeratorOf_eq hcb (by omega)] at h1'
    refine ⟨?_, by simpa only [Nat.add_eq] using h2'⟩
    rw [h1', Nat.add_eq, Nat.mul_eq, Nat.mul_eq]
    by_cases hs1 : s + 1 < L
    · rw [show Nat.blt (s + 1) L = true from Nat.blt_eq.mpr hs1, Bool.cond_true,
        ite_eq_left hs1]
    · rw [show Nat.blt (s + 1) L = false from Bool.eq_false_iff.mpr
        fun e ↦ hs1 (Nat.blt_eq.mp e), Bool.cond_false, ite_eq_right hs1]
  have key : ∀ d s, s + d + 1 = L →
      slot wq s row = slotBias wq + quotientConversionNumerator L l s := by
    intro d
    induction d with
    | zero =>
      intro s hsd
      rw [(hrec s (by omega)).1, quotientConversionNumerator_succ (by omega),
        quotientConversionNumerator_of_le (show L ≤ s + 1 by omega), ite_eq_right (by omega)]
      ring
    | succ d ih =>
      intro s hsd
      rw [(hrec s (by omega)).1, quotientConversionNumerator_succ (by omega),
        ite_eq_left (by omega), ih (s + 1) (by omega)]
      ring
  have hs' := key (L - 1 - s) s (by omega)
  have hb := (hrec s hs).2
  refine ⟨?_, by omega⟩
  rw [signedSlot]
  omega

/-! ### Swirl and identity rows -/

/-- The biased row `l` of the swirl quotient weights: `L` slots of 240 bits. -/
def swirlRowOf (L l : ℕ) : ℕ := packSlots 240 L fun t ↦ swirlQuotientWeight l t + slotBias 240

/-- The biased row `l` of the identity: `L` slots of 240 bits. -/
def identRowOf (L l : ℕ) : ℕ := packSlots 240 L fun t ↦ cond (Nat.beq t l) 1 0 + slotBias 240

private theorem swirlQuotientWeight_lt (l t : ℕ) : swirlQuotientWeight l t < 2 ^ 239 := by
  have h : swirlQuotientWeight l t ≤ 2 := by
    unfold swirlQuotientWeight
    split_ifs <;> norm_num
  exact h.trans_lt (by norm_num)

private theorem identEntry_lt (l t : ℕ) : cond (Nat.beq t l) 1 0 < 2 ^ 239 := by
  cases Nat.beq t l <;> norm_num

/-- Slot `t < L` of the swirl row `l` is the swirl quotient weight, for every `L` and `l`. -/
theorem signedSlot_swirlRowOf (L l : ℕ) {t : ℕ} (ht : t < L) :
    signedSlot 240 t (swirlRowOf L l) = swirlQuotientWeight l t :=
  signedSlot_packSlots_add_slotBias (w := 239) (f := swirlQuotientWeight l)
    (fun k _ ↦ swirlQuotientWeight_lt l k) ht

/-- The swirl row `l` fits its `L` slots, for every `L` and `l`. -/
theorem swirlRowOf_lt (L l : ℕ) : swirlRowOf L l < 2 ^ (240 * L) :=
  packSlots_add_slotBias_lt (w := 239) (f := swirlQuotientWeight l)
    fun k _ ↦ swirlQuotientWeight_lt l k

/-- Slot `t < L` of the identity row `l` is `1` for `t = l` and `0` otherwise, for every `L`
and `l`. -/
theorem signedSlot_identRowOf (L l : ℕ) {t : ℕ} (ht : t < L) :
    signedSlot 240 t (identRowOf L l) = if t = l then 1 else 0 := by
  rw [identRowOf, signedSlot_packSlots_add_slotBias (w := 239) (fun k _ ↦ identEntry_lt l k) ht]
  by_cases h : t = l
  · rw [show Nat.beq t l = true from Nat.beq_eq.mpr h, ite_eq_left h]
    simp
  · rw [show Nat.beq t l = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.eq_of_beq_eq_true e),
      ite_eq_right h]
    simp

/-- The identity row `l` fits its `L` slots, for every `L` and `l`. -/
theorem identRowOf_lt (L l : ℕ) : identRowOf L l < 2 ^ (240 * L) :=
  packSlots_add_slotBias_lt (w := 239) (f := fun t ↦ cond (Nat.beq t l) 1 0)
    fun k _ ↦ identEntry_lt l k

/-! ### Node rows -/

/-- The row of the frequency `i` at the nodes `n ≤ P`: the words of `cos` (`b = 0`) or `sin`
(`b = 1`) of the table `lit` of mesh `P`, moved from 64-bit slots to slots of 352 bits. -/
def nodeRowOf (P lit b i : ℕ) : ℕ :=
  packSlots 352 (P + 1) fun n ↦ betaWord P lit b i n + (slotBias 352 - slotBias 64)

/-- Slot `n ≤ P` of a node row is the signed word of index `i n` modulo `4 P`, for every `P`,
every literal and every frequency. -/
theorem signedSlot_nodeRowOf (P lit b i : ℕ) {n : ℕ} (hn : n < P + 1) :
    signedSlot 352 n (nodeRowOf P lit b i) = signedSlot 64 (2 * (i * n % (4 * P)) + b) lit :=
  signedSlot_packSlots_rebias (w₀ := 63) (w := 351) (f := betaWord P lit b i) (by norm_num)
    (fun k _ ↦ betaWord_lt b i k) hn

/-- A node row fits its `P + 1` slots, for every `P`, every literal and every frequency. -/
theorem nodeRowOf_lt (P lit b i : ℕ) : nodeRowOf P lit b i < 2 ^ (352 * (P + 1)) :=
  packSlots_rebias_lt (w₀ := 63) (w := 351) (f := betaWord P lit b i) (by norm_num)
    fun k _ ↦ betaWord_lt b i k

/-! ### Weights -/

/-- The cosine word of index `m` modulo `4 P` of the packed table `lit` of mesh `P`. -/
def cosWord (P lit m : ℕ) : ℕ := slot 64 (2 * (m % (4 * P))) lit

/-- If the literal `lit` holds `trigTable P 62`, every sine weight of the rule with `P` panels
is at most `sinWeightUpper P 100 (cosWord P lit) n` over `P 2^100`. For every `P > 0` and every
node `n`. -/
theorem quarterSinWeight_le_sinWeightUpper_cosWord {P lit : ℕ} (hP : 0 < P)
    (hwords : ∀ k : Fin (4 * P + 1),
      pairedWordEntry (Binary64WordTree.ofPacked 64 (2 * (4 * P + 1)) lit) k = trigTable P 62 k)
    (n : ℕ) :
    quarterSinWeight P n ≤ (sinWeightUpper P 100 (cosWord P lit) n : ℝ) / (P * 2 ^ 100) := by
  apply quarterSinWeight_le_sinWeightUpper P 100 hP (by norm_num)
  have h := abs_quarterSinWeight_sub_pairedWordEntry_le (N := P) (p := 62) hP hwords n
  convert h using 4
  · funext m
    rw [pairedWordEntry_ofPacked, signedSlot, slotBias_succ, cosWord]
    norm_num

/-! ### The tables from their checks -/

variable {L P : ℕ}

/-- **Soundness of tables from kernel checks.** The tables `T` satisfy `T.Sound`, for every `L`
and `P`, if the trigonometric literal holds `trigTable P 62`, a table `blit` holds the central
binomial coefficients below `nb > 2 L`, the conversion rows are `convRowOf` with numerators
below half a slot, the quotient rows pass `quotRowCheck`, the swirl, identity and node rows are
`swirlRowOf`, `identRowOf` and `nodeRowOf`, the weights are `sinWeightUpper` of the cosine
words, and the widths satisfy the twelve inequalities of `Sound`. -/
theorem ThetaTables.sound_of_rowChecks (T : ThetaTables L P) {wb blit nb w : ℕ} (hP : 0 < P)
    (htable : ∀ k : Fin (4 * P + 1),
      pairedWordEntry (Binary64WordTree.ofPacked 64 (2 * (4 * P + 1)) T.lit) k =
        trigTable P 62 k)
    (hcb : ∀ k < nb, slot wb k blit = centralBinomRec k) (hn : 2 * L < nb)
    (hwc : T.wc = w + 1)
    (hconv : ∀ l < L, T.conv l = convRowOf wb blit T.wc L l ∧
      convRowBound wb blit w L l = true)
    (hquot : ∀ l < L, quotRowCheck wb blit T.wq T.qb L l (T.quot l) = true)
    (hswirl : ∀ l < L, T.swirl l = swirlRowOf L l)
    (hident : ∀ l < L, T.ident l = identRowOf L l)
    (hcos : ∀ i < 2 * L + 2, T.cos i = nodeRowOf P T.lit 0 i)
    (hsin : ∀ i < 2 * L + 2, T.sin i = nodeRowOf P T.lit 1 i)
    (hweight : ∀ n < P + 1, T.weight n = sinWeightUpper P 100 (cosWord P T.lit) n)
    (shift_conv : 4 * L < T.wc) (shift_quot : 4 * L < T.wq)
    (fit_conv : 2 * L * (2 ^ 98 * 2 ^ 125) * 2 ^ (4 * L + 1) < 2 ^ T.wc)
    (fit_quot : 2 * L * (2 ^ 98 * 2 ^ 125) * T.qb < 2 ^ T.wq)
    (fit_small : 2 * L * (2 ^ 98 * 2 ^ 125) * 2 < 2 ^ 240)
    (node_conv : 2 * (L + 1) * (T.cb * 2 ^ (T.wc - 1 - 4 * L)) * 2 ^ 63 < 2 ^ 352)
    (node_quot : 2 * L * (T.cb * 2 ^ (T.wq - 1 - 4 * L)) * 2 ^ 63 < 2 ^ 352)
    (node_small : 2 * L * (T.cb * 2 ^ 239) * 2 ^ 63 < 2 ^ 352)
    (bias_conv : T.cb * 2 ^ (T.wc - 1 - 4 * L) ≤ T.bias)
    (bias_quot : T.cb * 2 ^ (T.wq - 1 - 4 * L) ≤ T.bias)
    (bias_small : T.cb * 2 ^ 239 ≤ T.bias) (factor_le : (2 * L + 1) ^ 2 ≤ T.cb) :
    T.Sound where
  pos := hP
  table := htable
  conv_lt := fun l hl ↦ by
    rw [(hconv l hl).1, hwc]
    exact convRowOf_lt (hconv l hl).2
  conv_slot := fun l hl k hk ↦ by
    rw [(hconv l hl).1, hwc]
    exact signedSlot_convRowOf hcb hn hl (hconv l hl).2 hk
  quot_lt := fun l hl ↦ lt_of_quotRowCheck (hquot l hl)
  quot_slot := fun l hl _ hs ↦ (signedSlot_of_quotRowCheck hcb hn hl (hquot l hl) hs).1
  quot_le := fun l hl _ hs ↦ (signedSlot_of_quotRowCheck hcb hn hl (hquot l hl) hs).2.le
  swirl_lt := fun l hl ↦ (hswirl l hl).trans_lt (swirlRowOf_lt L l)
  swirl_slot := fun l hl t ht ↦ by
    rw [hswirl l hl]
    exact signedSlot_swirlRowOf L l ht
  ident_lt := fun l hl ↦ (hident l hl).trans_lt (identRowOf_lt L l)
  ident_slot := fun l hl t ht ↦ by
    rw [hident l hl]
    exact signedSlot_identRowOf L l ht
  cos_lt := fun i hi ↦ (hcos i hi).trans_lt (nodeRowOf_lt P T.lit 0 i)
  cos_slot := fun i hi m hm ↦ by
    rw [hcos i hi]
    exact signedSlot_nodeRowOf P T.lit 0 i hm
  sin_lt := fun i hi ↦ (hsin i hi).trans_lt (nodeRowOf_lt P T.lit 1 i)
  sin_slot := fun i hi m hm ↦ by
    rw [hsin i hi]
    exact signedSlot_nodeRowOf P T.lit 1 i hm
  weight_le := fun m hm ↦ by
    rw [hweight m hm]
    exact quarterSinWeight_le_sinWeightUpper_cosWord hP htable m
  shift_conv := shift_conv
  shift_quot := shift_quot
  fit_conv := fit_conv
  fit_quot := fit_quot
  fit_small := fit_small
  node_conv := node_conv
  node_quot := node_quot
  node_small := node_small
  bias_conv := bias_conv
  bias_quot := bias_quot
  bias_small := bias_small
  factor_le := factor_le

end NavierStokes.Nonuniqueness.Exact.Residual
