/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.OddLaurent
public import NavierStokes.Nonuniqueness.Exact.Transport.RowPrograms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The coefficient rows of the odd class from sound conversion tables

## Motivation

The coefficient rows of the program of the eigenfunction are packed rows `oddLamRowOf`, computed
from stored conversion rows by natural-number operations. Do their signed slots hold the rounded
Laurent coefficients `oddLaurentCoeffInt` of the odd class, and how large are they?

## The idea

For sound conversion tables (`OddTables.Sound`) the slots of the conversion and quotient rows
are the numerators `oddConversionNumerator`, `oddQuotientNumerator`, and a quotient row has no
slot past its `L` slots, where the quotient numerator vanishes. So the numerator that the
program reads is `oddCosNumer` at every frequency up to `2L`, the rounded quotient is
`oddLaurentCoeffNat`, and a row whose coefficients are tested to be below `2^b`, with `b` below
the width of the slots, has the signed slots `oddLaurentCoeffInt`.

## Main results

All for every number of columns `L`, all sound tables, every window `T ≤ 2L`, every scale and
every slot width (scope: all).

* `oddCosNumerOf_eq`, `oddLaurentCoeffOf_eq`: the numerators and the rounded coefficients read
  from the rows.
* `signedSlot_oddLamRowOf`: the signed slots of a row that passes `oddLamBoundOf`.
* `natAbs_signedSlot_oddLamRowOf_le`, `oddLamRowOf_lt`: the size of the slots and of the row.
* `LaurentKernel.oddLamRows_of_rows`: a program whose coefficient rows are these rows has
  `OddLamRows`.

## Relations

These are the twins of `cosNumerOf_eq`, `laurentCoeffOf_eq`, `lamRowSpec_lt`,
`lamVal_of_lamRowSpec` and `natAbs_lamVal_le` (`Profile/FiniteRank/Laurent/DataSpec.lean`), for
any sound tables in place of the stored rows of 150 modes. The programs are `oddCosNumerOf`,
`oddLaurentCoeffOf`, `oddLaurentSlotOf`, `oddLamRowOf`, `oddLamBoundOf`
(`Exact/Transport/RowPrograms.lean`); the tables are `OddTables`, `OddTables.Sound`
(`ExactCert/EigenResidual/`), sound for the stored rows by `oddTables_sound`. The instance for
the November rows is in `Exact/Transport/NovemberOddBridge.lean`.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Exact.EigenResidual (OddTables oddConversionNumerator
  oddQuotientNumerator)

/-- Two equal natural numbers pass `Nat.beq`. -/
private theorem nat_beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  rw [h]
  exact Nat.beq_refl b

/-- A natural number whose signed distance to the bias is a natural number is the bias plus
that number. -/
private theorem sub_bias_of_cast {w s n : ℕ} (h : (s : ℤ) - (slotBias w : ℕ) = n) :
    s - slotBias w = n := by
  omega

variable {L : ℕ} {O : OddTables L}

/-- **The numerators read from sound conversion rows** are those of the odd class, at every
frequency up to `2L`, for every kind and every column. -/
theorem oddCosNumerOf_eq (hO : O.Sound) {l : ℕ} (hl : l < L) (κ : ℕ) {f : ℕ}
    (hf : f ≤ 2 * L) :
    oddCosNumerOf O.wc O.wq (O.conv l) (O.quot l) κ l f = oddCosNumer L κ l f := by
  have hc : ∀ k : ℕ, k < L →
      slot O.wc k (O.conv l) - slotBias O.wc = oddConversionNumerator L l k := by
    intro k hk
    have h := hO.conv_slot l hl k hk
    unfold signedSlot at h
    exact sub_bias_of_cast h
  have hq : ∀ s : ℕ, s ≤ L →
      slot O.wq s (O.quot l) - slotBias O.wq = oddQuotientNumerator L l s := by
    intro s hs
    rcases Nat.lt_or_ge s L with hsL | hsL
    · have h := hO.quot_slot l hl s hsL
      unfold signedSlot at h
      exact sub_bias_of_cast h
    · rw [slot_eq_zero_of_lt (hO.quot_lt l hl) hsL, Nat.zero_sub,
        oddQuotientNumerator_eq_zero hsL]
  have h0 : ∀ f : ℕ, f ≤ 2 * L → (cond (Nat.beq (f % 2) 1)
      (Nat.sub (slot O.wc (f / 2) (O.conv l)) (slotBias O.wc)) 0) =
      if f % 2 = 1 then oddConversionNumerator L l (f / 2) else 0 := by
    intro f hf
    by_cases h : f % 2 = 1
    · rw [nat_beq_of_eq h, Bool.cond_true, ite_eq_left h, Nat.sub_eq, hc _ (by omega)]
    · rw [show Nat.beq _ _ = false from beq_false_of_ne h, Bool.cond_false, ite_eq_right h]
  have h1 : ∀ f : ℕ, f ≤ 2 * L → (cond (Nat.beq (f % 2) 0)
      (Nat.sub (slot O.wq (f / 2) (O.quot l)) (slotBias O.wq)) 0) =
      if f % 2 = 0 then oddQuotientNumerator L l (f / 2) else 0 := by
    intro f hf
    by_cases h : f % 2 = 0
    · rw [nat_beq_of_eq h, Bool.cond_true, ite_eq_left h, Nat.sub_eq, hq _ (by omega)]
    · rw [show Nat.beq _ _ = false from beq_false_of_ne h, Bool.cond_false, ite_eq_right h]
  -- each case reduces the chain of `cond` of `oddCosNumerOf` and the `match` of `oddCosNumer`
  -- at its kind, as level 8's `cosNumerOf_eq` does for a `match` on both sides
  match κ with
  | 0 => exact h0 f hf
  | 1 => exact h1 f hf
  | 2 => exact h1 f hf
  | 3 =>
    change (cond (Nat.beq (f % 2) 1) (Nat.mul (Nat.mul f f)
      (Nat.sub (slot O.wc (f / 2) (O.conv l)) (slotBias O.wc))) 0) =
      if f % 2 = 1 then f ^ 2 * oddConversionNumerator L l (f / 2) else 0
    by_cases h : f % 2 = 1
    · rw [nat_beq_of_eq h, Bool.cond_true, ite_eq_left h, Nat.sub_eq, hc _ (by omega)]
      simp only [Nat.mul_eq, sq]
    · rw [show Nat.beq _ _ = false from beq_false_of_ne h, Bool.cond_false, ite_eq_right h]
  | 4 =>
    change (cond (Nat.beq f (2 * l + 2)) (2 * l + 2) 0) = if f = 2 * l + 2 then 2 * l + 2 else 0
    by_cases h : f = 2 * l + 2
    · rw [nat_beq_of_eq h, Bool.cond_true, ite_eq_left h]
    · rw [show Nat.beq _ _ = false from beq_false_of_ne h, Bool.cond_false, ite_eq_right h]
  | κ + 5 =>
    change (cond (Nat.beq (f % 2) 1 && Nat.ble (f / 2) l) 2 0) =
      if f % 2 = 1 ∧ f / 2 ≤ l then 2 else 0
    by_cases h : f % 2 = 1 ∧ f / 2 ≤ l
    · have hb : (Nat.beq (f % 2) 1 && Nat.ble (f / 2) l) = true := by
        rw [Bool.and_eq_true]
        exact ⟨nat_beq_of_eq h.1, Nat.ble_eq_true_of_le h.2⟩
      rw [hb, Bool.cond_true, ite_eq_left h]
    · have hb : (Nat.beq (f % 2) 1 && Nat.ble (f / 2) l) = false := by
        rw [Bool.eq_false_iff]
        intro hb
        rw [Bool.and_eq_true] at hb
        exact h ⟨Nat.eq_of_beq_eq_true hb.1, Nat.le_of_ble_eq_true hb.2⟩
      rw [hb, Bool.cond_false, ite_eq_right h]

/-- **The rounded coefficients read from sound conversion rows** are those of the odd class, in
every slot of a window `T ≤ 2L`. -/
theorem oddLaurentCoeffOf_eq (hO : O.Sound) {l : ℕ} (hl : l < L) {T : ℕ} (hT : T ≤ 2 * L)
    (q κ : ℕ) {i : ℕ} (hi : i < 2 * T + 1) :
    oddLaurentCoeffOf O.wc O.wq (O.conv l) (O.quot l) L T q κ l i =
      oddLaurentCoeffNat L T q κ l i := by
  have hf : freqOf T i ≤ 2 * L := (freqOf_le (T := T) hi).trans hT
  unfold oddLaurentCoeffOf oddLaurentCoeffNat roundNat
  rw [oddCosNumerOf_eq hO hl κ hf, show Nat.shiftLeft (oddCosNumer L κ l (freqOf T i)) q =
    oddCosNumer L κ l (freqOf T i) * 2 ^ q from Nat.shiftLeft_eq _ _]
  have hm : (cond (Nat.beq (freqOf T i) 0) 2 1 : ℕ) = if freqOf T i = 0 then 2 else 1 := by
    by_cases h : freqOf T i = 0
    · rw [nat_beq_of_eq h, ite_eq_left h]; rfl
    · rw [show Nat.beq (freqOf T i) 0 = false from beq_false_of_ne h,
        ite_eq_right h]; rfl
  simp only [show ∀ x y : ℕ, Nat.div x y = x / y from fun _ _ ↦ rfl, Nat.add_eq, Nat.mul_eq, hm]
  congr 1
  ring

/-- The bias of a slot of positive width `W` is `2^(W-1)`. -/
private theorem slotBias_eq_pow {W : ℕ} (hW : 0 < W) : slotBias W = 2 ^ (W - 1) := by
  rw [show W = (W - 1) + 1 by omega, slotBias_succ]
  rfl

/-- Every stored slot of a coefficient row that passes the bound `2^b`, `b < W`, fits the
width `W`. Twin of level 8's private `lamRowOf_slot_lt`. -/
private theorem oddLamRowOf_slot_lt {wc wq cr qr W T q b g l : ℕ} (hbW : b + 1 ≤ W)
    (hb : oddLamBoundOf wc wq cr qr L T q b g l = true) {k : ℕ}
    (hk : k < (2 * T + 1) * groupSize g) :
    oddLaurentSlotOf wc wq cr qr L W T q (LaurentKernel.groupKind g (k / (2 * T + 1))) l
      (k % (2 * T + 1)) < 2 ^ W := by
  have hbias : slotBias W = 2 ^ (W - 1) := slotBias_eq_pow (by omega)
  have h1 := Nat.blt_eq.mp (natAll_spec hb hk)
  have hpow : (2 : ℕ) ^ b ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp0 : 0 < 2 ^ (W - 1) := Nat.two_pow_pos _
  have hW2 : (2 : ℕ) ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
    rw [← two_mul, ← pow_succ']
    congr 1
    omega
  unfold oddLaurentSlotOf
  cases Nat.beq (LaurentKernel.groupKind g (k / (2 * T + 1))) 1
  · rw [Bool.cond_false, Nat.add_eq, hbias, hW2]
    exact Nat.add_lt_add_left (lt_of_lt_of_le h1 hpow) _
  · rw [Bool.cond_true, hbias, hW2]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (by omega)

/-- A coefficient row that passes the bound `2^b`, `b < W`, fits its slots of width `W`. Twin of
`lamRowSpec_lt`. -/
theorem oddLamRowOf_lt {wc wq cr qr W T q b g l : ℕ} (hbW : b + 1 ≤ W)
    (hb : oddLamBoundOf wc wq cr qr L T q b g l = true) :
    oddLamRowOf wc wq cr qr L W T q g l < 2 ^ (W * ((2 * T + 1) * groupSize g)) :=
  packSlots_lt fun _ hk ↦ oddLamRowOf_slot_lt hbW hb hk

/-- **The signed slots of a coefficient row of the odd class.** For sound conversion tables, a
window `T ≤ 2L` and a row that passes the bound `2^b` with `b` below the slot width `W`: the
slot `(2T+1) t + i` of the row of the group `g` holds the rounded Laurent coefficient of the
kind of the block `t`. Twin of `lamVal_of_lamRowSpec`. -/
theorem signedSlot_oddLamRowOf (hO : O.Sound) {l : ℕ} (hl : l < L) {W T q b g : ℕ}
    (hT : T ≤ 2 * L) (hbW : b + 1 ≤ W)
    (hb : oddLamBoundOf O.wc O.wq (O.conv l) (O.quot l) L T q b g l = true) {t : ℕ}
    (ht : t < groupSize g) {i : ℕ} (hi : i < 2 * T + 1) :
    signedSlot W ((2 * T + 1) * t + i)
        (oddLamRowOf O.wc O.wq (O.conv l) (O.quot l) L W T q g l) =
      oddLaurentCoeffInt L T q (LaurentKernel.groupKind g t) l i := by
  have hn : 0 < 2 * T + 1 := by omega
  have hti : (2 * T + 1) * t + i < (2 * T + 1) * groupSize g :=
    calc (2 * T + 1) * t + i < (2 * T + 1) * t + (2 * T + 1) := by omega
      _ = (2 * T + 1) * (t + 1) := by ring
      _ ≤ (2 * T + 1) * groupSize g := Nat.mul_le_mul_left _ ht
  have hdiv : ((2 * T + 1) * t + i) / (2 * T + 1) = t := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hi, Nat.add_zero]
  have hmod : ((2 * T + 1) * t + i) % (2 * T + 1) = i := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hcoef := Nat.blt_eq.mp (natAll_spec hb hti)
  rw [hdiv, hmod, oddLaurentCoeffOf_eq hO hl hT _ _ hi] at hcoef
  have hbias : slotBias W = 2 ^ (W - 1) := slotBias_eq_pow (by omega)
  have hpow : (2 : ℕ) ^ b ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hfit : ∀ k < (2 * T + 1) * groupSize g,
      oddLaurentSlotOf O.wc O.wq (O.conv l) (O.quot l) L W T q
        (LaurentKernel.groupKind g (k / (2 * T + 1))) l (k % (2 * T + 1)) < 2 ^ W :=
    fun k hk ↦ oddLamRowOf_slot_lt hbW hb hk
  unfold signedSlot oddLamRowOf
  rw [slot_packed_eq hfit, ite_eq_left hti, hdiv, hmod]
  unfold oddLaurentSlotOf
  rw [oddLaurentCoeffOf_eq hO hl hT _ _ hi, hbias]
  unfold oddLaurentCoeffInt cosSign
  by_cases h1 : LaurentKernel.groupKind g t = 1
  · rw [h1, ite_eq_left rfl]
    rw [h1] at hcoef
    rw [nat_beq_of_eq rfl, Bool.cond_true, Nat.sub_eq,
      Nat.cast_sub (show oddLaurentCoeffNat L T q 1 l i ≤ 2 ^ (W - 1) by omega)]
    push_cast
    ring
  · rw [ite_eq_right h1, show Nat.beq _ _ = false from beq_false_of_ne h1, Bool.cond_false,
      Nat.add_eq]
    push_cast
    ring

/-- A coefficient row of the odd class that passes the bound `2^b` has signed slots of
absolute value at most `2^b`. Twin of `natAbs_lamVal_le`. -/
theorem natAbs_signedSlot_oddLamRowOf_le (hO : O.Sound) {l : ℕ} (hl : l < L)
    {W T q b g : ℕ} (hT : T ≤ 2 * L) (hbW : b + 1 ≤ W)
    (hb : oddLamBoundOf O.wc O.wq (O.conv l) (O.quot l) L T q b g l = true) {i : ℕ}
    (hi : i < (2 * T + 1) * groupSize g) :
    (signedSlot W i (oddLamRowOf O.wc O.wq (O.conv l) (O.quot l) L W T q g l)).natAbs ≤
      2 ^ b := by
  have hn : 0 < 2 * T + 1 := by omega
  have ht : i / (2 * T + 1) < groupSize g := by
    rw [Nat.div_lt_iff_lt_mul hn, Nat.mul_comm (groupSize g) (2 * T + 1)]
    exact hi
  have h := signedSlot_oddLamRowOf (W := W) hO hl hT hbW hb ht (Nat.mod_lt i hn)
  rw [Nat.div_add_mod] at h
  have hc := Nat.blt_eq.mp (natAll_spec hb hi)
  rw [oddLaurentCoeffOf_eq hO hl hT _ _ (Nat.mod_lt i hn)] at hc
  rw [h]
  unfold oddLaurentCoeffInt cosSign
  split_ifs <;> simp <;> omega

namespace LaurentKernel

variable {K : LaurentKernel}

/-- **A program with the coefficient rows of the odd class.** If the rows `K.lam g l` of a
program with `L` columns on a window `T ≤ 2L` are the rows `oddLamRowOf` of sound conversion
tables on the scale `2^qΛ`, and every row passes the bound `2^b` with `b` below the slot width,
the program has `OddLamRows qΛ`, its rows fit their slots, and their signed slots are at most
`2^b`. These are the hypothesis `hlam` of `abs_laterTransportedValue_sub_cosPart_le` and the
fields `lam_lt`, `lam_bound` of `Valid`. -/
theorem oddLamRows_of_rows {O : OddTables K.L} (hO : O.Sound) {qΛ b : ℕ}
    (hT : K.T ≤ 2 * K.L) (hbW : b + 1 ≤ K.W)
    (hrow : ∀ g < 6, ∀ l < K.L,
      K.lam g l = oddLamRowOf O.wc O.wq (O.conv l) (O.quot l) K.L K.W K.T qΛ g l)
    (hb : ∀ g < 6, ∀ l < K.L,
      oddLamBoundOf O.wc O.wq (O.conv l) (O.quot l) K.L K.T qΛ b g l = true) :
    K.OddLamRows qΛ ∧ (∀ g < 6, ∀ l < K.L, K.lam g l < 2 ^ (K.W * (K.q * groupSize g))) ∧
      ∀ g < 6, ∀ l < K.L, ∀ i < K.q * groupSize g, (K.lamVal g l i).natAbs ≤ 2 ^ b := by
  refine ⟨fun g hg t ht l hl i hi ↦ ?_, fun g hg l hl ↦ ?_, fun g hg l hl i hi ↦ ?_⟩
  · unfold lamVal
    rw [hrow g hg l hl]
    exact signedSlot_oddLamRowOf hO hl hT hbW (hb g hg l hl) ht hi
  · rw [hrow g hg l hl]
    exact oddLamRowOf_lt hbW (hb g hg l hl)
  · unfold lamVal
    rw [hrow g hg l hl]
    exact natAbs_signedSlot_oddLamRowOf_le hO hl hT hbW (hb g hg l hl) hi

end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
