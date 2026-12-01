/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.MatrixPositivity
public import CAS.Numerics.PackedSlots
public import Mathlib.Algebra.Ring.Rat

/-!
# Lists of rational numbers as the quotients of two stored rows

## Motivation

A list of rational numbers that a kernel computes by a long program is computed again at every
use, and a test that uses it several times can be out of reach for a kernel. If the list is
equal to a list that is read from stored numbers, every use is a read. How does a kernel
prove, with one walk of a computed list of nonnegative rationals, that it is the list of the
quotients of two stored rows of natural numbers?

## The idea

A rational number is the quotient of its numerator by its denominator, in lowest terms. Two
packed rows hold, slot by slot, the numerators and the denominators of the entries of `n`
lists of `nb` entries. The comparison `slotQuotientsEq` walks a computed list once, with the
number of slots that are left, and tests for every entry that its numerator is the natural
number of its slot of the first row and its denominator the number of its slot of the second:
two equalities of integers. It fails when the list ends before the slots or the slots before
the list. If it passes, the list IS the list of the quotients of the slots (`slotQuotients`).
Nothing is rounded: statements about the computed list and about the stored list are the same
statements.

The two rows are data: `packNums` and `packDens` compute them, and a module stores their
values as literals. The theorems are about the numbers that `slot` reads from the two rows,
whatever the rows are, so a wrong row does not pass.

## Main results

* `packNums`, `packDens` (definitions; scope: all families of lists): the packed rows of the
  numerators, cut at zero, and of the denominators of `n` lists of `nb` entries.
* `slotQuotients` (definition; all rows, widths and ranges of slots): the list of the
  quotients of the slots of two rows.
* `slotQuotientsEq`, `slotQuotientsCheck` (definitions; all lists and rows): the comparison of
  a list with a number of slots from an index on, and the check of two rows against `n` lists.
* `eq_slotQuotients_of_slotQuotientsEq` (all lists, rows, indices and numbers of slots),
  `eq_slotQuotients_of_slotQuotientsCheck` (all families of `n` lists and all rows that pass
  the check): a list that passed is the list of the quotients of the slots.

## Relations

SymLean's `slot` (`CAS/Numerics/Binary64.lean`), `packSlots` (`CAS/Numerics/PackedSlots.lean`),
`natAll`, `natAll_spec` (`CAS/Numerics/MatrixPositivity.lean`); Mathlib's `Rat.num_div_den`.
`slotLookup_eq_of_natAll` (`StoredRowChecks.lean`) is the check of the same kind for a stored
row of natural numbers against a row program. Used in BlowupZoo by `tableBandRows_check`
(`NavierStokes/Nonuniqueness/ExactCert/OddPrograms/TableBandRowsChecks.lean`) and
`residualTableCaps_eq_slotQuotients` (`ColumnRemainderChecks.lean`, same folder): the band
lists of the residual tables of the stored odd inverse fields of Hou, Wang and Yang
(arXiv:2509.25116v3).

## What stays open

A list with a negative entry does not pass the comparison: the numerators are stored as
natural numbers. No statement says that the rows of `packNums` and `packDens` pass the
check; a stored pair of rows is checked by the kernel where it is stored.
-/

@[expose] public section

namespace CAS.Numerics

/-! ### The programs -/

/-- The packed row of the numerators of `n` lists of `nb` rational numbers, in slots of `W`
bits: `packSlots` of the numerators, cut at zero, the entry `b` of the list `L k` at the
position `nb k + b`. The slot at that position reads the numerator if every numerator is below
`2^W`; a larger one carries into the next slots, and the check decides. The producer of a
stored row. -/
def packNums (W n nb : ℕ) (L : ℕ → List ℚ) : ℕ :=
  packSlots W (Nat.mul n nb) fun i ↦ Int.toNat ((L (Nat.div i nb)).getD (Nat.mod i nb) 0).num

/-- The packed row of the denominators of `n` lists of `nb` rational numbers, in slots of `W`
bits: `packSlots` of the denominators, the entry `b` of the list `L k` at the position
`nb k + b`, as in `packNums`. The producer of a stored row. -/
def packDens (W n nb : ℕ) (L : ℕ → List ℚ) : ℕ :=
  packSlots W (Nat.mul n nb) fun i ↦ ((L (Nat.div i nb)).getD (Nat.mod i nb) 0).den

/-- The list of the quotients of the slots of width `W` of two rows: `nb` entries, the entry
at the position `b` is the slot `i₀ + b` of `num` over the slot `i₀ + b` of `den`. -/
def slotQuotients (W num den i₀ nb : ℕ) : List ℚ :=
  (List.range' i₀ nb).map fun m ↦ ((slot W m num : ℕ) : ℚ) / ((slot W m den : ℕ) : ℚ)

/-- The comparison of a list with `r` slots of two rows from the index `i` on, in one walk of
the list: the list has `r` entries, the numerator of the entry at the position `b` is the
slot `i + b` of `num`, and its denominator the slot `i + b` of `den`. -/
def slotQuotientsEq (W num den : ℕ) : ℕ → ℕ → List ℚ → Bool
  | _, 0, [] => true
  | i, r + 1, x :: L =>
    decide (x.num = Int.ofNat (slot W i num)) && Nat.beq x.den (slot W i den) &&
      slotQuotientsEq W num den (Nat.add i 1) r L
  | _, _, _ => false

/-- The check of two stored rows against `n` lists: every list `L k`, `k < n`, passes the
comparison with the `nb` slots from `nb k` on. -/
def slotQuotientsCheck (W n nb : ℕ) (L : ℕ → List ℚ) (num den : ℕ) : Bool :=
  natAll n fun k ↦ slotQuotientsEq W num den (Nat.mul nb k) nb (L k)

/-! ### What the comparison gives -/

/-- **A list that passed the comparison is the list of the quotients of the slots.** If the
list `L` passes `slotQuotientsEq` against `r` slots of the rows `num`, `den` from the index
`i` on, then `L` is `slotQuotients W num den i r`. For all lists, rows, indices and numbers of
slots. -/
theorem eq_slotQuotients_of_slotQuotientsEq {W num den : ℕ} {L : List ℚ} {i r : ℕ}
    (h : slotQuotientsEq W num den i r L = true) : L = slotQuotients W num den i r := by
  induction L generalizing i r with
  | nil =>
    cases r with
    | zero => rfl
    | succ r =>
      have hf : slotQuotientsEq W num den i (r + 1) [] = false := rfl
      exact absurd (hf.symm.trans h) (by decide)
  | cons x L ih =>
    cases r with
    | zero =>
      have hf : slotQuotientsEq W num den i 0 (x :: L) = false := rfl
      exact absurd (hf.symm.trans h) (by decide)
    | succ r =>
      have h' : (decide (x.num = Int.ofNat (slot W i num)) && Nat.beq x.den (slot W i den) &&
          slotQuotientsEq W num den (Nat.add i 1) r L) = true := h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h'
      obtain ⟨⟨h1, h2⟩, h3⟩ := h'
      have hnum : x.num = ((slot W i num : ℕ) : ℤ) := of_decide_eq_true h1
      have hden : x.den = slot W i den := Nat.eq_of_beq_eq_true h2
      have hx : x = ((slot W i num : ℕ) : ℚ) / ((slot W i den : ℕ) : ℚ) := by
        have h0 : ((x.num : ℤ) : ℚ) / ((x.den : ℕ) : ℚ) = x := Rat.num_div_den x
        rw [hnum, hden, Int.cast_natCast] at h0
        exact h0.symm
      have ih' : L = slotQuotients W num den (i + 1) r := ih h3
      have e : slotQuotients W num den i (r + 1) =
          ((slot W i num : ℕ) : ℚ) / ((slot W i den : ℕ) : ℚ) ::
            slotQuotients W num den (i + 1) r := by
        rw [slotQuotients, List.range'_succ, List.map_cons, slotQuotients]
      rw [e]
      exact congrArg₂ List.cons hx ih'

/-- **A list that passed the check of two rows is the list of the quotients of their slots.**
If the rows `num`, `den` pass `slotQuotientsCheck` against the lists `L k`, `k < n`, then for
every `k < n` the list `L k` is `slotQuotients W num den (nb k) nb`. -/
theorem eq_slotQuotients_of_slotQuotientsCheck {W n nb : ℕ} {L : ℕ → List ℚ} {num den : ℕ}
    (h : slotQuotientsCheck W n nb L num den = true) {k : ℕ} (hk : k < n) :
    L k = slotQuotients W num den (nb * k) nb := by
  have hk' : slotQuotientsEq W num den (Nat.mul nb k) nb (L k) = true := natAll_spec h hk
  exact eq_slotQuotients_of_slotQuotientsEq hk'

end CAS.Numerics
