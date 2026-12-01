/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.AngularRowSound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Sizes of the Legendre entries, and the slots of a stored angular row

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) reads the
angular rows from packed natural numbers. A slot of `angRow cb W q L κ l` is the entry
`angEntry cb q L κ l i` only if the entry fits the slot. How large is an entry of a Legendre
family?

## The idea

A nearest integer `e` of `x / y` with `|x| ≤ M y` has `|e| ≤ M`: from `2ye ≤ 2x + y` and
`2x ≤ 2ye + y` one gets `-(2M + 1) ≤ 2e ≤ 2M + 1`. For a Legendre family
`x = num C(2(N+j), N+j) C(2(N-j), N-j) 2^q` and `y = den 2^(4N)`, and the product of the two
central binomial coefficients is at most `4^(N+j) 4^(N-j) = 2^(4N)`. So `|e| ≤ B 2^q` as soon
as `|num| ≤ B`, for every positive `den`. The numerators of the eight families are bounded by
explicit polynomials in `L`, since `j ≤ l + 1 ≤ L` at the slots in the range.

## Main results

* `natAbs_le_of_nearestInt` (all integers, all positive denominators): the size of a nearest
  integer.
* `centralBinom_mul_le` (all `l`, all `j ≤ l + 1`): the product of the two central binomial
  coefficients is at most `2^(4(l+1))`.
* `natAbs_le_of_legendreSlot` (all `L`, all columns, all slots, all numerators and positive
  denominators, every integer with the slot condition): `|e| ≤ B 2^q` if `|num| ≤ B` at the
  slots in the range.
* `legendreSlot_angEntry_zero`, `…_one`, `…_two`, `…_three`, `…_four`, `…_five`,
  `…_thirteen`, `…_fourteen` (all `L`, all columns, all slots): the entries of the eight
  Legendre families of the program satisfy the slot condition of their family.
* `natAbs_angEntry_zero_le`, `…_one_le`, `…_two_le`, `…_three_le`, `…_four_le`, `…_five_le`,
  `…_thirteen_le`, `…_fourteen_le` (all `L`, all columns `l < L`, all slots, every table that
  is `Nat.centralBinom` up to `2L`): `|angEntry| ≤ B 2^q` with `B = 1`, `2L`, `2L(2L+1)`, `2L`,
  `L²`, `L`, `L`, `2L²`.
* `signedSlot_angRow` (all widths, all families, all slots `i ≤ 4L`): a signed slot of the
  stored row is the entry, if the entry fits.

## Relations

`NearestInt`, `LegendreSlot`, `legendreSlot_of_eq`, `angDist`, `angSign`
(`Exact/InverseResidual/AngularRowSound.lean`); `angEntry`, `angRow`
(`Exact/InverseResidual/AngularRowPrograms.lean`); SymLean's `signedSlot_biasedPack`,
`FitsSlot`, `fitsSlot_of_natAbs_le` (`CAS/Numerics/PackedSlots.lean`); Mathlib's
`Nat.centralBinom_le_four_pow`.

## What stays open

The bounds are crude: the numerators are bounded without their denominators. The sizes of the
seven families with exact entries are in `Exact/InverseResidual/AngularRowExact.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics

/-! ### The size of a nearest integer -/

/-- **The size of a nearest integer.** A nearest integer `e` of `x / y` with `y > 0` and
`|x| ≤ M y` has `|e| ≤ M`. -/
theorem natAbs_le_of_nearestInt {e x : ℤ} {y M : ℕ} (hy : 0 < y) (h : NearestInt e x y)
    (hx : x.natAbs ≤ M * y) : e.natAbs ≤ M := by
  unfold NearestInt at h
  have hyZ : (0 : ℤ) < y := by exact_mod_cast hy
  have hP : ((M * y : ℕ) : ℤ) = (M : ℤ) * y := by push_cast; ring
  have hxu : x ≤ ((M * y : ℕ) : ℤ) := by omega
  have hxl : -((M * y : ℕ) : ℤ) ≤ x := by omega
  rw [hP] at hxu hxl
  have h1 : (y : ℤ) * (2 * e) ≤ (y : ℤ) * (2 * M + 1) := by linarith [h.2]
  have h2 : (y : ℤ) * (-(2 * M + 1)) ≤ (y : ℤ) * (2 * e) := by linarith [h.1]
  have h3 := Int.le_of_mul_le_mul_left h1 hyZ
  have h4 := Int.le_of_mul_le_mul_left h2 hyZ
  omega

/-- The product of the two central binomial coefficients of a Legendre coefficient is at most
`2^(4(l+1))`, for `j ≤ l + 1`. -/
theorem centralBinom_mul_le {l j : ℕ} (hj : j ≤ l + 1) :
    Nat.centralBinom (l + 1 + j) * Nat.centralBinom (l + 1 - j) ≤ 2 ^ (4 * (l + 1)) :=
  calc Nat.centralBinom (l + 1 + j) * Nat.centralBinom (l + 1 - j)
      ≤ 4 ^ (l + 1 + j) * 4 ^ (l + 1 - j) :=
        Nat.mul_le_mul (Nat.centralBinom_le_four_pow _) (Nat.centralBinom_le_four_pow _)
    _ = 4 ^ (2 * (l + 1)) := by
        rw [← pow_add]
        congr 1
        omega
    _ = (2 ^ 2) ^ (2 * (l + 1)) := by norm_num
    _ = 2 ^ (4 * (l + 1)) := by
        rw [← pow_mul]
        congr 1
        omega

/-- **The size of an integer with the slot condition.** If `e` satisfies the slot condition of
a Legendre family with the numerator `num` and a positive denominator, and `|num| ≤ B` at the
slots whose half distance is at most `l + 1`, then `|e| ≤ B 2^q`. -/
theorem natAbs_le_of_legendreSlot {cb : ℕ → ℕ} {q L : ℕ} {l : Fin L} {i : ℕ} {num e : ℤ}
    {den B : ℕ} (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (hden : 0 < den)
    (hs : LegendreSlot cb q L l i num den e)
    (hnum : angDist L i / 2 ≤ l + 1 → num.natAbs ≤ B) : e.natAbs ≤ B * 2 ^ q := by
  have hl := l.isLt
  unfold LegendreSlot at hs
  by_cases hin : angDist L i % 2 = 0 ∧ angDist L i / 2 ≤ l + 1
  · have h2 := hin.2
    rw [ite_eq_left hin, hcb _ (by omega), hcb _ (by omega)] at hs
    refine natAbs_le_of_nearestInt (Nat.mul_pos hden (by positivity)) hs ?_
    calc (num * ((Nat.centralBinom (l + 1 + angDist L i / 2) *
            Nat.centralBinom (l + 1 - angDist L i / 2) * 2 ^ q : ℕ) : ℤ)).natAbs
        = num.natAbs * (Nat.centralBinom (l + 1 + angDist L i / 2) *
            Nat.centralBinom (l + 1 - angDist L i / 2) * 2 ^ q) := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ B * den * (2 ^ (4 * ((l : ℕ) + 1)) * 2 ^ q) :=
          Nat.mul_le_mul ((hnum h2).trans (Nat.le_mul_of_pos_right B hden))
            (Nat.mul_le_mul_right _ (centralBinom_mul_le h2))
      _ = B * 2 ^ q * (den * 2 ^ (4 * ((l : ℕ) + 1))) := by ring
  · rw [ite_eq_right hin] at hs
    rw [hs, Int.natAbs_zero]
    exact Nat.zero_le _

/-! ### The side of a slot -/

/-- The side of a slot is `1` or `-1`. -/
theorem angSign_eq (L i : ℕ) : angSign L i = 1 ∨ angSign L i = -1 := by
  unfold angSign
  by_cases h : 2 * L ≤ i
  · rw [natBle_true h, Bool.cond_true]
    exact Or.inl rfl
  · rw [natBle_false h, Bool.cond_false]
    exact Or.inr rfl

/-! ### The entries of the program satisfy the slot conditions -/

/-- The entry of the family `0` of the program satisfies the slot condition of the family. -/
theorem legendreSlot_angEntry_zero (cb : ℕ → ℕ) (q L l i : ℕ) :
    LegendreSlot cb q L l i 1 1 (angEntry cb q L 0 l i) :=
  legendreSlot_of_eq Nat.one_pos rfl

/-- The entry of the family `1` of the program satisfies the slot condition of the family. -/
theorem legendreSlot_angEntry_one (cb : ℕ → ℕ) (q L l i : ℕ) :
    LegendreSlot cb q L l i (-2 * (angSign L i * ((angDist L i / 2 : ℕ) : ℤ))) 1
      (angEntry cb q L 1 l i) :=
  legendreSlot_of_eq Nat.one_pos rfl

/-- The entry of the family `2` of the program satisfies the slot condition of the family. -/
theorem legendreSlot_angEntry_two (cb : ℕ → ℕ) (q L l i : ℕ) :
    LegendreSlot cb q L l i (((2 * l + 2) * (2 * l + 3) : ℕ) : ℤ) 1 (angEntry cb q L 2 l i) :=
  legendreSlot_of_eq Nat.one_pos rfl

/-- The entry of the family `3` of the program satisfies the slot condition of the family. -/
theorem legendreSlot_angEntry_three (cb : ℕ → ℕ) (q L l i : ℕ) :
    LegendreSlot cb q L l i (2 * (angSign L i * ((angDist L i / 2 : ℕ) : ℤ)))
      (4 * ((2 * l + 2) * (2 * l + 3))) (angEntry cb q L 3 l i) :=
  legendreSlot_of_eq (by positivity) rfl

/-- The entry of the family `4` of the program satisfies the slot condition of the family. -/
theorem legendreSlot_angEntry_four (cb : ℕ → ℕ) (q L l i : ℕ) :
    LegendreSlot cb q L l i ((angDist L i / 2 * (angDist L i / 2) : ℕ) : ℤ)
      ((2 * l + 2) * (2 * l + 3)) (angEntry cb q L 4 l i) :=
  legendreSlot_of_eq (by positivity) rfl

/-- The entry of the family `5` of the program satisfies the slot condition of the family. -/
theorem legendreSlot_angEntry_five (cb : ℕ → ℕ) (q L l i : ℕ) :
    LegendreSlot cb q L l i (angSign L i * ((angDist L i / 2 : ℕ) : ℤ)) 2
      (angEntry cb q L 5 l i) :=
  legendreSlot_of_eq (by decide) rfl

/-- The entry of the family `13` of the program satisfies the slot condition of the family. -/
theorem legendreSlot_angEntry_thirteen (cb : ℕ → ℕ) (q L l i : ℕ) :
    LegendreSlot cb q L l i (-(angSign L i * ((angDist L i / 2 : ℕ) : ℤ)))
      ((2 * l + 2) * (2 * l + 3)) (angEntry cb q L 13 l i) :=
  legendreSlot_of_eq (by positivity) rfl

/-- The entry of the family `14` of the program satisfies the slot condition of the family. -/
theorem legendreSlot_angEntry_fourteen (cb : ℕ → ℕ) (q L l i : ℕ) :
    LegendreSlot cb q L l i (-((2 * (angDist L i / 2 * (angDist L i / 2)) : ℕ) : ℤ))
      ((2 * l + 2) * (2 * l + 3)) (angEntry cb q L 14 l i) :=
  legendreSlot_of_eq (by positivity) rfl

/-! ### The sizes of the eight Legendre families of the program -/

/-- **Family `0`:** `|angEntry| ≤ 2^q`. -/
theorem natAbs_angEntry_zero_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    (angEntry cb q L 0 l i).natAbs ≤ 1 * 2 ^ q :=
  natAbs_le_of_legendreSlot hcb Nat.one_pos (legendreSlot_angEntry_zero cb q L l i)
    fun _ ↦ by decide

/-- **Family `1`:** `|angEntry| ≤ 2L · 2^q`. -/
theorem natAbs_angEntry_one_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    (angEntry cb q L 1 l i).natAbs ≤ 2 * L * 2 ^ q := by
  have hl := l.isLt
  refine natAbs_le_of_legendreSlot hcb Nat.one_pos (legendreSlot_angEntry_one cb q L l i)
    fun hj ↦ ?_
  rcases angSign_eq L i with h | h <;> rw [h] <;> omega

/-- **Family `2`:** `|angEntry| ≤ 2L(2L+1) · 2^q`. -/
theorem natAbs_angEntry_two_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    (angEntry cb q L 2 l i).natAbs ≤ 2 * L * (2 * L + 1) * 2 ^ q := by
  have hl := l.isLt
  refine natAbs_le_of_legendreSlot hcb Nat.one_pos (legendreSlot_angEntry_two cb q L l i)
    fun _ ↦ ?_
  rw [Int.natAbs_natCast]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **Family `3`:** `|angEntry| ≤ 2L · 2^q`. -/
theorem natAbs_angEntry_three_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    (angEntry cb q L 3 l i).natAbs ≤ 2 * L * 2 ^ q := by
  have hl := l.isLt
  refine natAbs_le_of_legendreSlot hcb (by positivity)
    (legendreSlot_angEntry_three cb q L l i) fun hj ↦ ?_
  rcases angSign_eq L i with h | h <;> rw [h] <;> omega

/-- **Family `4`:** `|angEntry| ≤ L² · 2^q`. -/
theorem natAbs_angEntry_four_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    (angEntry cb q L 4 l i).natAbs ≤ L * L * 2 ^ q := by
  have hl := l.isLt
  refine natAbs_le_of_legendreSlot hcb (by positivity)
    (legendreSlot_angEntry_four cb q L l i) fun hj ↦ ?_
  rw [Int.natAbs_natCast]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **Family `5`:** `|angEntry| ≤ L · 2^q`. -/
theorem natAbs_angEntry_five_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    (angEntry cb q L 5 l i).natAbs ≤ L * 2 ^ q := by
  have hl := l.isLt
  refine natAbs_le_of_legendreSlot hcb (by decide) (legendreSlot_angEntry_five cb q L l i)
    fun hj ↦ ?_
  rcases angSign_eq L i with h | h <;> rw [h] <;> omega

/-- **Family `13`:** `|angEntry| ≤ L · 2^q`. -/
theorem natAbs_angEntry_thirteen_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    (angEntry cb q L 13 l i).natAbs ≤ L * 2 ^ q := by
  have hl := l.isLt
  refine natAbs_le_of_legendreSlot hcb (by positivity)
    (legendreSlot_angEntry_thirteen cb q L l i) fun hj ↦ ?_
  rcases angSign_eq L i with h | h <;> rw [h] <;> omega

/-- **Family `14`:** `|angEntry| ≤ 2L² · 2^q`. -/
theorem natAbs_angEntry_fourteen_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    (angEntry cb q L 14 l i).natAbs ≤ 2 * (L * L) * 2 ^ q := by
  have hl := l.isLt
  refine natAbs_le_of_legendreSlot hcb (by positivity)
    (legendreSlot_angEntry_fourteen cb q L l i) fun hj ↦ ?_
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))

/-! ### The slots of a stored row -/

/-- **A signed slot of the stored row is the entry**, for every width, every family and every
slot `i ≤ 4L`, if the entry fits the slot. With `fitsSlot_of_natAbs_le` the hypothesis follows
from a bound `|angEntry| ≤ m` with `2m < 2^W`. -/
theorem signedSlot_angRow {cb : ℕ → ℕ} {W q L κ l i : ℕ} (hi : i < 4 * L + 1)
    (hf : FitsSlot W (angEntry cb q L κ l i)) :
    signedSlot W i (angRow cb W q L κ l) = angEntry cb q L κ l i :=
  signedSlot_biasedPack (n := 4 * L + 1) hi hf

end NavierStokes.Nonuniqueness.Exact.InverseResidual
