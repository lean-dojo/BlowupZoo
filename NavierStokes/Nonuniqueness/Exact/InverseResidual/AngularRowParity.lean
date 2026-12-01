/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.AngularRowExact
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The zero pattern of the integer angular rows: one parity of slots for each family

## Motivation

The forms of the row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43)
pair products of rows with the moments of the sine rule, which are the true moments at even
offsets only. So one has to know that the integer rows of the program are supported on slots
of one parity. At which slots can an entry `angEntry cb q L κ l i` be different from zero?

## The idea

Every family tests the distance `d` of the slot to the centre `2L` before it writes an entry:
the Legendre families (`κ = 0, …, 5, 13, 14`) and the families `8`, `10`, `11`, `12` ask for an
even `d` (or `d = 2l`), the families `6`, `7`, `9` for an odd one (`d = 2l + 1`, or `d` odd).
The slot `i` and its distance to `2L` have the same parity. A sum of multiples of rows of one
parity, a rounded such sum (rounding a zero by `r ≥ 1` bits gives zero) and a multiple of it
vanish at the slots of the other parity.

## Main results

* `angParity` (all `κ`): `1` for the families `6`, `7`, `9`, and `0` otherwise.
* `angDist_mod_two` (all `L`, `i`): a slot and its distance to the centre have the same parity.
* `angEntry_zero_parity`, …, `angEntry_fourteen_parity` (all tables, scales, `L`, columns and
  slots): a nonzero entry of the family sits at a slot of its parity.
* `angEntry_parity` (all families `κ < 15`, all tables, scales, `L`, columns and slots): a
  nonzero entry sits at a slot `i` with `i % 2 = angParity κ`.
* `signedSlot_angRow_parity`, `signedSlot_lam_parity` (all widths, slots `i ≤ 4L`, entries that
  fit): the same for the signed slots of a stored row that is `angRow`.
* `parity_of_sum_mul_ne_zero`, `ne_zero_of_round_ne_zero`, `parity_of_round_sum_mul_ne_zero`,
  `parity_of_mul_sum_mul_ne_zero`, `parity_of_mul_add_ne_zero` (all integers, every property of
  the slot): a combination of rows, its rounding by `r ≥ 1` bits, a multiple of it and a
  multiple of a sum of two combinations are zero wherever the rows are: the entries of the
  leaves `leafU` and `leafF` have the parity of their families.

## Relations

`angEntry`, `angRow` (`Exact/InverseResidual/AngularRowPrograms.lean`); `angDist`,
`angDist_eq`, `LegendreSlot` (`Exact/InverseResidual/AngularRowSound.lean`);
`legendreSlot_angEntry_zero` to `legendreSlot_angEntry_fourteen`, `signedSlot_angRow`
(`Exact/InverseResidual/AngularRowSizes.lean`); `angEntry_six` to `angEntry_twelve`
(`Exact/InverseResidual/AngularRowExact.lean`). The entries of the leaves are those of
`OperatorKernel.leafU_seriesOf_zPack`, `leafU_pseries_zPack`, `leafF_seriesOf_zPack`,
`leafF_series_add_zPack` (`Exact/InverseResidual/OperatorLeafSpec.lean`), which this module
does not import: the four statements about combinations are stated for any integers.

## What stays open

Nothing for the angular rows. The parity of the three velocity rows of a field, which are
products of leaves, is not stated here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Determinant (tDist)

/-! ### The parity of a family, and of a slot -/

/-- The parity of the slots of the family `κ` of the angular rows: `1` for the families `6`,
`7`, `9` (odd frequencies), `0` for the others. -/
def angParity (κ : ℕ) : ℕ := cond (Nat.beq κ 6 || Nat.beq κ 7 || Nat.beq κ 9) 1 0

/-- A slot and its distance to the centre `2L` have the same parity. -/
theorem angDist_mod_two (L i : ℕ) : angDist L i % 2 = i % 2 := by
  rw [angDist_eq]
  unfold tDist
  by_cases h : 2 * L ≤ i
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

/-- An integer chosen by a test with the other choice `0` is nonzero only if the test holds. -/
theorem cond_ne_zero {b : Bool} {x : ℤ} (h : cond b x 0 ≠ 0) : b = true := by
  cases b
  · exact (h rfl).elim
  · rfl

/-- An integer with the slot condition of a Legendre family is nonzero at even slots only. -/
theorem parity_of_legendreSlot {cb : ℕ → ℕ} {q L l i : ℕ} {num e : ℤ} {den : ℕ}
    (hs : LegendreSlot cb q L l i num den e) (he : e ≠ 0) : i % 2 = 0 := by
  unfold LegendreSlot at hs
  by_cases hin : angDist L i % 2 = 0 ∧ angDist L i / 2 ≤ l + 1
  · rw [← angDist_mod_two L i]
    exact hin.1
  · rw [ite_eq_right hin] at hs
    exact absurd hs he

/-! ### The fifteen families -/

/-- A nonzero entry of the family `0` sits at an even slot. -/
theorem angEntry_zero_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 0 l i ≠ 0 → i % 2 = 0 :=
  parity_of_legendreSlot (legendreSlot_angEntry_zero cb q L l i)

/-- A nonzero entry of the family `1` sits at an even slot. -/
theorem angEntry_one_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 1 l i ≠ 0 → i % 2 = 0 :=
  parity_of_legendreSlot (legendreSlot_angEntry_one cb q L l i)

/-- A nonzero entry of the family `2` sits at an even slot. -/
theorem angEntry_two_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 2 l i ≠ 0 → i % 2 = 0 :=
  parity_of_legendreSlot (legendreSlot_angEntry_two cb q L l i)

/-- A nonzero entry of the family `3` sits at an even slot. -/
theorem angEntry_three_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 3 l i ≠ 0 → i % 2 = 0 :=
  parity_of_legendreSlot (legendreSlot_angEntry_three cb q L l i)

/-- A nonzero entry of the family `4` sits at an even slot. -/
theorem angEntry_four_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 4 l i ≠ 0 → i % 2 = 0 :=
  parity_of_legendreSlot (legendreSlot_angEntry_four cb q L l i)

/-- A nonzero entry of the family `5` sits at an even slot. -/
theorem angEntry_five_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 5 l i ≠ 0 → i % 2 = 0 :=
  parity_of_legendreSlot (legendreSlot_angEntry_five cb q L l i)

/-- A nonzero entry of the family `6` sits at an odd slot. -/
theorem angEntry_six_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 6 l i ≠ 0 → i % 2 = 1 := by
  intro h
  rw [angEntry_six] at h
  have hd : angDist L i = 2 * l + 1 := Nat.eq_of_beq_eq_true (cond_ne_zero h)
  rw [← angDist_mod_two L i, hd]
  omega

/-- A nonzero entry of the family `7` sits at an odd slot. -/
theorem angEntry_seven_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 7 l i ≠ 0 → i % 2 = 1 := by
  intro h
  rw [angEntry_seven] at h
  have hd : angDist L i = 2 * l + 1 := Nat.eq_of_beq_eq_true (cond_ne_zero h)
  rw [← angDist_mod_two L i, hd]
  omega

/-- A nonzero entry of the family `8` sits at an even slot. -/
theorem angEntry_eight_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 8 l i ≠ 0 → i % 2 = 0 := by
  intro h
  rw [angEntry_eight] at h
  have hd : angDist L i % 2 = 0 :=
    Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (cond_ne_zero h)).1
  rw [← angDist_mod_two L i]
  exact hd

/-- A nonzero entry of the family `9` sits at an odd slot. -/
theorem angEntry_nine_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 9 l i ≠ 0 → i % 2 = 1 := by
  intro h
  rw [angEntry_nine] at h
  have hd : angDist L i % 2 ≠ 0 := Nat.ne_of_beq_eq_false
    (Bool.eq_false_of_not_eq_true' (Bool.and_eq_true_iff.mp (cond_ne_zero h)).1)
  rw [← angDist_mod_two L i]
  omega

/-- A nonzero entry of the family `10` sits at an even slot. -/
theorem angEntry_ten_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 10 l i ≠ 0 → i % 2 = 0 := by
  intro h
  rw [angEntry_ten] at h
  have hd : angDist L i = 2 * l := Nat.eq_of_beq_eq_true (cond_ne_zero h)
  rw [← angDist_mod_two L i, hd]
  omega

/-- A nonzero entry of the family `11` sits at an even slot. -/
theorem angEntry_eleven_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 11 l i ≠ 0 → i % 2 = 0 := by
  intro h
  rw [angEntry_eleven] at h
  have hd : angDist L i = 2 * l :=
    Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (cond_ne_zero h)).1
  rw [← angDist_mod_two L i, hd]
  omega

/-- A nonzero entry of the family `12` sits at an even slot. -/
theorem angEntry_twelve_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 12 l i ≠ 0 → i % 2 = 0 := by
  intro h
  rw [angEntry_twelve] at h
  have hd : angDist L i = 2 * l :=
    Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (cond_ne_zero h)).1
  rw [← angDist_mod_two L i, hd]
  omega

/-- A nonzero entry of the family `13` sits at an even slot. -/
theorem angEntry_thirteen_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 13 l i ≠ 0 → i % 2 = 0 :=
  parity_of_legendreSlot (legendreSlot_angEntry_thirteen cb q L l i)

/-- A nonzero entry of the family `14` sits at an even slot. -/
theorem angEntry_fourteen_parity (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 14 l i ≠ 0 → i % 2 = 0 :=
  parity_of_legendreSlot (legendreSlot_angEntry_fourteen cb q L l i)

/-- **The zero pattern of the angular rows.** For every family `κ < 15`, every table, scale,
window, column and slot: a nonzero entry `angEntry cb q L κ l i` sits at a slot `i` of the
parity `angParity κ`. -/
theorem angEntry_parity {cb : ℕ → ℕ} {q L κ l i : ℕ} (hκ : κ < 15) :
    angEntry cb q L κ l i ≠ 0 → i % 2 = angParity κ := by
  interval_cases κ
  · exact angEntry_zero_parity cb q L l i
  · exact angEntry_one_parity cb q L l i
  · exact angEntry_two_parity cb q L l i
  · exact angEntry_three_parity cb q L l i
  · exact angEntry_four_parity cb q L l i
  · exact angEntry_five_parity cb q L l i
  · exact angEntry_six_parity cb q L l i
  · exact angEntry_seven_parity cb q L l i
  · exact angEntry_eight_parity cb q L l i
  · exact angEntry_nine_parity cb q L l i
  · exact angEntry_ten_parity cb q L l i
  · exact angEntry_eleven_parity cb q L l i
  · exact angEntry_twelve_parity cb q L l i
  · exact angEntry_thirteen_parity cb q L l i
  · exact angEntry_fourteen_parity cb q L l i

/-! ### The stored rows -/

/-- **A nonzero signed slot of the stored row sits at a slot of the parity of its family**, for
every family `κ < 15`, every width, every slot `i ≤ 4L` and an entry that fits the slot. -/
theorem signedSlot_angRow_parity {cb : ℕ → ℕ} {W q L κ l i : ℕ} (hκ : κ < 15)
    (hi : i < 4 * L + 1) (hf : FitsSlot W (angEntry cb q L κ l i)) :
    signedSlot W i (angRow cb W q L κ l) ≠ 0 → i % 2 = angParity κ := by
  rw [signedSlot_angRow hi hf]
  exact angEntry_parity hκ

/-- **The rows of a stored family have the parity of the family.** If the stored rows `lam l`,
`l < L`, are the rows `angRow cb W q L κ l` of the family `κ < 15` and their entries at the
slot `k ≤ 4L` fit, then a nonzero signed slot `k` of a stored row has `k % 2 = angParity κ`. -/
theorem signedSlot_lam_parity {cb : ℕ → ℕ} {W q L κ k : ℕ} (hκ : κ < 15) (hk : k < 4 * L + 1)
    {lam : ℕ → ℕ} (hrow : ∀ l < L, lam l = angRow cb W q L κ l)
    (hfit : ∀ l < L, FitsSlot W (angEntry cb q L κ l k)) :
    ∀ l < L, signedSlot W k (lam l) ≠ 0 → k % 2 = angParity κ := fun l hl ↦ by
  rw [hrow l hl]
  exact signedSlot_angRow_parity hκ hk (hfit l hl)

/-! ### Combinations of rows, their roundings and their multiples -/

/-- **A combination of rows vanishes where the rows vanish.** If every nonzero `Λ l`, `l < L`,
gives the property `P` (of the slot), then a nonzero sum `∑_l c_l Λ_l` gives `P`. -/
theorem parity_of_sum_mul_ne_zero {L : ℕ} {c Λ : ℕ → ℤ} {P : Prop}
    (hΛ : ∀ l < L, Λ l ≠ 0 → P) (h : ∑ l ∈ range L, c l * Λ l ≠ 0) : P := by
  obtain ⟨l, hl, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact hΛ l (mem_range.mp hl) (right_ne_zero_of_mul hne)

/-- **Rounding keeps a zero**: for `r ≥ 1`, if `(x + 2^(r-1)) / 2^r` is not zero then `x` is
not zero. -/
theorem ne_zero_of_round_ne_zero {r : ℕ} (hr : 1 ≤ r) {x : ℤ}
    (h : (x + 2 ^ (r - 1)) / 2 ^ r ≠ 0) : x ≠ 0 := by
  intro hx
  apply h
  rw [hx, zero_add]
  exact Int.ediv_eq_zero_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))

/-- **A rounded combination of rows vanishes where the rows vanish** (the entries of `leafU`):
for `r ≥ 1`, a nonzero `(∑_l c_l Λ_l + 2^(r-1)) / 2^r` gives the property of the nonzero
`Λ l`. -/
theorem parity_of_round_sum_mul_ne_zero {L r : ℕ} (hr : 1 ≤ r) {c Λ : ℕ → ℤ} {P : Prop}
    (hΛ : ∀ l < L, Λ l ≠ 0 → P)
    (h : (∑ l ∈ range L, c l * Λ l + 2 ^ (r - 1)) / 2 ^ r ≠ 0) : P :=
  parity_of_sum_mul_ne_zero hΛ (ne_zero_of_round_ne_zero hr h)

/-- **A multiple of a combination of rows vanishes where the rows vanish** (the entries of
`leafF` of one series). -/
theorem parity_of_mul_sum_mul_ne_zero {L : ℕ} {x : ℤ} {c Λ : ℕ → ℤ} {P : Prop}
    (hΛ : ∀ l < L, Λ l ≠ 0 → P) (h : x * ∑ l ∈ range L, c l * Λ l ≠ 0) : P :=
  parity_of_sum_mul_ne_zero hΛ (right_ne_zero_of_mul h)

/-- **A multiple of a sum of two combinations of rows vanishes where both families vanish**
(the entries of `leafF` of two series). -/
theorem parity_of_mul_add_ne_zero {L : ℕ} {x : ℤ} {c₁ c₂ Λ₁ Λ₂ : ℕ → ℤ} {P : Prop}
    (hΛ₁ : ∀ l < L, Λ₁ l ≠ 0 → P) (hΛ₂ : ∀ l < L, Λ₂ l ≠ 0 → P)
    (h : x * (∑ l ∈ range L, c₁ l * Λ₁ l + ∑ l ∈ range L, c₂ l * Λ₂ l) ≠ 0) : P := by
  have hs := right_ne_zero_of_mul h
  by_cases h1 : ∑ l ∈ range L, c₁ l * Λ₁ l = 0
  · rw [h1, zero_add] at hs
    exact parity_of_sum_mul_ne_zero hΛ₂ hs
  · exact parity_of_sum_mul_ne_zero hΛ₁ h1

end NavierStokes.Nonuniqueness.Exact.InverseResidual
