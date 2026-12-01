/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.AngularRowSizes
public import NavierStokes.Nonuniqueness.EvenResidual.TableRows
public import NavierStokes.Nonuniqueness.EvenResidual.AngularNumerators
public import NavierStokes.Nonuniqueness.EvenResidual.PressureLaurent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The integer angular rows of the seven families with exact entries

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) has seven
families of angular rows whose coefficients are integers or half integers: the swirl rows
`sin ((2l+1)θ)`, their derivatives, their quotients by `sin θ`, their angular Laplacian rows,
and the pressure rows `cos 2lθ`, `sin 2lθ`, `-2l sin 2lθ` (`κ = 6, …, 12`). Is the entry
`angEntry cb q L κ l i` over `2^q` the coefficient of level 8's exact row, with no error?

## The idea

A cosine or sine row of one frequency `f` has the entries `a/2` at the two slots at the
distance `f` from the centre (with the sign of the side for a sine, and `a` at the centre for
`f = 0`), and `0` elsewhere. The program tests the distance of the slot against `2l + 1` or
`2l` and writes `2^(q-1)` or `2^q` times an integer, so the two sides agree case by case; the
scale must be positive for the half integers. The quotient row and the Laplacian row are sums
over frequencies of one parity, of which at most one meets the distance of a slot.

## Main results

All for every `L`, every column `l < L`, every slot `i`, every table `cb` (it is not read).

* `angEntry_six_div`, `angEntry_seven_div`, `angEntry_ten_div`, `angEntry_eleven_div` (every
  scale `q > 0`): the entries of the families `6`, `7`, `10`, `11` over `2^q` are the entries
  of `profSwirlLaurent`, `profSwirlDerivLaurent`, `pressLaurent`, `sinLaurent (2L) (2l) 1`.
* `angEntry_eight_div`, `angEntry_nine_div`, `angEntry_twelve_div` (every scale `q`): the
  entries of the families `8`, `9`, `12` over `2^q` are the entries of `profSwirlQuotLaurent`,
  `evenSwirlLapLaurent`, `pressDerivLaurent`.
* `tabTheta_zero`, `tabTheta_one`: the first two table rows are `pressLaurent` and
  `sinLaurent (2L) (2l) 1`.
* `natAbs_angEntry_six_le`, `…_seven_le`, `…_eight_le`, `…_nine_le`, `…_ten_le`,
  `…_eleven_le`, `…_twelve_le`: `|angEntry| ≤ B 2^q` with `B = 1`, `2L`, `1`, `2L²`, `1`, `1`,
  `L`.

## Relations

The program is `angEntry` (`Exact/InverseResidual/AngularRowPrograms.lean`); `angDist`,
`angSign`, `angDist_eq`, `cast_angSign` and the lemmas on the tests are in
`Exact/InverseResidual/AngularRowSound.lean`, `angSign_eq` in
`Exact/InverseResidual/AngularRowSizes.lean`. The exact rows are
`Determinant.profSwirlLaurent`, `profSwirlDerivLaurent`, `profSwirlQuotLaurent`
(`Determinant/ProfileLaurent.lean`), `EvenResidual.evenSwirlLapLaurent`
(`EvenResidual/AngularNumerators.lean`), `EvenResidual.tabTheta` (`EvenResidual/TableRows.lean`),
`EvenResidual.pressLaurent`, `pressDerivLaurent` (`EvenResidual/PressureLaurent.lean`). Level 8
has the same identities for its own tables and `L = 150` (`Determinant.resFamExact_fifteen` to
`resFamExact_seventeen`, `Determinant/ResidualFamilyValues.lean`; `EvenResidual.evenFamExact_two`
to `evenFamExact_five`, `EvenResidual/ExactFamilies.lean`); its
`Determinant.cosLaurent_eq_ite`, `sinLaurent_eq_ite`, `sum_range_cosLaurent`,
`sum_range_sinLaurent` are used as they are.

## What stays open

Nothing for these seven families. The moment row is in
`Exact/InverseResidual/MomentRowSound.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis Finset
open CAS.Numerics.Binary64Word (beq_eq_false_of_ne)
open NavierStokes.Nonuniqueness.Determinant (tDist cosLaurent_eq_ite sinLaurent_eq_ite
  sum_range_cosLaurent sum_range_sinLaurent profSwirlLaurent profSwirlDerivLaurent
  profSwirlQuotLaurent)
open NavierStokes.Nonuniqueness.EvenResidual (evenSwirlLapLaurent tabTheta pressLaurent
  pressDerivLaurent)

/-! ### Tests and powers -/

/-- A value guarded by a failed test of equality and a test of order that holds. -/
theorem cond_not_beq_and_ble_of {α : Type} {a b c d : ℕ} (h1 : a ≠ b) (h2 : c ≤ d) (x y : α) :
    cond (!Nat.beq a b && Nat.ble c d) x y = x := by
  rw [beq_eq_false_of_ne h1, natBle_true h2]
  rfl

/-- A value guarded by a failed test of equality and a test of order, when one of the two is
not so. -/
theorem cond_not_beq_and_ble_of_not {α : Type} {a b c d : ℕ} (h : ¬ (a ≠ b ∧ c ≤ d))
    (x y : α) : cond (!Nat.beq a b && Nat.ble c d) x y = y := by
  by_cases h1 : a = b
  · rw [natBeq_true h1]
    rfl
  · rw [beq_eq_false_of_ne h1, natBle_false fun h2 ↦ h (And.intro h1 h2)]
    rfl

/-- A value guarded by a test of equality that holds and a second one that fails. -/
theorem cond_beq_and_not_beq_of {α : Type} {a b c d : ℕ} (h1 : a = b) (h2 : c ≠ d) (x y : α) :
    cond (Nat.beq a b && !Nat.beq c d) x y = x := by
  rw [natBeq_true h1, beq_eq_false_of_ne h2]
  rfl

/-- A value guarded by a test of equality and the failure of a second one, when one of the two
is not so. -/
theorem cond_beq_and_not_beq_of_not {α : Type} {a b c d : ℕ} (h : ¬ (a = b ∧ c ≠ d))
    (x y : α) : cond (Nat.beq a b && !Nat.beq c d) x y = y := by
  by_cases h1 : a = b
  · have h2 : c = d := by
      by_contra hne
      exact h (And.intro h1 hne)
    rw [natBeq_true h1, natBeq_true h2]
    rfl
  · rw [beq_eq_false_of_ne h1]
    rfl

/-- `2^q = 2 · 2^(q-1)` for a positive `q`. -/
theorem two_pow_eq_two_mul_pred {q : ℕ} (hq : 0 < q) : (2 : ℝ) ^ q = 2 * 2 ^ (q - 1) := by
  rw [← pow_succ']
  congr 1
  omega

/-- The unit of the grid `2^-q`, over `2^q`, is `1`. -/
theorem cast_two_pow_div (q : ℕ) : (((2 ^ q : ℕ) : ℤ) : ℝ) / 2 ^ q = 1 := by
  rw [div_eq_iff (by positivity)]
  push_cast
  ring

/-- Half the unit of the grid `2^-q`, over `2^q`, is `1/2`, for a positive `q`. -/
theorem cast_half_pow_div {q : ℕ} (hq : 0 < q) :
    (((2 ^ (q - 1) : ℕ) : ℤ) : ℝ) / 2 ^ q = 1 / 2 := by
  rw [div_eq_iff (by positivity), two_pow_eq_two_mul_pred hq]
  push_cast
  ring

/-- The side of a slot has absolute value `1`. -/
theorem natAbs_angSign (L i : ℕ) : (angSign L i).natAbs = 1 := by
  rcases angSign_eq L i with h | h <;> simp [h]

/-- An integer chosen by a test is bounded if both choices are. -/
theorem natAbs_cond_le {b : Bool} {x y : ℤ} {m : ℕ} (hx : b = true → x.natAbs ≤ m)
    (hy : y.natAbs ≤ m) : (cond b x y).natAbs ≤ m := by
  cases b
  · exact hy
  · exact hx rfl

/-! ### The entries of the seven families, as the program forms them -/

/-- The entry of the family `6`: `± 2^(q-1)` at the distance `2l + 1`. -/
theorem angEntry_six (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 6 l i = cond (Nat.beq (angDist L i) (2 * l + 1))
      (angSign L i * ((2 ^ (q - 1) : ℕ) : ℤ)) 0 := rfl

/-- The entry of the family `7`: `(2l + 1) 2^(q-1)` at the distance `2l + 1`. -/
theorem angEntry_seven (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 7 l i = cond (Nat.beq (angDist L i) (2 * l + 1))
      (((2 * l + 1 : ℕ) : ℤ) * ((2 ^ (q - 1) : ℕ) : ℤ)) 0 := rfl

/-- The entry of the family `8`: `2^q` at the even distances up to `2l`. -/
theorem angEntry_eight (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 8 l i = cond (Nat.beq (angDist L i % 2) 0 && Nat.ble (angDist L i / 2) l)
      ((2 ^ q : ℕ) : ℤ) 0 := rfl

/-- The entry of the family `9`: at the odd distances `2j + 1` up to `2l + 1`, minus the side
times `2^q` times `2j + 1`, or times `(2l + 1)(l + 1)` for `j = l`. -/
theorem angEntry_nine (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 9 l i =
      cond (!Nat.beq (angDist L i % 2) 0 && Nat.ble (angDist L i / 2) l)
        (-(angSign L i * (((cond (Nat.beq (angDist L i / 2) l) ((2 * l + 1) * (l + 1))
          (2 * (angDist L i / 2) + 1) : ℕ) : ℤ) * ((2 ^ q : ℕ) : ℤ)))) 0 := rfl

/-- The entry of the family `10`: at the distance `2l`, `2^q` for `l = 0` and `2^(q-1)`
otherwise. -/
theorem angEntry_ten (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 10 l i = cond (Nat.beq (angDist L i) (2 * l))
      (cond (Nat.beq l 0) ((2 ^ q : ℕ) : ℤ) ((2 ^ (q - 1) : ℕ) : ℤ)) 0 := rfl

/-- The entry of the family `11`: `± 2^(q-1)` at the distance `2l`, for `l ≠ 0`. -/
theorem angEntry_eleven (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 11 l i = cond (Nat.beq (angDist L i) (2 * l) && !Nat.beq l 0)
      (angSign L i * ((2 ^ (q - 1) : ℕ) : ℤ)) 0 := rfl

/-- The entry of the family `12`: minus the side times `l 2^q` at the distance `2l`, for
`l ≠ 0`. -/
theorem angEntry_twelve (cb : ℕ → ℕ) (q L l i : ℕ) :
    angEntry cb q L 12 l i = cond (Nat.beq (angDist L i) (2 * l) && !Nat.beq l 0)
      (-(angSign L i * (((l : ℕ) : ℤ) * ((2 ^ q : ℕ) : ℤ)))) 0 := rfl

/-! ### The seven families against the exact rows -/

/-- **Family `6`: the swirl rows.** For a positive scale the entry over `2^q` is the entry of
`profSwirlLaurent L l`. -/
theorem angEntry_six_div (cb : ℕ → ℕ) {q : ℕ} (hq : 0 < q) {L : ℕ} (l : Fin L) (i : ℕ) :
    (angEntry cb q L 6 l i : ℝ) / 2 ^ q = profSwirlLaurent L l i := by
  unfold profSwirlLaurent
  rw [angEntry_six, angDist_eq, sinLaurent_eq_ite]
  by_cases hd : tDist (2 * L) i = 2 * l + 1
  · rw [natBeq_true hd, Bool.cond_true,
      ite_eq_left (show tDist (2 * L) i = 2 * (l : ℕ) + 1 ∧ 2 * (l : ℕ) + 1 ≠ 0 from
        And.intro hd (by omega)),
      Int.cast_mul, mul_div_assoc, cast_half_pow_div hq, cast_angSign]
    by_cases hs : 2 * L ≤ i
    · rw [ite_eq_left hs, ite_eq_left hs, one_mul]
    · rw [ite_eq_right hs, ite_eq_right hs]
      ring
  · rw [beq_eq_false_of_ne hd, Bool.cond_false,
      ite_eq_right (show ¬ (tDist (2 * L) i = 2 * (l : ℕ) + 1 ∧ 2 * (l : ℕ) + 1 ≠ 0) from
        fun h ↦ hd h.1), Int.cast_zero, zero_div]

/-- **Family `7`: the derivatives of the swirl rows.** For a positive scale the entry over
`2^q` is the entry of `profSwirlDerivLaurent L l`. -/
theorem angEntry_seven_div (cb : ℕ → ℕ) {q : ℕ} (hq : 0 < q) {L : ℕ} (l : Fin L) (i : ℕ) :
    (angEntry cb q L 7 l i : ℝ) / 2 ^ q = profSwirlDerivLaurent L l i := by
  unfold profSwirlDerivLaurent
  rw [angEntry_seven, angDist_eq, cosLaurent_eq_ite]
  by_cases hd : tDist (2 * L) i = 2 * l + 1
  · rw [natBeq_true hd, Bool.cond_true, ite_eq_left hd,
      ite_eq_right (show ¬ 2 * (l : ℕ) + 1 = 0 by omega), Int.cast_mul, mul_div_assoc,
      cast_half_pow_div hq]
    push_cast
    ring
  · rw [beq_eq_false_of_ne hd, Bool.cond_false, ite_eq_right hd, Int.cast_zero, zero_div]

/-- **Family `8`: the quotients of the swirl rows by `sin θ`.** The entry over `2^q` is the
entry of `profSwirlQuotLaurent L l`, for every scale. -/
theorem angEntry_eight_div (cb : ℕ → ℕ) (q : ℕ) {L : ℕ} (l : Fin L) (i : ℕ) :
    (angEntry cb q L 8 l i : ℝ) / 2 ^ q = profSwirlQuotLaurent L l i := by
  unfold profSwirlQuotLaurent
  rw [angEntry_eight, angDist_eq]
  by_cases h1 : tDist (2 * L) i % 2 = 0
  · rw [sum_range_cosLaurent (2 * L) (l + 1) (fun k ↦ 2 * k) _ i (tDist (2 * L) i / 2)
      fun k _ ↦ by omega]
    by_cases h2 : tDist (2 * L) i / 2 ≤ l
    · rw [cond_beq_and_ble_of h1 h2, cast_two_pow_div,
        ite_eq_left (show tDist (2 * L) i / 2 < l + 1 by omega)]
      by_cases h0 : tDist (2 * L) i / 2 = 0
      · rw [ite_eq_left (show 2 * (tDist (2 * L) i / 2) = 0 by omega), ite_eq_left h0]
      · rw [ite_eq_right (show ¬ 2 * (tDist (2 * L) i / 2) = 0 by omega), ite_eq_right h0]
        norm_num
    · rw [cond_beq_and_ble_of_not (fun h ↦ h2 h.2), Int.cast_zero, zero_div,
        ite_eq_right (show ¬ tDist (2 * L) i / 2 < l + 1 by omega)]
  · rw [sum_range_cosLaurent (2 * L) (l + 1) (fun k ↦ 2 * k) _ i (l + 1)
        fun k hk ↦ by omega,
      ite_eq_right (lt_irrefl _), cond_beq_and_ble_of_not (fun h ↦ h1 h.1), Int.cast_zero,
      zero_div]

/-- **Family `9`: the angular Laplacian rows of the swirl.** The entry over `2^q` is the entry
of `evenSwirlLapLaurent L l`, for every scale. -/
theorem angEntry_nine_div (cb : ℕ → ℕ) (q : ℕ) {L : ℕ} (l : Fin L) (i : ℕ) :
    (angEntry cb q L 9 l i : ℝ) / 2 ^ q = evenSwirlLapLaurent L l i := by
  unfold evenSwirlLapLaurent
  rw [angEntry_nine, angDist_eq, sinLaurent_eq_ite (2 * L) (2 * l + 1)]
  by_cases h1 : tDist (2 * L) i % 2 = 0
  · rw [cond_not_beq_and_ble_of_not (fun h ↦ h.1 h1), Int.cast_zero, zero_div,
      sum_range_sinLaurent (2 * L) l (fun k ↦ 2 * k + 1) _ i l fun k hk ↦ by omega,
      ite_eq_right (lt_irrefl _),
      ite_eq_right (show ¬ (tDist (2 * L) i = 2 * (l : ℕ) + 1 ∧ 2 * (l : ℕ) + 1 ≠ 0) by omega),
      add_zero]
  · by_cases h2 : tDist (2 * L) i / 2 ≤ l
    · rw [cond_not_beq_and_ble_of h1 h2]
      by_cases h3 : tDist (2 * L) i / 2 = l
      · rw [natBeq_true h3, Bool.cond_true,
          sum_range_sinLaurent (2 * L) l (fun k ↦ 2 * k + 1) _ i l fun k hk ↦ by omega,
          ite_eq_right (lt_irrefl _), zero_add,
          ite_eq_left (show tDist (2 * L) i = 2 * (l : ℕ) + 1 ∧ 2 * (l : ℕ) + 1 ≠ 0 by omega),
          div_eq_iff (by positivity)]
        push_cast
        rw [cast_angSign]
        by_cases hs : 2 * L ≤ i
        · rw [ite_eq_left hs, ite_eq_left hs]
          ring
        · rw [ite_eq_right hs, ite_eq_right hs]
          ring
      · rw [beq_eq_false_of_ne h3, Bool.cond_false,
          sum_range_sinLaurent (2 * L) l (fun k ↦ 2 * k + 1) _ i (tDist (2 * L) i / 2)
            fun k _ ↦ by omega,
          ite_eq_left (show tDist (2 * L) i / 2 < l by omega),
          ite_eq_right (show ¬ (tDist (2 * L) i = 2 * (l : ℕ) + 1 ∧ 2 * (l : ℕ) + 1 ≠ 0) by
            omega),
          add_zero]
        generalize tDist (2 * L) i / 2 = j
        rw [div_eq_iff (by positivity)]
        push_cast
        rw [cast_angSign]
        by_cases hs : 2 * L ≤ i
        · rw [ite_eq_left hs, ite_eq_left hs]
          ring
        · rw [ite_eq_right hs, ite_eq_right hs]
          ring
    · rw [cond_not_beq_and_ble_of_not (fun h ↦ h2 h.2), Int.cast_zero, zero_div,
        sum_range_sinLaurent (2 * L) l (fun k ↦ 2 * k + 1) _ i l fun k hk ↦ by omega,
        ite_eq_right (lt_irrefl _),
        ite_eq_right (show ¬ (tDist (2 * L) i = 2 * (l : ℕ) + 1 ∧ 2 * (l : ℕ) + 1 ≠ 0) by
          omega),
        add_zero]

/-- **Family `10`: the pressure rows `cos 2lθ`.** For a positive scale the entry over `2^q` is
the entry of `pressLaurent L l`. -/
theorem angEntry_ten_div (cb : ℕ → ℕ) {q : ℕ} (hq : 0 < q) {L : ℕ} (l : Fin L) (i : ℕ) :
    (angEntry cb q L 10 l i : ℝ) / 2 ^ q = pressLaurent L l i := by
  unfold pressLaurent
  rw [angEntry_ten, angDist_eq, cosLaurent_eq_ite]
  by_cases hd : tDist (2 * L) i = 2 * l
  · rw [natBeq_true hd, Bool.cond_true, ite_eq_left hd]
    by_cases h0 : (l : ℕ) = 0
    · rw [natBeq_true h0, Bool.cond_true, ite_eq_left (show 2 * (l : ℕ) = 0 by omega),
        cast_two_pow_div]
    · rw [beq_eq_false_of_ne h0, Bool.cond_false, ite_eq_right (show ¬ 2 * (l : ℕ) = 0 by omega),
        cast_half_pow_div hq]
  · rw [beq_eq_false_of_ne hd, Bool.cond_false, ite_eq_right hd, Int.cast_zero, zero_div]

/-- **Family `11`: the rows `sin 2lθ`.** For a positive scale the entry over `2^q` is the
entry of the sine row of the frequency `2l` with the amplitude `1`. -/
theorem angEntry_eleven_div (cb : ℕ → ℕ) {q : ℕ} (hq : 0 < q) {L : ℕ} (l : Fin L) (i : ℕ) :
    (angEntry cb q L 11 l i : ℝ) / 2 ^ q = sinLaurent (2 * L) (2 * l) 1 i := by
  rw [angEntry_eleven, angDist_eq, sinLaurent_eq_ite]
  by_cases hd : tDist (2 * L) i = 2 * l ∧ (l : ℕ) ≠ 0
  · rw [cond_beq_and_not_beq_of hd.1 hd.2,
      ite_eq_left (show tDist (2 * L) i = 2 * (l : ℕ) ∧ 2 * (l : ℕ) ≠ 0 from
        And.intro hd.1 (by omega)),
      Int.cast_mul, mul_div_assoc, cast_half_pow_div hq, cast_angSign]
    by_cases hs : 2 * L ≤ i
    · rw [ite_eq_left hs, ite_eq_left hs, one_mul]
    · rw [ite_eq_right hs, ite_eq_right hs]
      ring
  · rw [cond_beq_and_not_beq_of_not hd,
      ite_eq_right (show ¬ (tDist (2 * L) i = 2 * (l : ℕ) ∧ 2 * (l : ℕ) ≠ 0) from
        fun h ↦ hd (And.intro h.1 (by omega))), Int.cast_zero, zero_div]

/-- **Family `12`: the derivatives `-2l sin 2lθ` of the pressure rows.** The entry over `2^q`
is the entry of `pressDerivLaurent L l`, for every scale. -/
theorem angEntry_twelve_div (cb : ℕ → ℕ) (q : ℕ) {L : ℕ} (l : Fin L) (i : ℕ) :
    (angEntry cb q L 12 l i : ℝ) / 2 ^ q = pressDerivLaurent L l i := by
  unfold pressDerivLaurent
  rw [angEntry_twelve, angDist_eq, sinLaurent_eq_ite]
  by_cases hd : tDist (2 * L) i = 2 * l ∧ (l : ℕ) ≠ 0
  · rw [cond_beq_and_not_beq_of hd.1 hd.2,
      ite_eq_left (show tDist (2 * L) i = 2 * (l : ℕ) ∧ 2 * (l : ℕ) ≠ 0 from
        And.intro hd.1 (by omega)),
      div_eq_iff (by positivity)]
    push_cast
    rw [cast_angSign]
    by_cases hs : 2 * L ≤ i
    · rw [ite_eq_left hs, ite_eq_left hs]
      ring
    · rw [ite_eq_right hs, ite_eq_right hs]
      ring
  · rw [cond_beq_and_not_beq_of_not hd,
      ite_eq_right (show ¬ (tDist (2 * L) i = 2 * (l : ℕ) ∧ 2 * (l : ℕ) ≠ 0) from
        fun h ↦ hd (And.intro h.1 (by omega))), Int.cast_zero, zero_div]

/-- The first table row is the pressure row `cos 2lθ`. -/
theorem tabTheta_zero (L : ℕ) (l : Fin L) : tabTheta L 0 l = pressLaurent L l := rfl

/-- The second table row is the sine row of the frequency `2l` with the amplitude `1`. -/
theorem tabTheta_one (L : ℕ) (l : Fin L) : tabTheta L 1 l = sinLaurent (2 * L) (2 * l) 1 := rfl

/-! ### The sizes of the seven families -/

/-- **Family `6`:** `|angEntry| ≤ 2^q`. -/
theorem natAbs_angEntry_six_le (cb : ℕ → ℕ) (q L l i : ℕ) :
    (angEntry cb q L 6 l i).natAbs ≤ 1 * 2 ^ q := by
  rw [angEntry_six, one_mul]
  refine natAbs_cond_le (fun _ ↦ ?_) (by rw [Int.natAbs_zero]; exact Nat.zero_le _)
  rw [Int.natAbs_mul, natAbs_angSign, one_mul, Int.natAbs_natCast]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le q 1)

/-- **Family `7`:** `|angEntry| ≤ 2L · 2^q`, for `l < L`. -/
theorem natAbs_angEntry_seven_le (cb : ℕ → ℕ) (q : ℕ) {L l : ℕ} (hl : l < L) (i : ℕ) :
    (angEntry cb q L 7 l i).natAbs ≤ 2 * L * 2 ^ q := by
  rw [angEntry_seven]
  refine natAbs_cond_le (fun _ ↦ ?_) (by rw [Int.natAbs_zero]; exact Nat.zero_le _)
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (Nat.sub_le q 1))

/-- **Family `8`:** `|angEntry| ≤ 2^q`. -/
theorem natAbs_angEntry_eight_le (cb : ℕ → ℕ) (q L l i : ℕ) :
    (angEntry cb q L 8 l i).natAbs ≤ 1 * 2 ^ q := by
  rw [angEntry_eight, one_mul]
  exact natAbs_cond_le (fun _ ↦ le_of_eq (Int.natAbs_natCast _))
    (by rw [Int.natAbs_zero]; exact Nat.zero_le _)

/-- **Family `9`:** `|angEntry| ≤ 2L² · 2^q`, for `l < L`. -/
theorem natAbs_angEntry_nine_le (cb : ℕ → ℕ) (q : ℕ) {L l : ℕ} (hl : l < L) (i : ℕ) :
    (angEntry cb q L 9 l i).natAbs ≤ 2 * L * L * 2 ^ q := by
  rw [angEntry_nine]
  refine natAbs_cond_le (fun hb ↦ ?_) (by rw [Int.natAbs_zero]; exact Nat.zero_le _)
  have hj : angDist L i / 2 ≤ l := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp hb).2
  rw [Int.natAbs_neg, Int.natAbs_mul, natAbs_angSign, one_mul, Int.natAbs_mul,
    Int.natAbs_natCast, Int.natAbs_natCast]
  refine Nat.mul_le_mul_right _ ?_
  cases Nat.beq (angDist L i / 2) l
  · change 2 * (angDist L i / 2) + 1 ≤ 2 * L * L
    exact le_trans (show 2 * (angDist L i / 2) + 1 ≤ 2 * L by omega)
      (Nat.le_mul_of_pos_right (2 * L) (by omega))
  · change (2 * l + 1) * (l + 1) ≤ 2 * L * L
    exact Nat.mul_le_mul (by omega) (by omega)

/-- **Family `10`:** `|angEntry| ≤ 2^q`. -/
theorem natAbs_angEntry_ten_le (cb : ℕ → ℕ) (q L l i : ℕ) :
    (angEntry cb q L 10 l i).natAbs ≤ 1 * 2 ^ q := by
  rw [angEntry_ten, one_mul]
  refine natAbs_cond_le (fun _ ↦ ?_) (by rw [Int.natAbs_zero]; exact Nat.zero_le _)
  refine natAbs_cond_le (fun _ ↦ le_of_eq (Int.natAbs_natCast _)) ?_
  rw [Int.natAbs_natCast]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le q 1)

/-- **Family `11`:** `|angEntry| ≤ 2^q`. -/
theorem natAbs_angEntry_eleven_le (cb : ℕ → ℕ) (q L l i : ℕ) :
    (angEntry cb q L 11 l i).natAbs ≤ 1 * 2 ^ q := by
  rw [angEntry_eleven, one_mul]
  refine natAbs_cond_le (fun _ ↦ ?_) (by rw [Int.natAbs_zero]; exact Nat.zero_le _)
  rw [Int.natAbs_mul, natAbs_angSign, one_mul, Int.natAbs_natCast]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le q 1)

/-- **Family `12`:** `|angEntry| ≤ L · 2^q`, for `l < L`. -/
theorem natAbs_angEntry_twelve_le (cb : ℕ → ℕ) (q : ℕ) {L l : ℕ} (hl : l < L) (i : ℕ) :
    (angEntry cb q L 12 l i).natAbs ≤ L * 2 ^ q := by
  rw [angEntry_twelve]
  refine natAbs_cond_le (fun _ ↦ ?_) (by rw [Int.natAbs_zero]; exact Nat.zero_le _)
  rw [Int.natAbs_neg, Int.natAbs_mul, natAbs_angSign, one_mul, Int.natAbs_mul,
    Int.natAbs_natCast, Int.natAbs_natCast]
  exact Nat.mul_le_mul_right _ hl.le

end NavierStokes.Nonuniqueness.Exact.InverseResidual
