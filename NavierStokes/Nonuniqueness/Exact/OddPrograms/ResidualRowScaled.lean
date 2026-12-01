/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualExactSeries
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.AngularRowSound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Level 8's exact fractions of the angular rows, rounded on any grid

## Motivation

Level 8 has the entries of its angular rows as exact fractions `resNum f l t / resDen f l` and
rounds them to the grid `2^-52` with `symRound` (`resRowInt`). A program that reads the rows on
another grid rounds the same fractions with another power of two. How far is such an entry
from the exact row, and at which slots can it be different from zero?

## The idea

Level 8's rounding `symRound` gives a nearest integer in the sense of the even program
(`NearestInt`), and a multiple by `-1`, `0` or `1` of a nearest integer is a nearest integer of
the multiple. So the rounded number over `2^q`, with a sign, is within `1 / 2^(q+1)` of
`2^e / 2^q` times the fraction, and the fraction is the entry of level 8's exact row
`resFamExact f l`. A zero numerator gives a zero entry, and every family of level 8 has its
nonzero numerators on the slots of one parity: each numerator tests the distance of the slot
to the centre `300`, and the distance has the parity of the slot.

## Main results

Rounding (scope: all integers, all positive denominators).

* `nearestInt_symRound`: `symRound a b` is a nearest integer of `a / b`. An `example` derives
  level 8's bound `Determinant.abs_div_sub_symRound_le` from it.
* `nearestInt_mul_of_natAbs_le_one`: a multiple by `-1`, `0` or `1` of a nearest integer is a
  nearest integer of the multiple.

Level 8's fractions on any grid (scope: the eighteen families, all slots, every scale; the
columns `l < 150` where the exact row enters).

* `resRowScaled e f l t` (definition): `2^e` times the fraction, rounded.
  `resRowScaled_fiftyTwo`: level 8's `resRowInt` is the case `e = 52`.
* `resDist_mod_two`, `resNum_eq_zero_of_mod_two_ne`, `resRowScaled_eq_zero`,
  `resRowScaled_eq_zero_of_mod_two_ne`: the numerators and the entries vanish off the parity
  `resPar f` of the family.
* `abs_mul_resRowScaled_div_sub_le`, `abs_div_sub_le_of_eq_mul_resRowScaled`,
  `abs_resRowScaled_div_sub_le`: the distance to the exact row `resFamExact f l`, with a sign
  and a change of grid. An `example` derives level 8's `abs_resRowInt_sub_le` from the last.
* `angularMu_eq_angularEigenvalue` (all columns): the two names of `(2l+1)(2l+2)` agree.

## Relations

Level 8: `Determinant.resNum`, `resDen`, `resDist`, `resRowInt`
(`Determinant/ResidualFamilies.lean`), `resDen_pos`, `resFamExact`, `resFamExact_eq`,
`abs_resRowInt_sub_le` (`Determinant/ResidualFamilyValues.lean`), `resPar`
(`Determinant/ResidualSeriesBounds.lean`), `symRound`, `symRound_zero`,
`abs_div_sub_symRound_le` (`Determinant/EnergyRowTables.lean`), `angularMu`
(`Determinant/EnergySpec.lean`); `Eigenpair.angularEigenvalue`
(`Profile/Eigenpair/AngularEigenfunction.lean`). The even program: `NearestInt`,
`nearestInt_roundDiv`, `nearestInt_neg`, `roundDiv_eq`, `abs_sub_div_le_of_nearestInt`,
`abs_div_sub_le_of_nearestInt` (`Exact/InverseResidual/AngularRowSound.lean`). Used by
`AngularRowSound.lean` of this folder, for the entries `oddAngEntry` of the odd program.

## What stays open

Nothing here. The sizes of the entries are not bounded: a program gets them from a kernel
check of its stored rows.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open NavierStokes.Nonuniqueness.Determinant (symRound)

/-! ### Level 8's rounding gives a nearest integer -/

/-- **A multiple by `-1`, `0` or `1` of a nearest integer is a nearest integer** of the same
multiple of the numerator, for every denominator. -/
theorem nearestInt_mul_of_natAbs_le_one {s e x : ℤ} {y : ℕ} (hs : s.natAbs ≤ 1)
    (h : NearestInt e x y) : NearestInt (s * e) (s * x) y := by
  have h3 : s = 0 ∨ s = 1 ∨ s = -1 := by omega
  rcases h3 with rfl | rfl | rfl
  · rw [zero_mul, zero_mul]
    unfold NearestInt
    constructor <;> omega
  · rw [one_mul, one_mul]
    exact h
  · rw [neg_one_mul, neg_one_mul]
    exact nearestInt_neg h

/-- **Level 8's rounding gives a nearest integer**: `symRound a b` is a nearest integer of
`a / b`, for every integer `a` and every positive `b`. It takes halves away from zero, where
`roundDiv` takes them up; both satisfy the two inequalities of `NearestInt`. This is the
integer form of level 8's bound `Determinant.abs_div_sub_symRound_le`,
`|a / b - symRound a b| ≤ 1 / 2`; the `example` after this statement derives that bound from
it. -/
theorem nearestInt_symRound (a : ℤ) {b : ℕ} (hb : 0 < b) : NearestInt (symRound a b) a b := by
  have hD : ((2 * b : ℕ) : ℤ) = 2 * (b : ℤ) := by push_cast; ring
  have hr : ∀ x : ℤ, (2 * x + b) / (2 * (b : ℤ)) = roundDiv x b := fun x ↦ by
    rw [roundDiv_eq, hD]
  unfold symRound
  by_cases h : 0 ≤ a
  · rw [ite_eq_left h, hr]
    exact nearestInt_roundDiv a hb
  · rw [ite_eq_right h, hr]
    have h' := nearestInt_neg (nearestInt_roundDiv (-a) hb)
    rwa [neg_neg] at h'

/-- Level 8's bound of its rounding, `Determinant.abs_div_sub_symRound_le`, is
`nearestInt_symRound` read as an inequality between real numbers
(`abs_sub_div_le_of_nearestInt`). -/
example : type_of% @Determinant.abs_div_sub_symRound_le := by
  intro a b hb
  rw [abs_sub_comm]
  exact abs_sub_div_le_of_nearestInt hb (nearestInt_symRound a hb)

end NavierStokes.Nonuniqueness.Exact.InverseResidual

namespace NavierStokes.Nonuniqueness.Determinant

open NavierStokes.SpectralProfile.Eigenpair (angularEigenvalue)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (NearestInt nearestInt_symRound
  nearestInt_mul_of_natAbs_le_one abs_div_sub_le_of_nearestInt)

/-! ### Level 8's exact fractions on any grid -/

/-- **The entry of level 8's family `f` on the grid `2^-e`**: `2^e` times the exact fraction
`resNum f l t / resDen f l` of the column `l` at the slot `t`, rounded to the nearest integer
with `symRound`. Level 8's `resRowInt` is the case `e = 52`. -/
def resRowScaled (e f l t : ℕ) : ℤ :=
  symRound (((2 ^ e : ℕ) : ℤ) * resNum f l t) (resDen f l)

/-- Level 8's rounded rows are the entries on the grid `2^-52`, for every family, column and
slot. -/
theorem resRowScaled_fiftyTwo (f l t : ℕ) : resRowScaled 52 f l t = resRowInt f l t := rfl

/-- A zero numerator gives a zero entry, on every grid, for every family, column and slot. -/
theorem resRowScaled_eq_zero {f l t : ℕ} (e : ℕ) (h : resNum f l t = 0) :
    resRowScaled e f l t = 0 := by
  rw [resRowScaled, h, mul_zero, symRound_zero (resDen_pos f l)]

/-- A slot and its distance to the centre `300` have the same parity, for every slot. -/
theorem resDist_mod_two (t : ℕ) : resDist t % 2 = t % 2 := by
  unfold resDist
  simp only [Nat.add_eq, Nat.sub_eq]
  omega

/-- **Every family of level 8 has its nonzero numerators on the slots of one parity.** For the
eighteen families, every column `l` and every slot `t`: if the parity of `t` is not `resPar f`
(`1` for the families of odd frequencies, `0` for the others), then `resNum f l t = 0`. Level 8
stores the entries of that parity only; this is the reason. -/
theorem resNum_eq_zero_of_mod_two_ne {f : ℕ} (hf : f < 18) (l : ℕ) {t : ℕ}
    (h : t % 2 ≠ resPar f) : resNum f l t = 0 := by
  have hd := resDist_mod_two t
  -- There are 36 cases, a parity of `t` and a family. Where the parity is that of the family,
  -- `h` is `p ≠ resPar f` at numerals with `resPar f = p` by `rfl`. In the others the numerator
  -- is unfolded, and every branch whose test holds contradicts `hd`.
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;> rw [ht] at h hd <;> interval_cases f <;>
    first
    | exact (h rfl).elim
    | (simp only [resNum, Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
        Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> omega)

/-- **An entry of a family of level 8 off the parity of the family is zero**, on every grid:
for the eighteen families, every column and every slot `t` with `t % 2 ≠ resPar f`. -/
theorem resRowScaled_eq_zero_of_mod_two_ne {f : ℕ} (hf : f < 18) (e l : ℕ) {t : ℕ}
    (h : t % 2 ≠ resPar f) : resRowScaled e f l t = 0 :=
  resRowScaled_eq_zero e (resNum_eq_zero_of_mod_two_ne hf l h)

/-- **A signed entry on the grid `2^-q` against a multiple of the exact row.** For the eighteen
families, the columns `l < 150`, every slot, every scale `e` of the rounding and every grid
`q`: let `s` be `-1`, `0` or `1` and `c 2^q = s 2^e`. Then `s` times the entry of the family on
the grid `2^-e`, over `2^q`, is within `1 / 2^(q+1)` of `c` times the entry of the exact row
`resFamExact f l`. -/
theorem abs_mul_resRowScaled_div_sub_le {f l : ℕ} (hf : f < 18) (hl : l < 150) (e q t : ℕ)
    {s : ℤ} {c : ℝ} (hs : s.natAbs ≤ 1) (hc : c * 2 ^ q = s * 2 ^ e) :
    |((s * resRowScaled e f l t : ℤ) : ℝ) / 2 ^ q - c * resFamExact f l t| ≤
      1 / 2 ^ (q + 1) := by
  have hy := resDen_pos f l
  have hr : NearestInt (resRowScaled e f l t) (((2 ^ e : ℕ) : ℤ) * resNum f l t)
      (resDen f l) := nearestInt_symRound _ hy
  refine abs_div_sub_le_of_nearestInt hy (nearestInt_mul_of_natAbs_le_one hs hr) q _ ?_
  rw [resFamExact_eq hf hl t]
  push_cast
  linear_combination (-((resNum f l t : ℝ) / (resDen f l : ℝ))) * hc

/-- **An integer that is a signed entry of a family, against a multiple of the exact row.**
The statement `abs_mul_resRowScaled_div_sub_le` for an integer `x` with
`x = s resRowScaled e f l t` and a real number `v` with `v = c resFamExact f l t`: `x` over
`2^q` is within `1 / 2^(q+1)` of `v`, for `s` one of `-1`, `0`, `1` and `c 2^q = s 2^e`. -/
theorem abs_div_sub_le_of_eq_mul_resRowScaled {f l : ℕ} (hf : f < 18) (hl : l < 150)
    {e q t : ℕ} {s x : ℤ} {c v : ℝ} (hx : x = s * resRowScaled e f l t) (hs : s.natAbs ≤ 1)
    (hc : c * 2 ^ q = s * 2 ^ e) (hv : v = c * resFamExact f l t) :
    |(x : ℝ) / 2 ^ q - v| ≤ 1 / 2 ^ (q + 1) := by
  rw [hx, hv]
  exact abs_mul_resRowScaled_div_sub_le hf hl e q t hs hc

/-- **The entries on the grid `2^-e` against the exact row.** For the eighteen families, the
columns `l < 150`, every slot and every scale `e`: the entry over `2^e` is within
`1 / 2^(e+1)` of the entry of the exact row `resFamExact f l`. -/
theorem abs_resRowScaled_div_sub_le {f l : ℕ} (hf : f < 18) (hl : l < 150) (e t : ℕ) :
    |(resRowScaled e f l t : ℝ) / 2 ^ e - resFamExact f l t| ≤ 1 / 2 ^ (e + 1) := by
  have h := abs_mul_resRowScaled_div_sub_le hf hl e e t (s := 1) (c := 1) (by decide)
    (by rw [Int.cast_one])
  rwa [one_mul, one_mul] at h

/-- Level 8's bound of its rounded rows, `abs_resRowInt_sub_le`, is the case `e = 52` of
`abs_resRowScaled_div_sub_le`. -/
example : type_of% @abs_resRowInt_sub_le := by
  intro _ _ hf hl t
  exact abs_resRowScaled_div_sub_le hf hl 52 t

/-- Level 8's `angularMu` at a column is the angular eigenvalue `(2l+1)(2l+2)` of the column,
for every number of columns. -/
theorem angularMu_eq_angularEigenvalue {L : ℕ} (l : Fin L) :
    angularMu l = angularEigenvalue l := rfl

end NavierStokes.Nonuniqueness.Determinant
