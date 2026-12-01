/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.AngularRowPrograms
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilyValues
public import CAS.Numerics.Binary64Words
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The integer angular rows of the Legendre families against the exact rows

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) multiplies its
scalars with integer rows of coefficients in `θ`. For the eight families built on the even
Legendre polynomials (`κ = 0, …, 5, 13, 14`) an entry `angEntry cb q L κ l i` is a rounded
rational number. How far is it from `2^q` times the coefficient of level 8's exact row, and
which condition on a stored integer gives the same distance without a division?

## The idea

On the window `2L` the coefficient of `P_{2l+2}(cos θ)` at the offset `±2j` from the centre is
`b_{l,j} = C(2(N+j), N+j) C(2(N-j), N-j) / 4^(2N)` with `N = l + 1`, for `j ≤ N`, and `0` at
every other slot: the two halves of `cos (2jθ)` and the factor `2` of the conversion cancel.
The derivative, the polar row and its derivative carry the factors `∓2j` (with the sign of the
side of the slot) and `4j²`. So every exact row of the eight families is, at a slot, a rational
multiple `num / den` of `b_{l,j}`, that is the quotient `x / y` of the integer
`x = num C(2(N+j), N+j) C(2(N-j), N-j) 2^q` by the natural number `y = den 2^(4N)`, over `2^q`.
An integer `e` is within half a unit of `x / y` exactly if `2x ≤ 2ye + y` and `2ye ≤ 2x + y`
(`NearestInt`): two inequalities between products, with no division. The program's entry is
`x / y` rounded half up (`legendreEntry`, `roundDiv`), which satisfies them; a stored integer
that satisfies them is as good. Half a unit is `1 / 2^(q+1)` after the division by `2^q`.

## Main results

* `NearestInt`, `abs_sub_div_le_of_nearestInt`, `abs_div_sub_le_of_nearestInt` (all integers,
  all positive denominators): the two inequalities give the distance `1/2` to the quotient;
  `nearestInt_neg`, `nearestInt_natCast` (signs and natural numbers).
* `nearestInt_roundDiv`, `abs_roundDiv_sub_le`, `abs_roundDiv_div_sub_le` (all integers, all
  positive denominators): `roundDiv` is a nearest integer.
* `legendreCoef`, `nearestInt_legendreEntry`, `abs_div_sub_legendre_le`,
  `abs_legendreEntry_div_sub_le` (all `l`, `j`, all numerators and positive denominators,
  every table that has the two central binomial coefficients): a nearest integer of the scaled
  coefficient, and `legendreEntry` in particular, over `2^q` is within `1 / 2^(q+1)` of
  `num / den · b_{l,j}`.
* `sum_cosLaurent_conversion`, `sum_sinLaurent_conversion` (all `L`, all columns, all weights):
  a sum of cosine or sine rows of the frequencies `2j` with the even conversion at a slot;
  `profScalarLaurent_apply`, `profScalarDerivLaurent_apply`, `profPolarLaurent_apply`,
  `profPolarDerivLaurent_apply` (all `L`, all columns, all slots): the four exact rows at a
  slot.
* `LegendreSlot`, `abs_div_sub_le_of_legendreSlot` (all `L`, all columns, all slots, all
  numerators and denominators): the condition on an integer at a slot of a row of a Legendre
  family, and the distance it gives; `legendreSlot_of_eq`: the entries of the program satisfy
  it.
* `abs_legendreSlot_zero_sub_le`, `abs_legendreSlot_one_sub_le`, `abs_legendreSlot_two_sub_le`,
  `abs_legendreSlot_three_sub_le`, `abs_legendreSlot_four_sub_le`,
  `abs_legendreSlot_five_sub_le`, `abs_legendreSlot_thirteen_sub_le`,
  `abs_legendreSlot_fourteen_sub_le` (all `L`, all columns `l < L`, all slots, every scale
  `q`, every table `cb` that is `Nat.centralBinom` up to `2L`, every integer that satisfies
  the slot condition of the family): the eight Legendre families within `1 / 2^(q+1)` of the
  exact rows.
* `abs_angEntry_zero_sub_le`, `abs_angEntry_one_sub_le`, `abs_angEntry_two_sub_le`,
  `abs_angEntry_three_sub_le`, `abs_angEntry_four_sub_le`, `abs_angEntry_five_sub_le`,
  `abs_angEntry_thirteen_sub_le`, `abs_angEntry_fourteen_sub_le` (the same scope, for the
  entries of the program).

## Relations

The program is `roundDiv`, `legendreEntry`, `angEntry`
(`Exact/InverseResidual/AngularRowPrograms.lean`). The exact rows are
`Determinant.profScalarLaurent`, `profScalarDerivLaurent`, `profPolarLaurent`,
`profPolarDerivLaurent` (`Determinant/ProfileLaurent.lean`). Level 8 has the same comparison
for its own rounding and `L = 150` (`Determinant.resFamExact_eleven` to `resFamExact_fourteen`
and `abs_resRowInt_sub_le`, `Determinant/ResidualFamilyValues.lean`); `Determinant.tDist`,
`sum_range_cosLaurent`, `sum_range_sinLaurent`, `evenAngularConversion_eq_int`,
`evenCosineInt_eq_zero` of that module and PDEAtlas' `evenCosineInt` are used as they are. The
rounding bound of level 8 for a quotient of integers is private
(`Determinant.abs_div_sub_round_le`, `Determinant/EnergyRowTables.lean`);
`abs_sub_div_le_of_nearestInt` is the same bound for every integer with the two inequalities.
The families with exact entries, the sizes and the stored rows are in
`Exact/InverseResidual/AngularRowExact.lean`.

## What stays open

No kernel check of the slot condition of a stored row is written here: `LegendreSlot` is a
proposition, and a program that decides it for the slots of a packed row is the user's.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis Finset
open CAS.Numerics.Binary64Word (beq_eq_false_of_ne)
open NavierStokes.SpectralProfile (evenAngularConversion evenAngularEigenvalue)
open NavierStokes.Nonuniqueness.Determinant (tDist sum_range_cosLaurent sum_range_sinLaurent
  evenCosineInt_eq_zero evenAngularConversion_eq_int profScalarLaurent profScalarDerivLaurent
  profPolarLaurent profPolarDerivLaurent)

/-! ### Nearest integers of a quotient, without a division -/

/-- `e` is a nearest integer of `x / y`, in a form without a division: `2x ≤ 2ye + y` and
`2ye ≤ 2x + y`, that is `|2ye - 2x| ≤ y`. -/
def NearestInt (e x : ℤ) (y : ℕ) : Prop :=
  2 * x ≤ 2 * (y : ℤ) * e + y ∧ 2 * (y : ℤ) * e ≤ 2 * x + y

/-- **A nearest integer is within half a unit of the quotient**, for every positive
denominator. -/
theorem abs_sub_div_le_of_nearestInt {e x : ℤ} {y : ℕ} (hy : 0 < y) (h : NearestInt e x y) :
    |(e : ℝ) - (x : ℝ) / y| ≤ 1 / 2 := by
  unfold NearestInt at h
  have lo : (2 * x : ℝ) ≤ 2 * y * e + y := by exact_mod_cast h.1
  have hi : (2 * y * e : ℝ) ≤ 2 * x + y := by exact_mod_cast h.2
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  rw [show (e : ℝ) - (x : ℝ) / y = (2 * y * e - 2 * x) / (2 * y) by field_simp, abs_div,
    abs_of_pos (show (0 : ℝ) < 2 * y by positivity), div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith

/-- **A nearest integer on the grid `2^-q`.** If `e` is a nearest integer of `x / y` with
`y > 0` and `x / y = 2^q v`, then `e / 2^q` is within `1 / 2^(q+1)` of `v`. -/
theorem abs_div_sub_le_of_nearestInt {e x : ℤ} {y : ℕ} (hy : 0 < y) (h : NearestInt e x y)
    (q : ℕ) (v : ℝ) (hv : (x : ℝ) / y = 2 ^ q * v) :
    |(e : ℝ) / 2 ^ q - v| ≤ 1 / 2 ^ (q + 1) := by
  have h' := abs_sub_div_le_of_nearestInt hy h
  rw [hv] at h'
  have hq : (0 : ℝ) < 2 ^ q := by positivity
  have e' : (e : ℝ) / 2 ^ q - v = ((e : ℝ) - 2 ^ q * v) / 2 ^ q := by
    rw [sub_div, mul_div_cancel_left₀ _ hq.ne']
  rw [e', abs_div, abs_of_pos hq]
  calc |(e : ℝ) - 2 ^ q * v| / 2 ^ q ≤ 1 / 2 / 2 ^ q :=
        div_le_div_of_nonneg_right h' hq.le
    _ = 1 / 2 ^ (q + 1) := by rw [pow_succ, div_div, mul_comm]

/-- The nearest integers of `-x / y` are the negatives of those of `x / y`. -/
theorem nearestInt_neg {e x : ℤ} {y : ℕ} (h : NearestInt e x y) : NearestInt (-e) (-x) y := by
  unfold NearestInt at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The two inequalities between natural numbers give a nearest integer of a quotient of natural
numbers. -/
theorem nearestInt_natCast {m n y : ℕ} (h1 : 2 * n ≤ 2 * y * m + y)
    (h2 : 2 * y * m ≤ 2 * n + y) : NearestInt (m : ℤ) (n : ℤ) y := by
  unfold NearestInt
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-! ### Rounded quotients -/

/-- `roundDiv x y` is the floor of `(2x + y) / (2y)`. -/
theorem roundDiv_eq (x : ℤ) (y : ℕ) : roundDiv x y = (2 * x + y) / ((2 * y : ℕ) : ℤ) :=
  Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _)

/-- `roundDiv x y` is a nearest integer of `x / y`, for every integer `x` and every positive
`y`. -/
theorem nearestInt_roundDiv (x : ℤ) {y : ℕ} (hy : 0 < y) : NearestInt (roundDiv x y) x y := by
  have hD : ((2 * y : ℕ) : ℤ) = 2 * (y : ℤ) := by push_cast; ring
  unfold NearestInt
  rw [roundDiv_eq, hD]
  set r : ℤ := (2 * x + y) / (2 * (y : ℤ))
  have h2y : (0 : ℤ) < 2 * (y : ℤ) := by omega
  have h1 := Int.emod_nonneg (2 * x + y) h2y.ne'
  have h2 := Int.emod_lt_of_pos (2 * x + y) h2y
  have h3 := Int.mul_ediv_add_emod (2 * x + y) (2 * (y : ℤ))
  have lo : (2 * y * r : ℤ) ≤ 2 * x + y := by linarith
  have hi : 2 * x + y < (2 * y * r : ℤ) + 2 * y := by linarith
  constructor <;> linarith

/-- **A rounded quotient is within half a unit of the quotient**, for every integer `x` and
every positive `y`. -/
theorem abs_roundDiv_sub_le (x : ℤ) {y : ℕ} (hy : 0 < y) :
    |(roundDiv x y : ℝ) - (x : ℝ) / y| ≤ 1 / 2 :=
  abs_sub_div_le_of_nearestInt hy (nearestInt_roundDiv x hy)

/-- **A rounded quotient on the grid `2^-q`.** If `x / y = 2^q v` with `y > 0`, then
`roundDiv x y / 2^q` is within `1 / 2^(q+1)` of `v`. -/
theorem abs_roundDiv_div_sub_le (x : ℤ) {y : ℕ} (hy : 0 < y) (q : ℕ) (v : ℝ)
    (hv : (x : ℝ) / y = 2 ^ q * v) :
    |(roundDiv x y : ℝ) / 2 ^ q - v| ≤ 1 / 2 ^ (q + 1) :=
  abs_div_sub_le_of_nearestInt hy (nearestInt_roundDiv x hy) q v hv

/-! ### The Legendre coefficient and its rounded multiples -/

/-- The coefficient of `P_{2l+2}(cos θ)` at the offset `±2j` of the window:
`C(2(N+j), N+j) C(2(N-j), N-j) / 4^(2N)` with `N = l + 1`. -/
def legendreCoef (l j : ℕ) : ℝ :=
  (Nat.centralBinom (l + 1 + j) : ℝ) * Nat.centralBinom (l + 1 - j) / 4 ^ (2 * l + 2)

/-- The scaled multiple of the Legendre coefficient as a quotient of an integer by a natural
number: `num C(2(N+j), N+j) C(2(N-j), N-j) 2^q` over `den 2^(4N)` is
`2^q · num / den · legendreCoef l j`, `N = l + 1`. -/
theorem cast_legendre_quotient (l j q : ℕ) (num : ℤ) (den : ℕ) :
    ((num * ((Nat.centralBinom (l + 1 + j) * Nat.centralBinom (l + 1 - j) * 2 ^ q : ℕ) : ℤ) :
        ℤ) : ℝ) / ((den * 2 ^ (4 * (l + 1)) : ℕ) : ℝ) =
      2 ^ q * ((num : ℝ) / den * legendreCoef l j) := by
  have h4 : (4 : ℝ) ^ (2 * l + 2) = 2 ^ (4 * (l + 1)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    omega
  unfold legendreCoef
  rw [h4]
  push_cast
  ring

/-- **A nearest integer of the scaled Legendre coefficient.** For a table `cb` with the two
central binomial coefficients of `l`, `j`, an integer numerator and a positive denominator: an
integer `e` that is a nearest integer of `num cb(N+j) cb(N-j) 2^q / (den 2^(4N))`, `N = l + 1`,
has `e / 2^q` within `1 / 2^(q+1)` of `num / den · legendreCoef l j`. -/
theorem abs_div_sub_legendre_le {cb : ℕ → ℕ} {l j : ℕ}
    (h1 : cb (l + 1 + j) = Nat.centralBinom (l + 1 + j))
    (h2 : cb (l + 1 - j) = Nat.centralBinom (l + 1 - j)) {q : ℕ} {num e : ℤ} {den : ℕ}
    (hden : 0 < den)
    (hn : NearestInt e (num * ((cb (l + 1 + j) * cb (l + 1 - j) * 2 ^ q : ℕ) : ℤ))
      (den * 2 ^ (4 * (l + 1)))) :
    |(e : ℝ) / 2 ^ q - (num : ℝ) / den * legendreCoef l j| ≤ 1 / 2 ^ (q + 1) := by
  rw [h1, h2] at hn
  exact abs_div_sub_le_of_nearestInt (Nat.mul_pos hden (by positivity)) hn q _
    (cast_legendre_quotient l j q num den)

/-- The entry of the program is a nearest integer of the scaled Legendre coefficient, for every
table, every numerator and every positive denominator. -/
theorem nearestInt_legendreEntry (cb : ℕ → ℕ) (q l j : ℕ) (num : ℤ) {den : ℕ} (hden : 0 < den) :
    NearestInt (legendreEntry cb q l j num den)
      (num * ((cb (l + 1 + j) * cb (l + 1 - j) * 2 ^ q : ℕ) : ℤ)) (den * 2 ^ (4 * (l + 1))) := by
  unfold legendreEntry
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Nat.pow_eq, Int.mul_def, Int.ofNat_eq_natCast]
  exact nearestInt_roundDiv _ (Nat.mul_pos hden (by positivity))

/-- **A Legendre entry is the rounded multiple of the Legendre coefficient.** For a table `cb`
with the two central binomial coefficients of `l`, `j`, an integer numerator and a positive
denominator: `legendreEntry cb q l j num den / 2^q` is within `1 / 2^(q+1)` of
`num / den · legendreCoef l j`, for every scale `q`. -/
theorem abs_legendreEntry_div_sub_le {cb : ℕ → ℕ} {l j : ℕ}
    (h1 : cb (l + 1 + j) = Nat.centralBinom (l + 1 + j))
    (h2 : cb (l + 1 - j) = Nat.centralBinom (l + 1 - j)) (q : ℕ) (num : ℤ) {den : ℕ}
    (hden : 0 < den) :
    |(legendreEntry cb q l j num den : ℝ) / 2 ^ q - (num : ℝ) / den * legendreCoef l j| ≤
      1 / 2 ^ (q + 1) :=
  abs_div_sub_legendre_le h1 h2 hden (nearestInt_legendreEntry cb q l j num hden)

/-! ### The distance and the side of a slot -/

/-- The distance of the slot `i` to the centre `2L`, as the program forms it. -/
def angDist (L i : ℕ) : ℕ := cond (Nat.ble (2 * L) i) (i - 2 * L) (2 * L - i)

/-- The side of the slot `i`: `1` at and right of the centre `2L`, `-1` left of it. -/
def angSign (L i : ℕ) : ℤ := cond (Nat.ble (2 * L) i) 1 (-1)

/-- A test of order of natural numbers that holds. -/
theorem natBle_true {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq.mpr h

/-- A test of order of natural numbers that fails. -/
theorem natBle_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun e ↦ h (Nat.ble_eq.mp e)

/-- A test of equality of natural numbers that holds. -/
theorem natBeq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  rw [h]
  exact Nat.beq_refl b

/-- The program's distance is level 8's distance `tDist` to the centre `2L`. -/
theorem angDist_eq (L i : ℕ) : angDist L i = tDist (2 * L) i := by
  unfold angDist tDist
  by_cases h : 2 * L ≤ i
  · rw [natBle_true h, Bool.cond_true, ite_eq_left h]
  · rw [natBle_false h, Bool.cond_false, ite_eq_right h]

/-- The side of a slot as a real number. -/
theorem cast_angSign (L i : ℕ) : ((angSign L i : ℤ) : ℝ) = if 2 * L ≤ i then 1 else -1 := by
  unfold angSign
  by_cases h : 2 * L ≤ i
  · rw [natBle_true h, Bool.cond_true, ite_eq_left h, Int.cast_one]
  · rw [natBle_false h, Bool.cond_false, ite_eq_right h, Int.cast_neg, Int.cast_one]

/-- A value guarded by a test of equality and a test of order that both hold. -/
theorem cond_beq_and_ble_of {α : Type} {a b c d : ℕ} (h1 : a = b) (h2 : c ≤ d) (x y : α) :
    cond (Nat.beq a b && Nat.ble c d) x y = x := by
  rw [natBeq_true h1, natBle_true h2]
  rfl

/-- A value guarded by a test of equality and a test of order that do not both hold. -/
theorem cond_beq_and_ble_of_not {α : Type} {a b c d : ℕ} (h : ¬ (a = b ∧ c ≤ d)) (x y : α) :
    cond (Nat.beq a b && Nat.ble c d) x y = y := by
  by_cases h1 : a = b
  · rw [natBeq_true h1, natBle_false fun h2 ↦ h (And.intro h1 h2)]
    rfl
  · rw [beq_eq_false_of_ne h1]
    rfl

/-- The natural number `(2l+2)(2l+3)` is the eigenvalue `μ_l`. -/
theorem cast_evenEigenNat (l : ℕ) :
    (((2 * l + 2) * (2 * l + 3) : ℕ) : ℝ) = evenAngularEigenvalue l := by
  unfold evenAngularEigenvalue
  push_cast
  ring

/-! ### Sums of rows of the frequencies `2j` with the even conversion -/

/-- **A sum of cosine rows with the even conversion, at a slot.** For a column `l < L`, a
weight `g` and a slot `i` at the distance `d` from the centre `2L`: the sum over `j ≤ L` of the
rows of `g_j c_{l,j} cos (2jθ)` has the entry `g_{d/2} b_{l,d/2}` if `d` is even and
`d / 2 ≤ l + 1`, and `0` otherwise. -/
theorem sum_cosLaurent_conversion {L : ℕ} (l : Fin L) (g : ℕ → ℝ) (i : ℕ) :
    ∑ j : Fin (L + 1), cosLaurent (2 * L) (2 * j) (g j * (evenAngularConversion L l j : ℝ)) i =
      if tDist (2 * L) i % 2 = 0 ∧ tDist (2 * L) i / 2 ≤ l + 1 then
        g (tDist (2 * L) i / 2) * legendreCoef l (tDist (2 * L) i / 2) else 0 := by
  have hl := l.isLt
  have e : ∑ j : Fin (L + 1),
        cosLaurent (2 * L) (2 * j) (g j * (evenAngularConversion L l j : ℝ)) i =
      ∑ k ∈ range (L + 1), cosLaurent (2 * L) (2 * k)
        (g k * ((evenCosineInt (l + 1) k : ℝ) / 4 ^ (2 * (l : ℕ) + 2))) i := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ cosLaurent (2 * L) (2 * k)
      (g k * ((evenCosineInt (l + 1) k : ℝ) / 4 ^ (2 * (l : ℕ) + 2))) i) (L + 1)]
    exact sum_congr rfl fun j _ ↦ by rw [evenAngularConversion_eq_int]
  rw [e]
  by_cases h1 : tDist (2 * L) i % 2 = 0
  · rw [sum_range_cosLaurent (2 * L) (L + 1) (fun k ↦ 2 * k) _ i (tDist (2 * L) i / 2)
      fun k _ ↦ by omega]
    by_cases h2 : tDist (2 * L) i / 2 ≤ l + 1
    · rw [ite_eq_left (show tDist (2 * L) i / 2 < L + 1 by omega),
        ite_eq_left (And.intro h1 h2), evenCosineInt, ite_eq_left h2]
      unfold legendreCoef
      by_cases h0 : tDist (2 * L) i / 2 = 0
      · rw [ite_eq_left (show 2 * (tDist (2 * L) i / 2) = 0 by omega), ite_eq_left h0]
        push_cast
        ring
      · rw [ite_eq_right (show ¬ 2 * (tDist (2 * L) i / 2) = 0 by omega), ite_eq_right h0]
        push_cast
        ring
    · rw [ite_eq_right (show ¬ (tDist (2 * L) i % 2 = 0 ∧ tDist (2 * L) i / 2 ≤ l + 1) from
          fun h ↦ h2 h.2),
        evenCosineInt_eq_zero (show (l : ℕ) + 1 < tDist (2 * L) i / 2 by omega)]
      simp
  · rw [sum_range_cosLaurent (2 * L) (L + 1) (fun k ↦ 2 * k) _ i (L + 1)
        fun k hk ↦ by omega,
      ite_eq_right (lt_irrefl _),
      ite_eq_right (show ¬ (tDist (2 * L) i % 2 = 0 ∧ tDist (2 * L) i / 2 ≤ l + 1) from
        fun h ↦ h1 h.1)]

/-- **A sum of sine rows with the even conversion, at a slot.** For a column `l < L`, a weight
`g` with `g_0 = 0` and a slot `i` at the distance `d` from the centre `2L`: the sum over
`j ≤ L` of the rows of `g_j c_{l,j} sin (2jθ)` has the entry `± g_{d/2} b_{l,d/2}` if `d` is
even and `d / 2 ≤ l + 1`, with the sign `+` at and right of the centre, and `0` otherwise. -/
theorem sum_sinLaurent_conversion {L : ℕ} (l : Fin L) (g : ℕ → ℝ) (hg : g 0 = 0) (i : ℕ) :
    ∑ j : Fin (L + 1), sinLaurent (2 * L) (2 * j) (g j * (evenAngularConversion L l j : ℝ)) i =
      if tDist (2 * L) i % 2 = 0 ∧ tDist (2 * L) i / 2 ≤ l + 1 then
        (if 2 * L ≤ i then 1 else -1) *
          (g (tDist (2 * L) i / 2) * legendreCoef l (tDist (2 * L) i / 2)) else 0 := by
  have hl := l.isLt
  have e : ∑ j : Fin (L + 1),
        sinLaurent (2 * L) (2 * j) (g j * (evenAngularConversion L l j : ℝ)) i =
      ∑ k ∈ range (L + 1), sinLaurent (2 * L) (2 * k)
        (g k * ((evenCosineInt (l + 1) k : ℝ) / 4 ^ (2 * (l : ℕ) + 2))) i := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ sinLaurent (2 * L) (2 * k)
      (g k * ((evenCosineInt (l + 1) k : ℝ) / 4 ^ (2 * (l : ℕ) + 2))) i) (L + 1)]
    exact sum_congr rfl fun j _ ↦ by rw [evenAngularConversion_eq_int]
  rw [e]
  by_cases h1 : tDist (2 * L) i % 2 = 0 ∧ tDist (2 * L) i ≠ 0
  · rw [sum_range_sinLaurent (2 * L) (L + 1) (fun k ↦ 2 * k) _ i (tDist (2 * L) i / 2)
      fun k _ ↦ by omega]
    by_cases h2 : tDist (2 * L) i / 2 ≤ l + 1
    · rw [ite_eq_left (show tDist (2 * L) i / 2 < L + 1 by omega),
        ite_eq_left (And.intro h1.1 h2), evenCosineInt, ite_eq_left h2,
        ite_eq_right (show ¬ tDist (2 * L) i / 2 = 0 by omega)]
      unfold legendreCoef
      by_cases hs : 2 * L ≤ i
      · rw [ite_eq_left hs, ite_eq_left hs]
        push_cast
        ring
      · rw [ite_eq_right hs, ite_eq_right hs]
        push_cast
        ring
    · rw [ite_eq_right (show ¬ (tDist (2 * L) i % 2 = 0 ∧ tDist (2 * L) i / 2 ≤ l + 1) from
          fun h ↦ h2 h.2),
        evenCosineInt_eq_zero (show (l : ℕ) + 1 < tDist (2 * L) i / 2 by omega)]
      simp
  · rw [sum_range_sinLaurent (2 * L) (L + 1) (fun k ↦ 2 * k) _ i (L + 1)
        fun k hk ↦ by omega,
      ite_eq_right (lt_irrefl _)]
    by_cases h3 : tDist (2 * L) i % 2 = 0
    · have h0 : tDist (2 * L) i = 0 := by omega
      rw [h0]
      simp [hg]
    · rw [ite_eq_right (show ¬ (tDist (2 * L) i % 2 = 0 ∧ tDist (2 * L) i / 2 ≤ l + 1) from
        fun h ↦ h3 h.1)]

/-! ### The four exact rows at a slot -/

/-- The scalar row of the column `l` at the slot `i`: the Legendre coefficient at the half
distance if the distance to the centre is even and at most `2 (l + 1)`, and `0` otherwise. -/
theorem profScalarLaurent_apply {L : ℕ} (l : Fin L) (i : ℕ) :
    profScalarLaurent L l i =
      if tDist (2 * L) i % 2 = 0 ∧ tDist (2 * L) i / 2 ≤ l + 1 then
        legendreCoef l (tDist (2 * L) i / 2) else 0 := by
  have h := sum_cosLaurent_conversion l (fun _ ↦ 1) i
  simp only [one_mul] at h
  exact h

/-- The `θ` derivative of the scalar row of the column `l` at the slot `i`: the side of the
slot times `-2j b_{l,j}` at the half distance `j`, and `0` at the other slots. -/
theorem profScalarDerivLaurent_apply {L : ℕ} (l : Fin L) (i : ℕ) :
    profScalarDerivLaurent L l i =
      if tDist (2 * L) i % 2 = 0 ∧ tDist (2 * L) i / 2 ≤ l + 1 then
        (if 2 * L ≤ i then 1 else -1) *
          (-(2 * ((tDist (2 * L) i / 2 : ℕ) : ℝ)) * legendreCoef l (tDist (2 * L) i / 2))
      else 0 :=
  sum_sinLaurent_conversion l (fun k ↦ -(2 * (k : ℝ))) (by simp) i

/-- The polar row of the column `l` at the slot `i`: the side of the slot times `2j b_{l,j}` at
the half distance `j`, and `0` at the other slots. -/
theorem profPolarLaurent_apply {L : ℕ} (l : Fin L) (i : ℕ) :
    profPolarLaurent L l i =
      if tDist (2 * L) i % 2 = 0 ∧ tDist (2 * L) i / 2 ≤ l + 1 then
        (if 2 * L ≤ i then 1 else -1) *
          (2 * ((tDist (2 * L) i / 2 : ℕ) : ℝ) * legendreCoef l (tDist (2 * L) i / 2))
      else 0 :=
  sum_sinLaurent_conversion l (fun k ↦ 2 * (k : ℝ)) (by simp) i

/-- The `θ` derivative of the polar row of the column `l` at the slot `i`: `4j² b_{l,j}` at
the half distance `j`, and `0` at the other slots. -/
theorem profPolarDerivLaurent_apply {L : ℕ} (l : Fin L) (i : ℕ) :
    profPolarDerivLaurent L l i =
      if tDist (2 * L) i % 2 = 0 ∧ tDist (2 * L) i / 2 ≤ l + 1 then
        2 * ((tDist (2 * L) i / 2 : ℕ) : ℝ) * (2 * ((tDist (2 * L) i / 2 : ℕ) : ℝ)) *
          legendreCoef l (tDist (2 * L) i / 2)
      else 0 := by
  unfold profPolarDerivLaurent
  rw [← sum_cosLaurent_conversion l (fun k ↦ 2 * (k : ℝ) * (2 * (k : ℝ))) i]
  exact sum_congr rfl fun j _ ↦ by
    rw [show 2 * (((j : ℕ) : ℝ)) * (2 * (((j : ℕ) : ℝ)) * (evenAngularConversion L l j : ℝ)) =
      2 * (((j : ℕ) : ℝ)) * (2 * (((j : ℕ) : ℝ))) * (evenAngularConversion L l j : ℝ) by ring]

/-! ### The slot condition of a Legendre family -/

/-- **The condition on an integer at a slot of a row of a Legendre family** with the numerator
`num` and the denominator `den`, on the grid `2^-q`. At the slots whose distance `d` to the
centre `2L` is even with `j = d / 2 ≤ l + 1`: `e` is a nearest integer of
`num cb(N+j) cb(N-j) 2^q / (den 2^(4N))`, `N = l + 1`, in the form without a division
(`NearestInt`). At every other slot: `e = 0`. -/
def LegendreSlot (cb : ℕ → ℕ) (q L l i : ℕ) (num : ℤ) (den : ℕ) (e : ℤ) : Prop :=
  if angDist L i % 2 = 0 ∧ angDist L i / 2 ≤ l + 1 then
    NearestInt e
      (num * ((cb (l + 1 + angDist L i / 2) * cb (l + 1 - angDist L i / 2) * 2 ^ q : ℕ) : ℤ))
      (den * 2 ^ (4 * (l + 1)))
  else e = 0

/-- **The entries of the program satisfy the slot condition.** An integer that is the program's
`legendreEntry` with the numerator `num` and a positive denominator `den` at the slots in the
range, and `0` at the others, satisfies `LegendreSlot` with `num` and `den`. -/
theorem legendreSlot_of_eq {cb : ℕ → ℕ} {q L l i : ℕ} {num e : ℤ} {den : ℕ} (hden : 0 < den)
    (he : e = cond (Nat.beq (angDist L i % 2) 0 && Nat.ble (angDist L i / 2) (l + 1))
      (legendreEntry cb q l (angDist L i / 2) num den) 0) :
    LegendreSlot cb q L l i num den e := by
  unfold LegendreSlot
  rw [he]
  by_cases hin : angDist L i % 2 = 0 ∧ angDist L i / 2 ≤ l + 1
  · rw [ite_eq_left hin, cond_beq_and_ble_of hin.1 hin.2]
    exact nearestInt_legendreEntry cb q l (angDist L i / 2) num hden
  · rw [ite_eq_right hin, cond_beq_and_ble_of_not hin]

/-- **An integer with the slot condition against a multiple of an exact row.** Let `e` satisfy
the slot condition with the numerator `num` and the denominator `den > 0`. Let the exact row
`R` be `V` at the slots whose distance to the centre is even with half at most `l + 1` and `0`
elsewhere, with `c V = num / den · b_{l,j}`. Then `e / 2^q` is within `1 / 2^(q+1)` of
`c R`. -/
theorem abs_div_sub_le_of_legendreSlot {cb : ℕ → ℕ} {q L : ℕ} {l : Fin L} {i : ℕ}
    {c R V : ℝ} {num e : ℤ} {den : ℕ} (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k)
    (hden : 0 < den) (hs : LegendreSlot cb q L l i num den e)
    (hR : R = if tDist (2 * L) i % 2 = 0 ∧ tDist (2 * L) i / 2 ≤ l + 1 then V else 0)
    (hV : c * V = (num : ℝ) / den * legendreCoef l (tDist (2 * L) i / 2)) :
    |(e : ℝ) / 2 ^ q - c * R| ≤ 1 / 2 ^ (q + 1) := by
  have hl := l.isLt
  unfold LegendreSlot at hs
  rw [angDist_eq] at hs
  rw [hR]
  by_cases hin : tDist (2 * L) i % 2 = 0 ∧ tDist (2 * L) i / 2 ≤ l + 1
  · have h2 := hin.2
    have hc1 : cb (l + 1 + tDist (2 * L) i / 2) =
        Nat.centralBinom (l + 1 + tDist (2 * L) i / 2) := hcb _ (by omega)
    have hc2 : cb (l + 1 - tDist (2 * L) i / 2) =
        Nat.centralBinom (l + 1 - tDist (2 * L) i / 2) := hcb _ (by omega)
    rw [ite_eq_left hin] at hs
    rw [ite_eq_left hin, hV]
    exact abs_div_sub_legendre_le hc1 hc2 hden hs
  · rw [ite_eq_right hin] at hs
    rw [ite_eq_right hin, hs, Int.cast_zero, zero_div, mul_zero, sub_zero, abs_zero]
    positivity

/-! ### The eight Legendre families, for an integer with the slot condition -/

/-- **Family `0`: the scalar rows.** An integer with the slot condition of the numerator `1`
and the denominator `1`, over `2^q`, is within `1 / 2^(q+1)` of the entry of
`profScalarLaurent L l`. -/
theorem abs_legendreSlot_zero_sub_le {cb : ℕ → ℕ} {q L : ℕ} {l : Fin L} {i : ℕ} {e : ℤ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (hs : LegendreSlot cb q L l i 1 1 e) :
    |(e : ℝ) / 2 ^ q - profScalarLaurent L l i| ≤ 1 / 2 ^ (q + 1) := by
  have h : |(e : ℝ) / 2 ^ q - 1 * profScalarLaurent L l i| ≤ 1 / 2 ^ (q + 1) :=
    abs_div_sub_le_of_legendreSlot hcb Nat.one_pos hs (profScalarLaurent_apply l i)
      (by push_cast; ring)
  rw [one_mul] at h
  exact h

/-- **Family `1`: the `θ` derivatives of the scalar rows.** An integer with the slot condition
of the numerator `-2 s j` (`s` the side, `j` the half distance of the slot) and the denominator
`1`, over `2^q`, is within `1 / 2^(q+1)` of the entry of `profScalarDerivLaurent L l`. -/
theorem abs_legendreSlot_one_sub_le {cb : ℕ → ℕ} {q L : ℕ} {l : Fin L} {i : ℕ} {e : ℤ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k)
    (hs : LegendreSlot cb q L l i (-2 * (angSign L i * ((angDist L i / 2 : ℕ) : ℤ))) 1 e) :
    |(e : ℝ) / 2 ^ q - profScalarDerivLaurent L l i| ≤ 1 / 2 ^ (q + 1) := by
  have h : |(e : ℝ) / 2 ^ q - 1 * profScalarDerivLaurent L l i| ≤ 1 / 2 ^ (q + 1) :=
    abs_div_sub_le_of_legendreSlot hcb Nat.one_pos hs (profScalarDerivLaurent_apply l i) (by
      rw [angDist_eq]
      generalize tDist (2 * L) i / 2 = j
      push_cast
      rw [cast_angSign]
      ring)
  rw [one_mul] at h
  exact h

/-- **Family `2`: the scalar rows times the eigenvalue.** An integer with the slot condition of
the numerator `(2l+2)(2l+3)` and the denominator `1`, over `2^q`, is within `1 / 2^(q+1)` of
`μ_l` times the entry of `profScalarLaurent L l`. -/
theorem abs_legendreSlot_two_sub_le {cb : ℕ → ℕ} {q L : ℕ} {l : Fin L} {i : ℕ} {e : ℤ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k)
    (hs : LegendreSlot cb q L l i (((2 * (l : ℕ) + 2) * (2 * (l : ℕ) + 3) : ℕ) : ℤ) 1 e) :
    |(e : ℝ) / 2 ^ q - evenAngularEigenvalue l * profScalarLaurent L l i| ≤ 1 / 2 ^ (q + 1) :=
  abs_div_sub_le_of_legendreSlot hcb Nat.one_pos hs (profScalarLaurent_apply l i) (by
    unfold evenAngularEigenvalue
    push_cast
    ring)

/-- **Family `3`: the polar rows over `4 μ_l`.** An integer with the slot condition of the
numerator `2 s j` and the denominator `4 (2l+2)(2l+3)`, over `2^q`, is within `1 / 2^(q+1)` of
the entry of `profPolarLaurent L l` over `4 μ_l`. -/
theorem abs_legendreSlot_three_sub_le {cb : ℕ → ℕ} {q L : ℕ} {l : Fin L} {i : ℕ} {e : ℤ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k)
    (hs : LegendreSlot cb q L l i (2 * (angSign L i * ((angDist L i / 2 : ℕ) : ℤ)))
      (4 * ((2 * (l : ℕ) + 2) * (2 * (l : ℕ) + 3))) e) :
    |(e : ℝ) / 2 ^ q - 1 / (4 * evenAngularEigenvalue l) * profPolarLaurent L l i| ≤
      1 / 2 ^ (q + 1) :=
  abs_div_sub_le_of_legendreSlot hcb (by positivity) hs (profPolarLaurent_apply l i) (by
    unfold evenAngularEigenvalue
    rw [angDist_eq]
    generalize tDist (2 * L) i / 2 = j
    push_cast
    rw [cast_angSign]
    ring)

/-- **Family `4`: the `θ` derivatives of the polar rows over `4 μ_l`.** An integer with the
slot condition of the numerator `j²` and the denominator `(2l+2)(2l+3)`, over `2^q`, is within
`1 / 2^(q+1)` of the entry of `profPolarDerivLaurent L l` over `4 μ_l`. -/
theorem abs_legendreSlot_four_sub_le {cb : ℕ → ℕ} {q L : ℕ} {l : Fin L} {i : ℕ} {e : ℤ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k)
    (hs : LegendreSlot cb q L l i ((angDist L i / 2 * (angDist L i / 2) : ℕ) : ℤ)
      ((2 * (l : ℕ) + 2) * (2 * (l : ℕ) + 3)) e) :
    |(e : ℝ) / 2 ^ q - 1 / (4 * evenAngularEigenvalue l) * profPolarDerivLaurent L l i| ≤
      1 / 2 ^ (q + 1) :=
  abs_div_sub_le_of_legendreSlot hcb (by positivity) hs (profPolarDerivLaurent_apply l i) (by
    rw [angDist_eq, cast_evenEigenNat]
    generalize tDist (2 * L) i / 2 = j
    generalize evenAngularEigenvalue (l : ℕ) = μ
    push_cast
    ring)

/-- **Family `5`: the polar rows over `4`.** An integer with the slot condition of the
numerator `s j` and the denominator `2`, over `2^q`, is within `1 / 2^(q+1)` of a quarter of
the entry of `profPolarLaurent L l`. -/
theorem abs_legendreSlot_five_sub_le {cb : ℕ → ℕ} {q L : ℕ} {l : Fin L} {i : ℕ} {e : ℤ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k)
    (hs : LegendreSlot cb q L l i (angSign L i * ((angDist L i / 2 : ℕ) : ℤ)) 2 e) :
    |(e : ℝ) / 2 ^ q - 1 / 4 * profPolarLaurent L l i| ≤ 1 / 2 ^ (q + 1) :=
  abs_div_sub_le_of_legendreSlot hcb (by decide) hs (profPolarLaurent_apply l i) (by
    rw [angDist_eq]
    generalize tDist (2 * L) i / 2 = j
    push_cast
    rw [cast_angSign]
    ring)

/-- **Family `13`: minus the polar rows over `2 μ_l`.** An integer with the slot condition of
the numerator `-s j` and the denominator `(2l+2)(2l+3)`, over `2^q`, is within `1 / 2^(q+1)`
of minus the entry of `profPolarLaurent L l` over `2 μ_l`. -/
theorem abs_legendreSlot_thirteen_sub_le {cb : ℕ → ℕ} {q L : ℕ} {l : Fin L} {i : ℕ} {e : ℤ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k)
    (hs : LegendreSlot cb q L l i (-(angSign L i * ((angDist L i / 2 : ℕ) : ℤ)))
      ((2 * (l : ℕ) + 2) * (2 * (l : ℕ) + 3)) e) :
    |(e : ℝ) / 2 ^ q - -(1 / (2 * evenAngularEigenvalue l)) * profPolarLaurent L l i| ≤
      1 / 2 ^ (q + 1) :=
  abs_div_sub_le_of_legendreSlot hcb (by positivity) hs (profPolarLaurent_apply l i) (by
    rw [angDist_eq, cast_evenEigenNat]
    generalize tDist (2 * L) i / 2 = j
    generalize evenAngularEigenvalue (l : ℕ) = μ
    push_cast
    rw [cast_angSign]
    ring)

/-- **Family `14`: minus the `θ` derivatives of the polar rows over `2 μ_l`.** An integer with
the slot condition of the numerator `-2 j²` and the denominator `(2l+2)(2l+3)`, over `2^q`, is
within `1 / 2^(q+1)` of minus the entry of `profPolarDerivLaurent L l` over `2 μ_l`. -/
theorem abs_legendreSlot_fourteen_sub_le {cb : ℕ → ℕ} {q L : ℕ} {l : Fin L} {i : ℕ} {e : ℤ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k)
    (hs : LegendreSlot cb q L l i (-((2 * (angDist L i / 2 * (angDist L i / 2)) : ℕ) : ℤ))
      ((2 * (l : ℕ) + 2) * (2 * (l : ℕ) + 3)) e) :
    |(e : ℝ) / 2 ^ q - -(1 / (2 * evenAngularEigenvalue l)) * profPolarDerivLaurent L l i| ≤
      1 / 2 ^ (q + 1) :=
  abs_div_sub_le_of_legendreSlot hcb (by positivity) hs (profPolarDerivLaurent_apply l i) (by
    rw [angDist_eq, cast_evenEigenNat]
    generalize tDist (2 * L) i / 2 = j
    generalize evenAngularEigenvalue (l : ℕ) = μ
    push_cast
    ring)

/-! ### The eight Legendre families of the program -/

/-- **Family `0` of the program: the scalar rows.** The entry over `2^q` is within
`1 / 2^(q+1)` of the entry of `profScalarLaurent L l`. -/
theorem abs_angEntry_zero_sub_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    |(angEntry cb q L 0 l i : ℝ) / 2 ^ q - profScalarLaurent L l i| ≤ 1 / 2 ^ (q + 1) := by
  have hs : LegendreSlot cb q L l i 1 1 (angEntry cb q L 0 l i) :=
    legendreSlot_of_eq Nat.one_pos rfl
  exact abs_legendreSlot_zero_sub_le hcb hs

/-- **Family `1` of the program: the `θ` derivatives of the scalar rows.** The entry over `2^q`
is within `1 / 2^(q+1)` of the entry of `profScalarDerivLaurent L l`. -/
theorem abs_angEntry_one_sub_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    |(angEntry cb q L 1 l i : ℝ) / 2 ^ q - profScalarDerivLaurent L l i| ≤
      1 / 2 ^ (q + 1) := by
  have hs : LegendreSlot cb q L l i (-2 * (angSign L i * ((angDist L i / 2 : ℕ) : ℤ))) 1
      (angEntry cb q L 1 l i) := legendreSlot_of_eq Nat.one_pos rfl
  exact abs_legendreSlot_one_sub_le hcb hs

/-- **Family `2` of the program: the scalar rows times the eigenvalue.** The entry over `2^q`
is within `1 / 2^(q+1)` of `μ_l` times the entry of `profScalarLaurent L l`. -/
theorem abs_angEntry_two_sub_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    |(angEntry cb q L 2 l i : ℝ) / 2 ^ q - evenAngularEigenvalue l * profScalarLaurent L l i| ≤
      1 / 2 ^ (q + 1) := by
  have hs : LegendreSlot cb q L l i (((2 * (l : ℕ) + 2) * (2 * (l : ℕ) + 3) : ℕ) : ℤ) 1
      (angEntry cb q L 2 l i) := legendreSlot_of_eq Nat.one_pos rfl
  exact abs_legendreSlot_two_sub_le hcb hs

/-- **Family `3` of the program: the polar rows over `4 μ_l`.** The entry over `2^q` is within
`1 / 2^(q+1)` of the entry of `profPolarLaurent L l` over `4 μ_l`. -/
theorem abs_angEntry_three_sub_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    |(angEntry cb q L 3 l i : ℝ) / 2 ^ q -
        1 / (4 * evenAngularEigenvalue l) * profPolarLaurent L l i| ≤ 1 / 2 ^ (q + 1) := by
  have hs : LegendreSlot cb q L l i (2 * (angSign L i * ((angDist L i / 2 : ℕ) : ℤ)))
      (4 * ((2 * (l : ℕ) + 2) * (2 * (l : ℕ) + 3))) (angEntry cb q L 3 l i) :=
    legendreSlot_of_eq (by positivity) rfl
  exact abs_legendreSlot_three_sub_le hcb hs

/-- **Family `4` of the program: the `θ` derivatives of the polar rows over `4 μ_l`.** The
entry over `2^q` is within `1 / 2^(q+1)` of the entry of `profPolarDerivLaurent L l` over
`4 μ_l`. -/
theorem abs_angEntry_four_sub_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    |(angEntry cb q L 4 l i : ℝ) / 2 ^ q -
        1 / (4 * evenAngularEigenvalue l) * profPolarDerivLaurent L l i| ≤ 1 / 2 ^ (q + 1) := by
  have hs : LegendreSlot cb q L l i ((angDist L i / 2 * (angDist L i / 2) : ℕ) : ℤ)
      ((2 * (l : ℕ) + 2) * (2 * (l : ℕ) + 3)) (angEntry cb q L 4 l i) :=
    legendreSlot_of_eq (by positivity) rfl
  exact abs_legendreSlot_four_sub_le hcb hs

/-- **Family `5` of the program: the polar rows over `4`.** The entry over `2^q` is within
`1 / 2^(q+1)` of a quarter of the entry of `profPolarLaurent L l`. -/
theorem abs_angEntry_five_sub_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    |(angEntry cb q L 5 l i : ℝ) / 2 ^ q - 1 / 4 * profPolarLaurent L l i| ≤
      1 / 2 ^ (q + 1) := by
  have hs : LegendreSlot cb q L l i (angSign L i * ((angDist L i / 2 : ℕ) : ℤ)) 2
      (angEntry cb q L 5 l i) := legendreSlot_of_eq (by decide) rfl
  exact abs_legendreSlot_five_sub_le hcb hs

/-- **Family `13` of the program: minus the polar rows over `2 μ_l`.** The entry over `2^q` is
within `1 / 2^(q+1)` of minus the entry of `profPolarLaurent L l` over `2 μ_l`. -/
theorem abs_angEntry_thirteen_sub_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    |(angEntry cb q L 13 l i : ℝ) / 2 ^ q -
        -(1 / (2 * evenAngularEigenvalue l)) * profPolarLaurent L l i| ≤ 1 / 2 ^ (q + 1) := by
  have hs : LegendreSlot cb q L l i (-(angSign L i * ((angDist L i / 2 : ℕ) : ℤ)))
      ((2 * (l : ℕ) + 2) * (2 * (l : ℕ) + 3)) (angEntry cb q L 13 l i) :=
    legendreSlot_of_eq (by positivity) rfl
  exact abs_legendreSlot_thirteen_sub_le hcb hs

/-- **Family `14` of the program: minus the `θ` derivatives of the polar rows over `2 μ_l`.**
The entry over `2^q` is within `1 / 2^(q+1)` of minus the entry of `profPolarDerivLaurent L l`
over `2 μ_l`. -/
theorem abs_angEntry_fourteen_sub_le {cb : ℕ → ℕ} {L : ℕ}
    (hcb : ∀ k ≤ 2 * L, cb k = Nat.centralBinom k) (q : ℕ) (l : Fin L) (i : ℕ) :
    |(angEntry cb q L 14 l i : ℝ) / 2 ^ q -
        -(1 / (2 * evenAngularEigenvalue l)) * profPolarDerivLaurent L l i| ≤
      1 / 2 ^ (q + 1) := by
  have hs : LegendreSlot cb q L l i (-((2 * (angDist L i / 2 * (angDist L i / 2)) : ℕ) : ℤ))
      ((2 * (l : ℕ) + 2) * (2 * (l : ℕ) + 3)) (angEntry cb q L 14 l i) :=
    legendreSlot_of_eq (by positivity) rfl
  exact abs_legendreSlot_fourteen_sub_le hcb hs

end NavierStokes.Nonuniqueness.Exact.InverseResidual
