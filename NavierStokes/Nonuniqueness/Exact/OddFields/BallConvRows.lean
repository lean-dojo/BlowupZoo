/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallRowExact
public import NavierStokes.Nonuniqueness.Exact.OddFields.BallRowPrograms
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddForms

/-!
# Stored conversion columns from a kernel check

## Motivation

The rows of a stored odd field at a node of the ball rule, behind the cross matrix `X` and the
bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46),
are formed with stored columns of integers near `2^g` times the conversion numbers
`Eigenpair.ballConv`. The soundness of the rows asks for the facts `BallConvRows` about these
columns. Which finite test of stored columns gives them?

## The idea

The conversion number of the radial component is a rational number with the denominator
`2^600`, whose numerator this tree stores already for the residual of the eigenpair
(`oddConversionNumerator`). The number of the polar component has the further denominator
`(2l+1)(2l+2)`. So "the stored integer `K` is within one unit of `2^g` times the conversion
number" is an inequality between natural numbers after the denominators are cleared, and the
kernel tests it entry by entry (`ballConvCheck`). The swirl needs no rounding: its integers
are `2^(g+10)` on the diagonal and zero elsewhere. The sums of the absolute values of a column
are tested with them, and the bound of 216 bits of every integer follows from the sum for
`g ≤ 200`.

## Main results

* `abs_sub_le_one_of_nearCheck` (scope: all natural numbers `s`, `b`, `n`, `c`, `G`, `q`,
  `m > 0`, `P > 0`, all reals): a passing test `nearCheck` bounds `|K - t|` by one for
  `K = s - b` and `t m P = -G q (n - c)`.
* `ballConvColOk_spec` (all columns, all rows of numerators, all `g`, `wc`): what a passing
  test of one column gives.
* `abs_sub_ballConv_le_of_ballConvNearOf` (all components, columns and modes, all exponents
  `e` of the denominator, all `g`, `wc`, all biased slots): a stored integer that passes
  `ballConvNearOf e` is within one unit of `2^g · ballConv`, for a conversion number given over
  `2^e`.
* `abs_signedSlot_sub_ballConv_le` (all components, columns and modes, all `g`, `wc`, all
  rows): the case `e = 4 · 150` of the stored numerators, for the signed slots of a column.
* `BallConvRows.of_check` (all `g ≤ 200`, all stored columns that pass, all rows of numerators
  with the exact slots): `BallConvRows`.

## Relations

`BallConvRows`, `ballConv` are in `BallRowExact.lean`, the programs in `BallRowPrograms.lean`.
The numerators are `EigenResidual.oddConversionNumerator` with
`EigenResidual.angularConversion_eq_numerator` (`ExactCert/EigenResidual/OddForms.lean`); the
instance takes the hypothesis on the rows of numerators from `oddTables_sound.conv_slot`
(`ExactCert/EigenResidual/OddSound.lean`). The pattern of the test is
`rowsBoundCheck` with `natAbs_signedSlot_le_of_rowsBoundCheck`
(`ExactCert/OddFields/Bounds.lean`), with SymLean's `natAll_spec` and `natSum_eq_sum`.
`BallRowSound.lean` uses `BallConvRows`; the check of the stored literal is in
`ExactCert/OddCross/`.

## What stays open

No kernel check is in this module. The test accepts any integers within one unit; it does not
ask for the nearest ones.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.Exact.EigenResidual (oddConversionNumerator
  angularConversion_eq_numerator)

/-! ### The test with the exponent as an argument -/

/-- The test of one stored integer against the exact numerator of a conversion number over
`2^e`, with the exponent `e` as an argument: the body of `ballConvNear`
(`BallRowPrograms.lean`) with `2^e` in the place of `2^(4 · 150)`. The statements about the test
are proved for a variable `e`, so that no proof meets a closed power. It is not a kernel
program: no module evaluates it. -/
def ballConvNearOf (e g wc c l j s n : ℕ) : Bool :=
  cond (Nat.beq c 0)
    (nearCheck s (slotBias massWidth) (slotBias wc) n (2 ^ (g + 10)) 1 1 (2 ^ e))
    (cond (Nat.beq c 1)
      (nearCheck s (slotBias massWidth) n (slotBias wc) (2 ^ (g + 9)) (2 * j + 1)
        ((2 * l + 1) * (2 * l + 2)) (2 ^ e))
      (Nat.beq s (cond (Nat.beq j l) (Nat.add (slotBias massWidth) (2 ^ (g + 10)))
        (slotBias massWidth))))

/-- The test `ballConvNear` of the programs is `ballConvNearOf` at the exponent `4 · 150` of the
stored numerators of the odd conversion with 150 columns: the two definitions have the same
body. -/
theorem ballConvNear_eq (g wc c l j s n : ℕ) :
    ballConvNear g wc c l j s n = ballConvNearOf (4 * 150) g wc c l j s n :=
  rfl

/-! ### The test of one integer -/

/-- **A passing test of a stored integer gives a real bound**, for all natural numbers with
`m, P > 0`: if `nearCheck s b n c G q m P` holds, then a real `K = s - b` is within one unit
of every real `t` with `t m P = -G q (n - c)`. The test says
`|(s - b) m P + G q (n - c)| ≤ m P`, and this is `|K - t| m P ≤ m P`. -/
theorem abs_sub_le_one_of_nearCheck {s b n c G q m P : ℕ} {K t : ℝ}
    (h : nearCheck s b n c G q m P = true) (hm : 0 < m) (hP : 0 < P)
    (hK : K = (s : ℝ) - b)
    (ht : t * ((m : ℝ) * P) = -((G : ℝ) * q * ((n : ℝ) - c))) :
    |K - t| ≤ 1 := by
  simp only [nearCheck, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hmP : (0 : ℝ) < (m : ℝ) * P := mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hP)
  have h1' : (s : ℝ) * m * P + G * q * n ≤ b * m * P + G * q * c + m * P := by
    exact_mod_cast h1
  have h2' : (b : ℝ) * m * P + G * q * c ≤ s * m * P + G * q * n + m * P := by
    exact_mod_cast h2
  rw [hK, abs_le]
  constructor
  · refine le_of_mul_le_mul_right ?_ hmP
    linarith
  · refine le_of_mul_le_mul_right ?_ hmP
    linarith

/-- **What a passing test of a column gives**, for every column `X`, every row `N` of
numerators and all `g`, `wc`, `c`, `l`: the column has 150 slots of width `massWidth`, the
absolute values of its 150 signed slots add up to at most `2^(g+10) + 150`, and every slot
passes `ballConvNear`. The program adds `(s - b) + (b - s)` with truncated differences, which
is the absolute value of the signed slot. -/
theorem ballConvColOk_spec {g wc c l N X : ℕ} (h : ballConvColOk g wc c l N X = true) :
    X < 2 ^ (massWidth * 150) ∧
      (∑ j ∈ range 150, (signedSlot massWidth (149 - j) X).natAbs) ≤ 2 ^ (g + 10) + 150 ∧
      ∀ j < 150, ballConvNear g wc c l j (slot massWidth (149 - j) X) (slot wc j N) = true := by
  simp only [ballConvColOk, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e : ∀ j : ℕ, (signedSlot massWidth (149 - j) X).natAbs =
      slot massWidth (149 - j) X - slotBias massWidth +
        (slotBias massWidth - slot massWidth (149 - j) X) := fun j ↦ by
    unfold signedSlot
    omega
  rw [natSum_eq_sum] at h2
  exact ⟨Nat.lt_of_succ_le h1, (sum_congr rfl fun j _ ↦ e j).trans_le h2,
    fun j hj ↦ natAll_spec h3 hj⟩

/-- **A stored integer that passes the test is within one unit of `2^g` times the conversion
number, for every exponent `e` of the denominator**: for every component `c`, column `l` and
mode `j`, all `e`, `g`, `wc`, biased slots `s`, `n`, a real `K = s - slotBias massWidth`, and
the conversion number given as `conv · 2^e = n - slotBias wc`. Radial and polar:
`abs_sub_le_one_of_nearCheck`. Swirl: the integer is `2^(g+10)` or zero, which is
`2^g · ballConv` exactly. The exponent is a variable, so no step meets a closed power. -/
theorem abs_sub_ballConv_le_of_ballConvNearOf {e g wc s n : ℕ} (c : Fin 3) (l j : Fin 150)
    {K : ℝ} (hK : K = (s : ℝ) - (slotBias massWidth : ℕ))
    (hconv : (angularConversion 150 l j : ℝ) * 2 ^ e = (n : ℝ) - (slotBias wc : ℕ))
    (h : ballConvNearOf e g wc c l j s n = true) :
    |K - 2 ^ g * ballConv c l j| ≤ 1 := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = slotBias massWidth := ⟨_, rfl⟩
  obtain ⟨bc, hbc⟩ : ∃ bc : ℕ, bc = slotBias wc := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ e := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    rw [hP]
    exact pow_pos (by norm_num) e
  have hPr : (P : ℝ) = 2 ^ e := by rw [hP, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hb] at hK
  rw [← hbc, ← hPr] at hconv
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases h3 c with rfl | rfl | rfl
  · have h0 : nearCheck s b bc n (2 ^ (g + 10)) 1 1 P = true := by
      rw [hb, hbc, hP]
      exact h
    have hc0 : ballConv 0 l j = 2 ^ 10 * (angularConversion 150 l j : ℝ) := rfl
    refine abs_sub_le_one_of_nearCheck h0 Nat.one_pos hP0 hK ?_
    rw [hc0]
    push_cast
    linear_combination (2 ^ g * 2 ^ 10 : ℝ) * hconv
  · have h1 : nearCheck s b n bc (2 ^ (g + 9)) (2 * (j : ℕ) + 1)
        ((2 * (l : ℕ) + 1) * (2 * (l : ℕ) + 2)) P = true := by
      rw [hb, hbc, hP]
      exact h
    have hμ : (0 : ℝ) < (2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2) := by positivity
    have hc1 : ballConv 1 l j * ((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2)) =
        -(2 ^ 9 * (2 * ((j : ℕ) : ℝ) + 1) * (angularConversion 150 l j : ℝ)) :=
      div_mul_cancel₀ _ hμ.ne'
    refine abs_sub_le_one_of_nearCheck h1 (by positivity) hP0 hK ?_
    push_cast
    linear_combination (2 ^ g * (P : ℝ)) * hc1 -
      (2 ^ g * 2 ^ 9 * (2 * ((j : ℕ) : ℝ) + 1)) * hconv
  · have h2 : Nat.beq s (cond (Nat.beq (j : ℕ) (l : ℕ)) (b + 2 ^ (g + 10)) b) = true := by
      rw [hb]
      exact h
    have hs' := Nat.eq_of_beq_eq_true h2
    rw [hK]
    by_cases hjl : (j : ℕ) = (l : ℕ)
    · have hc2 : ballConv 2 l j = 2 ^ 10 := by
        change (if l = j then (2 : ℝ) ^ 10 else 0) = 2 ^ 10
        rw [ite_eq_left (Fin.ext hjl.symm)]
      have e2 : ((b + 2 ^ (g + 10) : ℕ) : ℝ) - b - 2 ^ g * 2 ^ 10 = 0 := by
        push_cast
        ring
      rw [Nat.beq_eq.mpr hjl, Bool.cond_true] at hs'
      rw [hs', hc2, e2, abs_zero]
      exact zero_le_one
    · have hc2 : ballConv 2 l j = 0 := by
        change (if l = j then (2 : ℝ) ^ 10 else 0) = 0
        rw [ite_eq_right (fun hlj : l = j ↦ hjl (congrArg Fin.val hlj).symm)]
      rw [Bool.eq_false_iff.mpr (fun hb' ↦ hjl (Nat.beq_eq.mp hb')), Bool.cond_false] at hs'
      rw [hs', hc2, mul_zero, sub_zero, sub_self, abs_zero]
      exact zero_le_one

/-- **A stored integer that passes the test is within one unit of `2^g` times the conversion
number**, for every component `c`, column `l` and mode `j`, all `g`, `wc`, every column `X` and
every row `N` whose signed slot `j` is the exact numerator of the conversion number over
`2^600`. It is `abs_sub_ballConv_le_of_ballConvNearOf` at the exponent `4 · 150`, with the
conversion number as its numerator over `2^(4 · 150)` (`angularConversion_eq_numerator`). -/
theorem abs_signedSlot_sub_ballConv_le {g wc N X : ℕ} (c : Fin 3) (l j : Fin 150)
    (hN : signedSlot wc j N = oddConversionNumerator 150 l j)
    (h : ballConvNear g wc c l j (slot massWidth (149 - (j : ℕ)) X) (slot wc j N) = true) :
    |((signedSlot massWidth (149 - (j : ℕ)) X : ℤ) : ℝ) - 2 ^ g * ballConv c l j| ≤ 1 := by
  have hK : ((signedSlot massWidth (149 - (j : ℕ)) X : ℤ) : ℝ) =
      ((slot massWidth (149 - (j : ℕ)) X : ℕ) : ℝ) - (slotBias massWidth : ℕ) := by
    rw [signedSlot, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have hnum : ((slot wc j N : ℕ) : ℝ) - (slotBias wc : ℕ) =
      (oddConversionNumerator 150 l j : ℝ) := by
    have h0 := hN
    rw [signedSlot] at h0
    exact_mod_cast h0
  have hconv : (angularConversion 150 l j : ℝ) * 2 ^ (4 * 150) =
      ((slot wc j N : ℕ) : ℝ) - (slotBias wc : ℕ) := by
    rw [hnum, angularConversion_eq_numerator]
    exact div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)
  rw [ballConvNear_eq] at h
  exact abs_sub_ballConv_le_of_ballConvNearOf c l j hK hconv h

/-! ### The structure from the check -/

/-- **Stored conversion columns that pass the check have `BallConvRows`**, for every `g ≤ 200`,
all columns `col`, and all rows `conv` of numerators whose signed slots are the exact
numerators of the odd conversion over `2^600`: the integers are the signed slots of the
columns. The two loops of the check give `ballConvColOk` for every column
(`ballConvColOk_spec`), every integer is near its conversion number
(`abs_signedSlot_sub_ballConv_le`), and an integer is at most the sum of its column, which is
at most `2^210 + 150`. -/
theorem BallConvRows.of_check {g wc : ℕ} {conv : ℕ → ℕ} {col : ℕ → ℕ → ℕ} (hg : g ≤ 200)
    (hconv : ∀ l < 150, ∀ j < 150, signedSlot wc j (conv l) = oddConversionNumerator 150 l j)
    (h : ballConvCheck g conv wc col = true) :
    BallConvRows g (fun c j l' ↦ signedSlot massWidth (149 - j) (col c l')) col := by
  have hcol : ∀ c < 3, ∀ l < 150, ballConvColOk g wc c l (conv l) (col c l) = true :=
    fun c hc l hl ↦ natAll_spec (natAll_spec h hc) hl
  have hsum : ∀ c < 3, ∀ l < 150,
      (∑ j ∈ range 150, (signedSlot massWidth (149 - j) (col c l)).natAbs) ≤
        2 ^ (g + 10) + 150 :=
    fun c hc l hl ↦ (ballConvColOk_spec (hcol c hc l hl)).2.1
  have hcap : 2 ^ (g + 10) + 150 ≤ 2 ^ 216 := by
    have h1 : 2 ^ (g + 10) ≤ 2 ^ 210 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ 210 + 150 ≤ 2 ^ 216 := by norm_num
    exact (Nat.add_le_add_right h1 150).trans h2
  refine ⟨fun c hc l hl ↦ (ballConvColOk_spec (hcol c hc l hl)).1, fun _ _ _ _ _ _ ↦ rfl,
    ?_, ?_, hsum⟩
  · intro c hc j hj l hl
    have h1 : (signedSlot massWidth (149 - j) (col c l)).natAbs ≤
        ∑ i ∈ range 150, (signedSlot massWidth (149 - i) (col c l)).natAbs :=
      single_le_sum (f := fun i ↦ (signedSlot massWidth (149 - i) (col c l)).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hj)
    exact (h1.trans (hsum c hc l hl)).trans hcap
  · intro c l j
    exact abs_signedSlot_sub_ballConv_le c l j (hconv l l.isLt j j.isLt)
      ((ballConvColOk_spec (hcol c c.isLt l l.isLt)).2.2 j j.isLt)

end NavierStokes.Nonuniqueness.Exact.OddFields
