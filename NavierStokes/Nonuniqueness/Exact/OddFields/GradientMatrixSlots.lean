/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientMatrix

/-!
# The packed columns of the gradient matrices meet the conditions of the row program

## Motivation

`Eigenpair.rowFormFive_le_rowGramOf` (`Exact/OddFields/GradientRowProgram.lean`) bounds the row
form of the gradient by the form of two row Gram matrices, for the gradient bound (4.82) of
Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43). It asks that the packed columns
of the six integer matrices hold their entries, that the entries are at most `2^216` in
absolute value, and that the six forms are above the scaled Gram forms. Do the columns
`gradientCol T` and the matrices `gradientEntry T` of the gradient programs meet these
hypotheses?

## The idea

An entry of `gradientEntry T t c` is zero, a diagonal number `2 angularDiag 0 l`,
`tangentialDiag l` or `angularDiag 1 l`, a swirl entry `swirlEntry`, or a tangential swirl
entry. The first kinds are at most `2^214`: `tangentialDiag l` is a quotient of
`((2l+1)(2l+2) - 2) 2^195 ≤ 299 · 300 · 2^195` plus one, for `l < 150`. A tangential swirl
entry is a quotient plus the difference of two slots of width `204`. The quotient is at most
`2(l+1)(l'+1) 2^195 ≤ 2^211` for `l, l' < 150`, because its other factor is at most one: on
the diagonal it is `(4s²-2)/(4s²-1)`, and off it `(x + y)/(x y)` with `x = 4d²-1 ≥ 2` and
`y = 4s²-1 ≥ 2`. A slot is below `2^204` for every table. So every entry is at most `2^216`,
it fits a slot of width `massWidth = 368`, and the signed slot `149 - l` of the packed column
returns it.

The six form hypotheses are the six theorems of `GradientMatrix.lean` with the diagonal forms
written as sums over `Fin 150` and the constants `C₀ = 2^213`, `C₁ = 2^195`, `C₂ = 2^211`.

## Main results

* `tangentialDiag_le`, `natAbs_swirlTangentialEntry_le` (scope: all tables, all `l, l' < 150`):
  the sizes `2^213` and `2^212`.
* `natAbs_gradientEntry_le_of_lt`, `signedSlot_gradientCol_of_lt` (all tables, all triples `t`
  and components `c`, all `l, l' < 150`): an entry is at most `2^216` in absolute value, and
  the signed slot `149 - l` of the packed column `l'` holds it.
* `natAbs_gradientEntry_le`, `signedSlot_gradientCol` (all tables): the same two statements in
  the shapes of the hypotheses `hMb` and `hM` of `Eigenpair.rowFormFive_le_rowGramOf`, with
  `Mcol = gradientCol T` and `M = gradientEntry T`.
* `gradientEntry_zero_zero_form_le`, `gradientEntry_zero_one_form_nonneg`,
  `gradientEntry_zero_two_form_le`, `gradientEntry_one_zero_form_le`,
  `gradientEntry_one_one_form_le`, `gradientEntry_one_two_form_le` (all tables, all vectors;
  the last one for every table that passes `oddReciprocalCheck 195 302`): the hypotheses `h00`
  to `h12` of that theorem for `C₀ = 2^213`, `C₁ = 2^195`, `C₂ = 2^211`.

## Relations

Uses `natAbs_swirlEntry_le`, `angularDiag_le` (`AngularMatrix.lean`), `gradientCol_lt`,
`sum_sum_mul_mul_eq_of_diag` and the six form theorems of `GradientMatrix.lean`,
`CAS.Numerics.slot_lt`, `fitsSlot_of_natAbs_le`, `signedSlot_biasedPack`
(`CAS/Numerics/PackedSlots.lean`), `angularEigenvalue`
(`Profile/Eigenpair/AngularEigenfunction.lean`). The hypothesis `hMlt` of
`rowFormFive_le_rowGramOf` is `fun t _ k _ l' _ ↦ gradientCol_lt T t k l'`. The mass twins are
`natAbs_angularEntry_le` and `signedSlot_massCol` (`AngularMatrix.lean`), which need no bound
on the columns.

## What stays open

Nothing for the hypotheses of the row program: `rowFormFive_le_gradientRowGram`
(`GradientRowFinal.lean`) applies `rowFormFive_le_rowGramOf` to the lemmas of this module, with
the same constants. The table of the November
data passes `oddReciprocalCheck 195 302`: `oddReciprocalTable_check`
(`ExactCert/OddFields/GradientPrograms.lean`), a kernel check. This module does not import it.
(4.82) is a theorem with no hypothesis (`OddMatrix.grad_amplification_le`,
`ExactCert/OddMatrix/GradientTest.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.SpectralProfile.Eigenpair NavierStokes.Nonuniqueness.FiniteRank
open Finset

/-! ### Sizes -/

/-- The diagonal of the row `A` of triple `1` is at most `2^213`, for every column `l < 150`:
the quotient is at most its numerator `((2l+1)(2l+2) - 2) 2^195 ≤ 299 · 300 · 2^195`. -/
theorem tangentialDiag_le {l : ℕ} (hl : l < 150) : tangentialDiag l ≤ 2 ^ 213 := by
  have hD : tangentialDiag l =
      ((2 * l + 1) * (2 * l + 2) - 2) * 2 ^ 195 / (4 * l + 3) + 1 := rfl
  have h1 : (2 * l + 1) * (2 * l + 2) ≤ 299 * 300 := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (2 * l + 1) * (2 * l + 2) - 2 ≤ 299 * 300 := by omega
  have h3 : ((2 * l + 1) * (2 * l + 2) - 2) * 2 ^ 195 / (4 * l + 3) ≤ 299 * 300 * 2 ^ 195 :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_right (2 ^ 195) h2)
  have h4 : 299 * 300 * 2 ^ 195 + 1 ≤ 2 ^ 213 := by norm_num
  rw [hD]
  exact Nat.le_trans (Nat.add_le_add_right h3 1) h4

/-- **The tangential swirl entries are at most `2^212` in absolute value**, for every table
`T` and all `l, l' < 150`. The moment part is a quotient of `2(l+1)(l'+1) 2^195 ≤ 2^211` times a
factor that is at most the divisor, with `2^16` on the diagonal, and the two slots of the table
are below `2^204` whatever the table holds. -/
theorem natAbs_swirlTangentialEntry_le (T : ℕ) {l l' : ℕ} (hl : l < 150) (hl' : l' < 150) :
    (swirlTangentialEntry T l l').natAbs ≤ 2 ^ 212 := by
  have hA : 2 * (l + 1) * (l' + 1) * 2 ^ 195 ≤ 2 ^ 211 := by
    have h1 : 2 * (l + 1) * (l' + 1) ≤ 2 * 150 * 150 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
    have h2 : 2 * 150 * 150 * 2 ^ 195 ≤ 2 ^ 211 := by norm_num
    exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ 195) h1) h2
  have hsl : slot 204 (l + l' + 2) T + slot 204 ((l - l') + (l' - l)) T ≤
      2 ^ 204 + 2 ^ 204 :=
    Nat.add_le_add (Nat.le_of_lt (slot_lt 204 _ T)) (Nat.le_of_lt (slot_lt 204 _ T))
  have hW := Int.natAbs_sub_le (Int.ofNat (slot 204 (l + l' + 2) T))
    (Int.ofNat (slot 204 ((l - l') + (l' - l)) T))
  rw [Int.natAbs_ofNat', Int.natAbs_ofNat'] at hW
  have hW' := Nat.le_trans hW hsl
  have h212 : 2 ^ 211 + (2 ^ 204 + 2 ^ 204) ≤ 2 ^ 212 := by norm_num
  have h212' : 2 ^ 211 + 2 ^ 16 + (2 ^ 204 + 2 ^ 204) ≤ 2 ^ 212 := by norm_num
  have hS : 0 < l + l' + 2 := by omega
  have hS2 : 2 ≤ 4 * (l + l' + 2) ^ 2 - 1 := by
    have := pow_pos hS 2
    omega
  unfold swirlTangentialEntry
  refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
  cases h : Nat.beq l l'
  · -- off the diagonal
    have hne : l ≠ l' := by
      intro e
      rw [e, Nat.beq_refl] at h
      exact absurd h (by decide)
    have hd2 : 2 ≤ 4 * ((l - l') + (l' - l)) ^ 2 - 1 := by
      have := pow_pos (show 0 < (l - l') + (l' - l) by omega) 2
      omega
    have hBD : 4 * ((l - l') + (l' - l)) ^ 2 + 4 * (l + l' + 2) ^ 2 - 2 ≤
        (4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1) := by
      have hmul := Nat.add_le_mul hd2 hS2
      omega
    have hQ : 2 * (l + 1) * (l' + 1) * 2 ^ 195 *
        (4 * ((l - l') + (l' - l)) ^ 2 + 4 * (l + l' + 2) ^ 2 - 2) /
          ((4 * ((l - l') + (l' - l)) ^ 2 - 1) * (4 * (l + l' + 2) ^ 2 - 1)) ≤ 2 ^ 211 :=
      Nat.le_trans (Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ hBD)
        (Nat.le_of_eq (Nat.mul_comm _ _)))) hA
    rw [Bool.cond_false, Int.natAbs_negOfNat]
    exact Nat.le_trans (Nat.add_le_add hQ hW') h212
  · -- the diagonal
    have hBD : 4 * (l + l' + 2) ^ 2 - 2 ≤ 4 * (l + l' + 2) ^ 2 - 1 := by omega
    have hQ : 2 * (l + 1) * (l' + 1) * 2 ^ 195 * (4 * (l + l' + 2) ^ 2 - 2) /
        (4 * (l + l' + 2) ^ 2 - 1) ≤ 2 ^ 211 :=
      Nat.le_trans (Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ hBD)
        (Nat.le_of_eq (Nat.mul_comm _ _)))) hA
    rw [Bool.cond_true, Int.natAbs_ofNat']
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hQ (2 ^ 16)) hW') h212'

/-- **The entries of the gradient matrices are at most `2^216` in absolute value**, for every
table `T`, every triple `t`, every component `c` and all `l, l' < 150`. The entry is `0`, twice
`angularDiag 0 l`, `tangentialDiag l`, `angularDiag 1 l`, a swirl entry or a tangential swirl
entry, by the cases of the definition. -/
theorem natAbs_gradientEntry_le_of_lt (T t c : ℕ) {l l' : ℕ} (hl : l < 150) (hl' : l' < 150) :
    (gradientEntry T t c l l').natAbs ≤ 2 ^ 216 := by
  have h212 : 2 ^ 212 ≤ 2 ^ 216 := by norm_num
  have h213 : 2 ^ 213 ≤ 2 ^ 216 := by norm_num
  have h213' : 2 ^ 213 + 76 ≤ 2 ^ 216 := by norm_num
  have h214 : 2 * 2 ^ 213 ≤ 2 ^ 216 := by norm_num
  unfold gradientEntry
  cases Nat.beq t 0
  · -- triple `1`
    rw [Bool.cond_false]
    cases Nat.beq c 0
    · rw [Bool.cond_false]
      cases Nat.beq c 1
      · rw [Bool.cond_false]
        exact Nat.le_trans (natAbs_swirlTangentialEntry_le T hl hl') h212
      · rw [Bool.cond_true]
        cases Nat.beq l l'
        · rw [Bool.cond_false, Int.natAbs_zero]
          exact Nat.zero_le _
        · rw [Bool.cond_true, Int.natAbs_ofNat']
          exact Nat.le_trans (angularDiag_le 1 l) h213
    · rw [Bool.cond_true]
      cases Nat.beq l l'
      · rw [Bool.cond_false, Int.natAbs_zero]
        exact Nat.zero_le _
      · rw [Bool.cond_true, Int.natAbs_ofNat']
        exact Nat.le_trans (tangentialDiag_le hl) h213
  · -- triple `0`
    rw [Bool.cond_true]
    cases Nat.beq c 0
    · rw [Bool.cond_false]
      cases Nat.beq c 2
      · rw [Bool.cond_false, Int.natAbs_zero]
        exact Nat.zero_le _
      · rw [Bool.cond_true]
        exact Nat.le_trans (natAbs_swirlEntry_le l l') h213'
    · rw [Bool.cond_true]
      cases Nat.beq l l'
      · rw [Bool.cond_false, Int.natAbs_zero]
        exact Nat.zero_le _
      · rw [Bool.cond_true, Int.natAbs_ofNat']
        exact Nat.le_trans (Nat.mul_le_mul_left 2 (angularDiag_le 0 l)) h214

/-- **The packed column holds the entries**, for every table `T`, every triple `t`, every
component `c` and all `l, l' < 150`: slot `149 - l` of the pack `gradientCol T t c l'` holds
the entry `149 - (149 - l) = l`, which fits because it is at most `2^216` in absolute value.
Twin of `signedSlot_massCol`. -/
theorem signedSlot_gradientCol_of_lt (T t c : ℕ) {l l' : ℕ} (hl : l < 150) (hl' : l' < 150) :
    signedSlot massWidth (149 - l) (gradientCol T t c l') = gradientEntry T t c l l' := by
  have hw : 2 * 2 ^ 216 < 2 ^ massWidth := by
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by norm_num) (by decide)
  have e : 149 - (149 - l) = l := by omega
  have hfit : FitsSlot massWidth (gradientEntry T t c (149 - (149 - l)) l') :=
    fitsSlot_of_natAbs_le (natAbs_gradientEntry_le_of_lt T t c (by omega) hl') hw
  have h : signedSlot massWidth (149 - l) (gradientCol T t c l') =
      gradientEntry T t c (149 - (149 - l)) l' :=
    signedSlot_biasedPack (n := 150) (f := fun k ↦ gradientEntry T t c (Nat.sub 149 k) l')
      (by omega) hfit
  rw [h, e]

/-! ### The hypotheses of the row program -/

/-- **The hypothesis `hMb` of `Eigenpair.rowFormFive_le_rowGramOf`** for the matrices
`gradientEntry T`, for every table `T`: the entries of the two triples and three components on
the 150 columns are at most `2^216` in absolute value. It is `natAbs_gradientEntry_le_of_lt`,
which holds for every `t` and `c`. -/
theorem natAbs_gradientEntry_le (T : ℕ) : ∀ t < 2, ∀ k < 3, ∀ l < 150, ∀ l' < 150,
    (gradientEntry T t k l l').natAbs ≤ 2 ^ 216 :=
  fun t _ k _ _ hl _ hl' ↦ natAbs_gradientEntry_le_of_lt T t k hl hl'

/-- **The hypothesis `hM` of `Eigenpair.rowFormFive_le_rowGramOf`** for the columns
`gradientCol T` and the matrices `gradientEntry T`, for every table `T`: the signed slot
`149 - l` of the packed column `l'` is the entry `(l, l')`. It is
`signedSlot_gradientCol_of_lt`, which holds for every `t` and `c`. -/
theorem signedSlot_gradientCol (T : ℕ) : ∀ t < 2, ∀ k < 3, ∀ l < 150, ∀ l' < 150,
    signedSlot massWidth (149 - l) (gradientCol T t k l') = gradientEntry T t k l l' :=
  fun t _ k _ _ hl _ hl' ↦ signedSlot_gradientCol_of_lt T t k hl hl'

/-! ### The six form hypotheses of the row program -/

/-- The form of a diagonal matrix on `range n` as a sum over `Fin n`, for every `n`, every
vector and every diagonal `g`. -/
private theorem sum_sum_mul_mul_ite_eq_sum_fin (n : ℕ) (u g : ℕ → ℝ) :
    ∑ l ∈ range n, ∑ l' ∈ range n, u l * u l' * (if l = l' then g l else 0) =
      ∑ l : Fin n, g l * u l ^ 2 := by
  rw [sum_sum_mul_mul_eq_of_diag u (D := fun l l' ↦ if l = l' then g l else 0)
    (fun _ _ hll ↦ ite_eq_right hll), Fin.sum_univ_eq_sum_range (fun l ↦ g l * u l ^ 2) n]
  exact sum_congr rfl fun l _ ↦ by rw [ite_eq_left (rfl : l = l)]

/-- A constant times a form over `Fin n` as a form on `range n`, for every `n`, every vector
and every matrix. -/
private theorem mul_sum_sum_fin_eq (n : ℕ) (u : ℕ → ℝ) (G : ℕ → ℕ → ℝ) (C : ℝ) :
    C * ∑ l : Fin n, ∑ k : Fin n, u l * u k * G l k =
      ∑ l ∈ range n, ∑ l' ∈ range n, u l * u l' * (C * G l l') := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ ∑ k : Fin n, u l * u k * G l k) n, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ u l * u k * G l k) n, mul_sum]
  exact sum_congr rfl fun l' _ ↦ by ring

/-- **The hypothesis `h00` of `Eigenpair.rowFormFive_le_rowGramOf`** with `C₀ = 2^213`, for
every table and every vector: `2^213 ∑_l 2 u_l²/(4l+3)` is at most the form of
`gradientEntry T 0 0`. It is `sum_sum_mul_mul_radialGradient_le` with the diagonal form as a
sum over `Fin 150`. -/
theorem gradientEntry_zero_zero_form_le (T : ℕ) (u : ℕ → ℝ) :
    2 ^ 213 * ∑ l : Fin 150, 2 * u l ^ 2 / (4 * (l : ℝ) + 3) ≤
      ∑ l ∈ range 150, ∑ l' ∈ range 150, u l * u l' * (gradientEntry T 0 0 l l' : ℝ) := by
  have h := sum_sum_mul_mul_radialGradient_le T u
  rw [sum_sum_mul_mul_ite_eq_sum_fin 150 u (fun l ↦ 2 * 2 ^ 213 / (4 * (l : ℝ) + 3))] at h
  refine le_of_eq_of_le ?_ h
  rw [mul_sum]
  exact sum_congr rfl fun l _ ↦ by ring

/-- **The hypothesis `h01` of `Eigenpair.rowFormFive_le_rowGramOf`**, for every table and every
vector: the form of `gradientEntry T 0 1` is nonnegative. The matrix is zero
(`sum_sum_mul_mul_gradientEntry_zero_one`). -/
theorem gradientEntry_zero_one_form_nonneg (T : ℕ) (u : ℕ → ℝ) :
    0 ≤ ∑ l ∈ range 150, ∑ l' ∈ range 150, u l * u l' * (gradientEntry T 0 1 l l' : ℝ) :=
  le_of_eq (sum_sum_mul_mul_gradientEntry_zero_one T u).symm

/-- **The hypothesis `h02` of `Eigenpair.rowFormFive_le_rowGramOf`** with `C₀ = 2^213`, for
every table and every vector: `2^213` times the form of the swirl Gram numbers `angularGram 2`
over `Fin 150` is at most the form of `gradientEntry T 0 2`
(`sum_sum_mul_mul_swirlGradient_le`). -/
theorem gradientEntry_zero_two_form_le (T : ℕ) (u : ℕ → ℝ) :
    2 ^ 213 * ∑ l : Fin 150, ∑ k : Fin 150, u l * u k * angularGram 2 l k ≤
      ∑ l ∈ range 150, ∑ l' ∈ range 150, u l * u l' * (gradientEntry T 0 2 l l' : ℝ) := by
  rw [mul_sum_sum_fin_eq 150 u (angularGram 2) (2 ^ 213)]
  exact sum_sum_mul_mul_swirlGradient_le T u

/-- **The hypothesis `h10` of `Eigenpair.rowFormFive_le_rowGramOf`** with `C₁ = 2^195`, for
every table and every vector: `2^195 ∑_l (μ_l - 2) u_l²/(4l+3)` with
`μ_l = angularEigenvalue l = (2l+1)(2l+2)` is at most the form of `gradientEntry T 1 0`
(`sum_sum_mul_mul_tangentialDiag_le`). -/
theorem gradientEntry_one_zero_form_le (T : ℕ) (u : ℕ → ℝ) :
    2 ^ 195 * ∑ l : Fin 150, (angularEigenvalue l - 2) * u l ^ 2 / (4 * (l : ℝ) + 3) ≤
      ∑ l ∈ range 150, ∑ l' ∈ range 150, u l * u l' * (gradientEntry T 1 0 l l' : ℝ) := by
  have h := sum_sum_mul_mul_tangentialDiag_le T u
  rw [sum_sum_mul_mul_ite_eq_sum_fin 150 u
    (fun l ↦ ((2 * (l : ℝ) + 1) * (2 * l + 2) - 2) * 2 ^ 195 / (4 * l + 3))] at h
  refine le_of_eq_of_le ?_ h
  rw [mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  have he : angularEigenvalue l = (2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2) := rfl
  rw [he]
  ring

/-- **The hypothesis `h11` of `Eigenpair.rowFormFive_le_rowGramOf`** with `C₂ = 2^211`, for
every table and every vector: `2^211 ∑_l u_l²/(μ_l (4l+3))` with `μ_l = angularEigenvalue l` is
at most the form of `gradientEntry T 1 1` (`sum_sum_mul_mul_slopeDiag_le`). -/
theorem gradientEntry_one_one_form_le (T : ℕ) (u : ℕ → ℝ) :
    2 ^ 211 * ∑ l : Fin 150, u l ^ 2 / (angularEigenvalue l * (4 * (l : ℝ) + 3)) ≤
      ∑ l ∈ range 150, ∑ l' ∈ range 150, u l * u l' * (gradientEntry T 1 1 l l' : ℝ) := by
  have h := sum_sum_mul_mul_slopeDiag_le T u
  rw [sum_sum_mul_mul_ite_eq_sum_fin 150 u
    (fun l ↦ 2 ^ 211 / ((2 * (l : ℝ) + 1) * (2 * l + 2) * (4 * l + 3)))] at h
  refine le_of_eq_of_le ?_ h
  rw [mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  have he : angularEigenvalue l = (2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2) := rfl
  rw [he]
  ring

/-- **The hypothesis `h12` of `Eigenpair.rowFormFive_le_rowGramOf`** with `C₁ = 2^195`, for
every table `T` with `oddReciprocalCheck 195 302 T = true` and every vector: `2^195` times the
form of the Gram numbers `swirlGradientGram` over `Fin 150` is at most the form of
`gradientEntry T 1 2` (`sum_sum_mul_mul_swirlTangential_le`). -/
theorem gradientEntry_one_two_form_le {T : ℕ} (hT : oddReciprocalCheck 195 302 T = true)
    (u : ℕ → ℝ) :
    2 ^ 195 * ∑ l : Fin 150, ∑ k : Fin 150, u l * u k * swirlGradientGram l k ≤
      ∑ l ∈ range 150, ∑ l' ∈ range 150, u l * u l' * (gradientEntry T 1 2 l l' : ℝ) := by
  rw [mul_sum_sum_fin_eq 150 u swirlGradientGram (2 ^ 195)]
  exact sum_sum_mul_mul_swirlTangential_le hT u

end NavierStokes.Nonuniqueness.Exact.OddFields
