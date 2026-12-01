/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Sums
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.NextCheck

/-!
# The new vector of the even sector: its gap and its cross terms

## Motivation

Section 6.3 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 64) prints the eigenvalue that follows
the `18` retained ones of the even matrix problem, `λ^U_19 ≈ 0.449`. A bound from below needs one
more vector `x` whose quotient `xᵀ A x / xᵀ B x` is above the bound and which is nearly orthogonal
to the stored eigenvectors. Does the vector of `NextData.lean` have these two properties for the
matrices `A`, `B` of (6.6)?

## The idea

The form of `A` on `x` is the form of the pairing matrix on the signed vector, which lies within
the envelope of the Gram entry of the integer centre (`Columns.abs_gram_sub_le`, with `x` as one
column). The form of `B` on `x` is at most the sum with the upper energies. The kernel has checked
that the lower bound of the first, minus `δ = 7349/16384` times the upper bound of the second, is
at least `1/10000` (`evenNextGap_check`). The cross term `C_jᵀ (A - δ B) x` of a stored
eigenvector `C_j` is `(λ̄_j - δ) C_jᵀ B x` plus the residual of `C_j` against `x`. The first is
small by the kernel checks of the `B`-products (`evenNextCross_check`: at most `10⁻⁶`) and the
bound `64` of the stored eigenvalues, the second by the residual sum of (4.76), the bound `xᵀ B x
≤ 2` and the Cauchy-Schwarz inequality with the weights `B k k`. Together they are at most `10⁻⁴`.

## Main results

All for one example, the even sector and the November data, with no hypothesis.

* `evenNextVec`: the new vector in the raw coordinates (a definition).
* `evenNextT_eq`, `evenNext_columns`, `evenNext_gram`: the product with the centre and the
  enclosure of the form of the pairing matrix on the vector.
* `evenNext_mass_le`: `xᵀ B x` is at most the integer sum of the upper energies.
* `evenNext_gap`: `xᵀ (A - δ B) x ≥ 1/10000` for `δ = 7349/16384`.
* `evenNext_bprod_le`: `|C_jᵀ B x| ≤ 10⁻⁶` for every stored eigenvector.
* `evenNext_cross`: `|C_jᵀ (A - δ B) x| ≤ 10⁻⁴` for every stored eigenvector.

## Relations

`Columns`, `Columns.abs_gram_sub_le` (`Exact/Ball/Capture/Sums.lean`); `evenCenter_limbRow`,
`evenSum_entry`, `evenSumEnergy_mem`, `evenResidueSum_le`, `evenMatrixQ`, `evenStoredVector`,
`evenEnergy_pos` (`Sums.lean`); level 8's `intSum_eq_sum`; `dotProduct_signed_mulVec`
(`Upstream/PDEAtlas/Analysis/Matrix/SignedTests.lean`); `dotProduct_diagonal_mulVec`
(`Upstream/SymLean/Numerics/MatrixPerturbation.lean`); Mathlib's Cauchy-Schwarz inequality
`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`. `ExactCert/Capture/Final.lean` concludes the bound of
the next eigenvalue with `exists_submodule_le_dotProduct_mulVec_of_columns_cons`
(`Upstream/PDEAtlas/Analysis/Matrix/DeflatedMaxMin.lean`).

## What stays open

The bound is not the best that the vector gives. `δ = 7349/16384` is the least multiple of `2⁻¹⁴`
that is at least `0.4485`, which is what the rounding of the printed value needs from below. With
smaller margins in the place of `1/10000`, `10⁻⁶` and `10⁻⁴` the same vector would give a bound
closer to its quotient, which is `0.448809` in floating point. No such bound is checked. Written
by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness Matrix PDE.Analysis.Matrix Finset
open NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball NavierStokes.Nonuniqueness.Exact.Ball.Capture
open NavierStokes.Nonuniqueness.Exact.Ball.Pairing MeasureTheory PDE.Fluid.Stokes.Ball
open scoped RealInnerProductSpace

/-- The new vector of the even sector in the raw coordinates. -/
def evenNextVec (k : Fin 1257) : ℝ := evenEigenTable.sign k * ((evenNextXn k : ℝ) / 2 ^ 97)

/-- The product of the sign of a raw mode with the new vector is the numerator over `2 ^ 97`. -/
theorem evenNextVec_sign (k : Fin 1257) :
    evenEigenTable.sign k * evenNextVec k = (evenNextXn k : ℝ) / 2 ^ 97 := by
  unfold evenNextVec
  rw [← mul_assoc, ← sq, evenSign_sq, one_mul]

/-- The exact product of the centre with the scaled new vector. -/
theorem evenNextT_eq (k : Fin 1257) :
    evenNextT k = ∑ l : Fin 1257,
      signedSlot 104 k (evenCenterRows.getNat l) * (evenNextXn l * 2 ^ evenCapP l) := by
  have h0 : slot (104 * 1257) 0 evenNextTLit = evenNextTRow 0 := evenNextT_check ⟨0, by norm_num⟩
  have h1 : slot (104 * 1257) 1 evenNextTLit = evenNextTRow 1 := evenNextT_check ⟨1, by norm_num⟩
  have key := evenCenter_limbRow (z := evenNextXt) (fun l hl ↦ evenNextXt_le ⟨l, hl⟩) k
  unfold evenNextT
  rw [h0, h1]
  unfold evenNextTRow
  have hc : ((2 ^ 50 : ℕ) : ℤ) = 2 ^ 50 := by norm_num
  rw [hc, key]
  rfl

/-- The tables of the new vector, as one column: the envelope of the pairing matrix, the
numerators of the vector, its exact product with the centre and its three weighted sums. -/
theorem evenNext_columns : Columns 1257 1 evenPairing (fun k _ ↦ (evenNextXn k : ℝ) / 2 ^ 97)
    40 3 97 110 113 48 40 955393 2
    (fun k l ↦ signedSlot 104 k (evenCenterRows.getNat l)) evenCapP evenSumW1 evenSumW2
    (fun k _ ↦ evenNextXn k) (fun k _ ↦ evenNextT k) (fun _ ↦ evenNextIM)
    (fun _ ↦ evenNextIA) (fun _ ↦ evenNextIL) :=
  ⟨evenSum_entry, fun _ _ ↦ rfl, fun k _ ↦ evenNextT_eq k, fun _ ↦ absColumnSum_eq _ _ _,
    fun _ ↦ absColumnSum_eq _ _ _, fun _ ↦ absColumnSum_eq _ _ _⟩

/-- The form of the pairing matrix on the new vector, enclosed. -/
theorem evenNext_gram :
    |(∑ k : Fin 1257, ∑ l : Fin 1257,
        ((evenNextXn k : ℝ) / 2 ^ 97) * evenPairing k l * ((evenNextXn l : ℝ) / 2 ^ 97)) -
        (evenNextG0 : ℝ) / 2 ^ (40 + 2 * 3 + 2 * 97)| ≤
      ((955393 * evenNextIM * evenNextIM * 2 ^ 0 + 2 * evenNextIA * evenNextIA * 2 ^ 42 +
        evenNextIL * evenNextIL * 2 ^ 222 : ℕ) : ℝ) / 2 ^ 462 :=
  evenNext_columns.abs_gram_sub_le (G0 := fun _ _ ↦ evenNextG0)
    (fun _ _ ↦ by rw [evenNextG0, intSum_eq_sum, Finset.sum_range]; rfl)
    (b := 0) (c := 42) (d := 222) (Z := 462)
    (by norm_num) (by norm_num) (by norm_num) 0 0

/-- The form of `A` on the new vector is the form of the pairing matrix on its numerators. -/
theorem evenNext_form :
    evenNextVec ⬝ᵥ evenMatrixQ *ᵥ evenNextVec = ∑ k : Fin 1257, ∑ l : Fin 1257,
      ((evenNextXn k : ℝ) / 2 ^ 97) * evenPairing k l * ((evenNextXn l : ℝ) / 2 ^ 97) := by
  unfold evenMatrixQ
  rw [evenMatrixQ_eq_signed]
  have h := dotProduct_signed_mulVec evenPairing (fun k (_ : Fin 1) ↦ evenNextVec k)
    (fun p ↦ evenEigenTable.sign p) 0 0
  simp only [evenNextVec_sign] at h
  exact h

/-- The square of a coordinate of the new vector. -/
theorem evenNextVec_sq (k : Fin 1257) :
    evenNextVec k ^ 2 = (((evenNextXn k).natAbs : ℕ) : ℝ) ^ 2 / 2 ^ (2 * 97) := by
  have hs := evenSign_sq k
  unfold evenNextVec
  rw [mul_pow, hs, one_mul, div_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← pow_mul,
    Nat.mul_comm]

/-- The form of `B` on the new vector is at most the integer sum of the upper energies over
`(200 * 2 ^ 202) · 2 ^ 194`. -/
theorem evenNext_mass_le :
    evenNextVec ⬝ᵥ Matrix.diagonal evenEnergy *ᵥ evenNextVec ≤
      (evenNextSB : ℝ) / (((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 97)) := by
  have hd : (0 : ℝ) < ((200 * 2 ^ 202 : ℕ) : ℝ) := by positivity
  rw [dotProduct_diagonal_mulVec, evenNextSB, absColumnSum_eq, Nat.cast_sum, sum_div]
  refine sum_le_sum fun k _ ↦ ?_
  have hhi := (evenSumEnergy_mem k).2
  rw [evenNextVec_sq]
  calc evenEnergy k * ((((evenNextXn k).natAbs : ℕ) : ℝ) ^ 2 / 2 ^ (2 * 97))
      ≤ (evenSumEhI k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) *
          ((((evenNextXn k).natAbs : ℕ) : ℝ) ^ 2 / 2 ^ (2 * 97)) :=
        mul_le_mul_of_nonneg_right hhi (by positivity)
    _ = _ := by
        push_cast
        field_simp

set_option exponentiation.threshold 2048 in
/-- **The gap of the new vector**: `xᵀ (A - δ B) x ≥ 1/10000` for `δ = 7349/16384`, for the
matrices `A`, `B` of (6.6). The form of `A` is enclosed by the Gram entry of the centre and the
envelope of the pairing matrix, the form of `B` by the upper energies, and the kernel has
checked the resulting inequality between integers (`evenNextGap_check`). This is the hypothesis
on the new vector of `exists_submodule_le_dotProduct_mulVec_of_columns_cons` in
`exists_even_next_rayleigh_ge`. -/
theorem evenNext_gap :
    1 / 10000 ≤ evenNextVec ⬝ᵥ (evenMatrixQ - (7349 / 16384 : ℝ) •
      Matrix.diagonal evenEnergy) *ᵥ evenNextVec := by
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, evenNext_form]
  have hg := (abs_le.mp evenNext_gram).1
  have hm := evenNext_mass_le
  have hc := (Int.cast_le (R := ℝ)).mpr (evenNextGap_check 0)
  push_cast at hc hg hm
  linarith

/-- All `B`-products of the stored eigenvectors with the new vector are checked. -/
theorem evenNextCross_check (j : Fin 18) :
    ((evenNextBJ j.val).natAbs + evenNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 97) := by
  rcases Nat.lt_or_ge j.val 1 with h0 | h0
  · exact evenNextCross_check_00 j (Nat.zero_le _) h0
  rcases Nat.lt_or_ge j.val 2 with h1 | h1
  · exact evenNextCross_check_01 j h0 h1
  rcases Nat.lt_or_ge j.val 3 with h2 | h2
  · exact evenNextCross_check_02 j h1 h2
  rcases Nat.lt_or_ge j.val 4 with h3 | h3
  · exact evenNextCross_check_03 j h2 h3
  rcases Nat.lt_or_ge j.val 5 with h4 | h4
  · exact evenNextCross_check_04 j h3 h4
  rcases Nat.lt_or_ge j.val 6 with h5 | h5
  · exact evenNextCross_check_05 j h4 h5
  rcases Nat.lt_or_ge j.val 7 with h6 | h6
  · exact evenNextCross_check_06 j h5 h6
  rcases Nat.lt_or_ge j.val 8 with h7 | h7
  · exact evenNextCross_check_07 j h6 h7
  rcases Nat.lt_or_ge j.val 9 with h8 | h8
  · exact evenNextCross_check_08 j h7 h8
  rcases Nat.lt_or_ge j.val 10 with h9 | h9
  · exact evenNextCross_check_09 j h8 h9
  rcases Nat.lt_or_ge j.val 11 with h10 | h10
  · exact evenNextCross_check_10 j h9 h10
  rcases Nat.lt_or_ge j.val 12 with h11 | h11
  · exact evenNextCross_check_11 j h10 h11
  rcases Nat.lt_or_ge j.val 13 with h12 | h12
  · exact evenNextCross_check_12 j h11 h12
  rcases Nat.lt_or_ge j.val 14 with h13 | h13
  · exact evenNextCross_check_13 j h12 h13
  rcases Nat.lt_or_ge j.val 15 with h14 | h14
  · exact evenNextCross_check_14 j h13 h14
  rcases Nat.lt_or_ge j.val 16 with h15 | h15
  · exact evenNextCross_check_15 j h14 h15
  rcases Nat.lt_or_ge j.val 17 with h16 | h16
  · exact evenNextCross_check_16 j h15 h16
  exact evenNextCross_check_17 j h16 j.isLt

/-- A product of a coordinate of a stored eigenvector and of the new vector, in integers. -/
theorem evenNext_coeff_mul (k : Fin 1257) (j : Fin 18) :
    evenStoredVector j k * evenNextVec k =
      ((evenSumCn k j * evenNextXn k : ℤ) : ℝ) / 2 ^ (2 * 97) := by
  have hs := evenSign_sq k
  have hc : evenEigenTable.sign k * evenEigenTable.coeff k j = (evenSumCn k j : ℝ) / 2 ^ 97 :=
    evenSum_coeff k j
  unfold evenNextVec evenStoredVector
  calc evenEigenTable.coeff k j * (evenEigenTable.sign k * ((evenNextXn k : ℝ) / 2 ^ 97))
      = evenEigenTable.sign k * evenEigenTable.coeff k j * ((evenNextXn k : ℝ) / 2 ^ 97) := by ring
    _ = (evenSumCn k j : ℝ) / 2 ^ 97 * ((evenNextXn k : ℝ) / 2 ^ 97) := by rw [hc]
    _ = _ := by
        push_cast
        rw [pow_mul' (2 : ℝ) 2 97]
        field_simp

/-- **The `B`-product of a stored eigenvector with the new vector is at most `10⁻⁶` in absolute
value**: `|C_jᵀ B x| ≤ 10⁻⁶`. It is the integer sum at the lower energies (`evenNextBJ`) plus a
term that is at most the width of the energies (`evenNextWJ`), and the kernel has checked the
two against `10⁻⁶` (`evenNextCross_check`). -/
theorem evenNext_bprod_le (j : Fin 18) :
    |∑ k, evenEnergy k * (evenStoredVector j k * evenNextVec k)| ≤ 1 / 10 ^ 6 := by
  have hd : (0 : ℝ) < ((200 * 2 ^ 202 : ℕ) : ℝ) := by positivity
  have hlo : ∀ k : Fin 1257, (evenSumElO k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) ≤ evenEnergy k :=
    fun k ↦ (evenSumEnergy_mem k).1
  have hhi : ∀ k : Fin 1257, evenEnergy k ≤ (evenSumEhI k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) :=
    fun k ↦ (evenSumEnergy_mem k).2
  have hle : ∀ k : Fin 1257, evenSumElO k ≤ evenSumEhI k := fun k ↦ by
    have h := (hlo k).trans (hhi k)
    rw [div_le_div_iff_of_pos_right hd] at h
    exact_mod_cast h
  simp only [evenNext_coeff_mul]
  have hsplit : ∑ k : Fin 1257, evenEnergy k *
      (((evenSumCn k j * evenNextXn k : ℤ) : ℝ) / 2 ^ (2 * 97)) =
      (evenNextBJ j : ℝ) / (((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 97)) +
        ∑ k : Fin 1257, (evenEnergy k - (evenSumElO k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ)) *
          (((evenSumCn k j * evenNextXn k : ℤ) : ℝ) / 2 ^ (2 * 97)) := by
    rw [evenNextBJ, intSum_eq_sum, Finset.sum_range, Int.cast_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    push_cast
    field_simp
    ring
  have hwidth : |∑ k : Fin 1257, (evenEnergy k - (evenSumElO k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ)) *
      (((evenSumCn k j * evenNextXn k : ℤ) : ℝ) / 2 ^ (2 * 97))| ≤
      (evenNextWJ j : ℝ) / (((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 97)) := by
    rw [evenNextWJ, absColumnSum_eq, Nat.cast_sum, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hlo k))]
    have h1 : evenEnergy k - (evenSumElO k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) ≤
        ((evenSumEhI k - evenSumElO k : ℕ) : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hle k), sub_div]
      linarith [hhi k]
    have h2 : |((evenSumCn k j * evenNextXn k : ℤ) : ℝ) / 2 ^ (2 * 97)| =
        (((evenSumCn k j).natAbs : ℕ) : ℝ) * (((evenNextXn k).natAbs : ℕ) : ℝ) / 2 ^ (2 * 97) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * 97)), Int.cast_mul, abs_mul,
        Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    rw [h2]
    calc (evenEnergy k - (evenSumElO k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ)) *
          ((((evenSumCn k j).natAbs : ℕ) : ℝ) * (((evenNextXn k).natAbs : ℕ) : ℝ) / 2 ^ (2 * 97))
        ≤ ((evenSumEhI k - evenSumElO k : ℕ) : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) *
          ((((evenSumCn k j).natAbs : ℕ) : ℝ) * (((evenNextXn k).natAbs : ℕ) : ℝ) /
            2 ^ (2 * 97)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by
          push_cast
          field_simp
  have hchk := (Nat.cast_le (α := ℝ)).mpr (evenNextCross_check j)
  push_cast [Nat.cast_natAbs] at hchk
  rw [hsplit]
  have hD : (0 : ℝ) < ((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 97) := by positivity
  calc |(evenNextBJ j : ℝ) / (((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 97)) +
        ∑ k : Fin 1257, (evenEnergy k - (evenSumElO k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ)) *
          (((evenSumCn k j * evenNextXn k : ℤ) : ℝ) / 2 ^ (2 * 97))|
      ≤ |(evenNextBJ j : ℝ)| / (((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 97)) +
          (evenNextWJ j : ℝ) / (((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 97)) :=
        (abs_add_le _ _).trans (add_le_add (by rw [abs_div, abs_of_pos hD]) hwidth)
    _ = (|(evenNextBJ j : ℝ)| + (evenNextWJ j : ℝ)) /
          (((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 97)) := by
        ring
    _ ≤ 1 / 10 ^ 6 := by
        rw [div_le_div_iff₀ hD (by positivity)]
        push_cast
        linarith

/-- The stored eigenvalues are at most `64`. -/
theorem evenEigenvalue_le (j : Fin 18) : evenEigenTable.eigenvalue j ≤ 64 := by
  have h := (Nat.cast_le (α := ℝ)).mpr (evenNextLam_le j)
  push_cast at h
  rw [evenSum_eigenvalue, div_le_iff₀ (by positivity)]
  linarith

/-- **The cross terms of the new vector**: for every stored eigenvector `C_j`,
`|C_jᵀ (A - δ B) x| ≤ 10⁻⁴` for `δ = 7349/16384`. The cross term is `(λ̄_j - δ) C_jᵀ B x` plus
the residual of `C_j` against `x`; the first is small by `evenNext_bprod_le`, the second by the
residual sum `evenResidueSum_le` of (4.76) and the Cauchy-Schwarz inequality with the weights
`B k k`. With `λ̄_j ≤ 64` (`evenEigenvalue_le`) and `xᵀ B x ≤ 2` (`evenNextSB_le`) the two parts are
at most `64 · 10⁻⁶` and `(3/2) · 2.799·10⁻⁷ · 64`, together `9.09·10⁻⁵`. This is the hypothesis
on the cross terms of `exists_submodule_le_dotProduct_mulVec_of_columns_cons` in
`exists_even_next_rayleigh_ge`. -/
theorem evenNext_cross (j : Fin 18) :
    |evenStoredVector j ⬝ᵥ (evenMatrixQ - (7349 / 16384 : ℝ) • Matrix.diagonal evenEnergy) *ᵥ
      evenNextVec| ≤ 1 / 10 ^ 4 := by
  have hlam0 := evenEigenTable_eigenvalue_pos j
  have hlam := evenEigenvalue_le j
  have hb := evenNext_bprod_le j
  -- the residual of the stored eigenvector, from the second sum of (4.76)
  have hres : ∑ k, ((evenStoredVector j ᵥ* evenMatrixQ) k -
      evenEigenTable.eigenvalue j * (evenEnergy k * evenStoredVector j k)) ^ 2 / evenEnergy k ≤
      (2799 / 10 ^ 10 : ℝ) ^ 2 * evenEigenTable.eigenvalue j ^ 2 := by
    have hterm := Finset.single_le_sum (f := fun j ↦ (∑ k,
      (((fun p ↦ evenEigenTable.coeff p j) ᵥ* evenEigenTable.matrixQ QBall) k -
        evenEigenTable.eigenvalue j * (evenEigenTable.energyDiag eta2 k *
          evenEigenTable.coeff k j)) ^ 2 / evenEigenTable.energyDiag eta2 k) /
      evenEigenTable.eigenvalue j ^ 2) (fun i _ ↦ div_nonneg (Finset.sum_nonneg fun k _ ↦
        div_nonneg (sq_nonneg _) (evenEnergy_pos k).le) (sq_nonneg _)) (Finset.mem_univ j)
    have h := hterm.trans evenResidueSum_le
    rw [div_le_iff₀ (by positivity)] at h
    exact h
  have hCS : (∑ k, evenNextVec k * ((evenStoredVector j ᵥ* evenMatrixQ) k -
      evenEigenTable.eigenvalue j * (evenEnergy k * evenStoredVector j k))) ^ 2 ≤
      (∑ k, evenEnergy k * evenNextVec k ^ 2) * ∑ k, ((evenStoredVector j ᵥ* evenMatrixQ) k -
        evenEigenTable.eigenvalue j * (evenEnergy k * evenStoredVector j k)) ^ 2 / evenEnergy k :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun k _ ↦ mul_nonneg (evenEnergy_pos k).le (sq_nonneg _))
      (fun k _ ↦ div_nonneg (sq_nonneg _) (evenEnergy_pos k).le)
      (fun k _ ↦ le_of_eq (by
        have := (evenEnergy_pos k).ne'
        field_simp))
  have hmass : ∑ k, evenEnergy k * evenNextVec k ^ 2 ≤ 2 := by
    have h1 := evenNext_mass_le
    rw [dotProduct_diagonal_mulVec] at h1
    have h2 := (Nat.cast_le (α := ℝ)).mpr (evenNextSB_le 0)
    push_cast at h2
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have hR : |∑ k, evenNextVec k * ((evenStoredVector j ᵥ* evenMatrixQ) k -
      evenEigenTable.eigenvalue j * (evenEnergy k * evenStoredVector j k))| ≤
      3 / 2 * (2799 / 10 ^ 10) * evenEigenTable.eigenvalue j := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ _ := hCS
      _ ≤ 2 * ((2799 / 10 ^ 10 : ℝ) ^ 2 * evenEigenTable.eigenvalue j ^ 2) :=
          mul_le_mul hmass hres (Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _)
            (evenEnergy_pos k).le) (by norm_num)
      _ ≤ (3 / 2 * (2799 / 10 ^ 10) * evenEigenTable.eigenvalue j) ^ 2 := by
          nlinarith [sq_nonneg (evenEigenTable.eigenvalue j)]
  -- the two parts of the cross term
  have hA : evenStoredVector j ⬝ᵥ evenMatrixQ *ᵥ evenNextVec =
      ∑ k, evenNextVec k * ((evenStoredVector j ᵥ* evenMatrixQ) k -
        evenEigenTable.eigenvalue j * (evenEnergy k * evenStoredVector j k)) +
      evenEigenTable.eigenvalue j * ∑ k, evenEnergy k * (evenStoredVector j k * evenNextVec k) := by
    rw [dotProduct_mulVec, mul_sum, ← sum_add_distrib]
    simp only [dotProduct]
    exact sum_congr rfl fun k _ ↦ by ring
  have hB : evenStoredVector j ⬝ᵥ Matrix.diagonal evenEnergy *ᵥ evenNextVec =
      ∑ k, evenEnergy k * (evenStoredVector j k * evenNextVec k) := by
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hA, hB]
  set b := ∑ k, evenEnergy k * (evenStoredVector j k * evenNextVec k)
  set r := ∑ k, evenNextVec k * ((evenStoredVector j ᵥ* evenMatrixQ) k -
    evenEigenTable.eigenvalue j * (evenEnergy k * evenStoredVector j k))
  have e1 : r + evenEigenTable.eigenvalue j * b - 7349 / 16384 * b =
      r + (evenEigenTable.eigenvalue j - 7349 / 16384) * b := by ring
  have hd : |evenEigenTable.eigenvalue j - 7349 / 16384| ≤ 64 := by
    rw [abs_le]
    constructor <;> linarith
  rw [e1]
  calc |r + (evenEigenTable.eigenvalue j - 7349 / 16384) * b|
      ≤ |r| + |evenEigenTable.eigenvalue j - 7349 / 16384| * |b| :=
        (abs_add_le _ _).trans (by rw [abs_mul])
    _ ≤ 3 / 2 * (2799 / 10 ^ 10) * evenEigenTable.eigenvalue j + 64 * (1 / 10 ^ 6) :=
        add_le_add hR (mul_le_mul hd hb (abs_nonneg _) (by norm_num))
    _ ≤ 1 / 10 ^ 4 := by linarith

end NavierStokes.Nonuniqueness.Exact.November
