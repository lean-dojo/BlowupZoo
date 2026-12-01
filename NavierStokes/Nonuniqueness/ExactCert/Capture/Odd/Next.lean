/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Sums
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.NextCheck

/-!
# The new vector of the odd sector: its gap and its cross terms

## Motivation

Section 6.3 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 64) prints the eigenvalue that follows
the `25` retained ones of the odd matrix problem, `λ^v_26 ≈ 0.444`. A bound from below needs one
more vector `x` whose quotient `xᵀ A x / xᵀ B x` is above the bound and which is nearly orthogonal
to the stored eigenvectors. Does the vector of `NextData.lean` have these two properties for the
matrices `A`, `B` of (6.6)?

## The idea

The form of `A` on `x` is the form of the pairing matrix on the signed vector, which lies within
the envelope of the Gram entry of the integer centre (`Columns.abs_gram_sub_le`, with `x` as one
column). The form of `B` on `x` is at most the sum with the upper energies. The kernel has checked
that the lower bound of the first, minus `δ = 7267/16384` times the upper bound of the second, is
at least `1/10000` (`oddNextGap_check`). The cross term `C_jᵀ (A - δ B) x` of a stored eigenvector
`C_j` is `(λ̄_j - δ) C_jᵀ B x` plus the residual of `C_j` against `x`. The first is small by the
kernel checks of the `B`-products (`oddNextCross_check`: at most `10⁻⁶`) and the bound `64` of the
stored eigenvalues, the second by the residual sum of (4.76), the bound `xᵀ B x ≤ 2` and the
Cauchy-Schwarz inequality with the weights `B k k`. Together they are at most `10⁻⁴`.

## Main results

All for one example, the odd sector and the November data, with no hypothesis.

* `oddNextVec`: the new vector in the raw coordinates (a definition).
* `oddNextT_eq`, `oddNext_columns`, `oddNext_gram`: the product with the centre and the enclosure
  of the form of the pairing matrix on the vector.
* `oddNext_mass_le`: `xᵀ B x` is at most the integer sum of the upper energies.
* `oddNext_gap`: `xᵀ (A - δ B) x ≥ 1/10000` for `δ = 7267/16384`.
* `oddNext_bprod_le`: `|C_jᵀ B x| ≤ 10⁻⁶` for every stored eigenvector.
* `oddNext_cross`: `|C_jᵀ (A - δ B) x| ≤ 10⁻⁴` for every stored eigenvector.

## Relations

`Columns`, `Columns.abs_gram_sub_le` (`Exact/Ball/Capture/Sums.lean`); `oddCenter_limbRow`,
`oddSum_entry`, `oddSumEnergy_mem`, `oddResidueSum_le`, `oddMatrixQ`, `oddStoredVector`,
`oddEnergy_pos` (`Sums.lean`); level 8's `intSum_eq_sum`; `dotProduct_signed_mulVec`
(`Upstream/PDEAtlas/Analysis/Matrix/SignedTests.lean`); `dotProduct_diagonal_mulVec`
(`Upstream/SymLean/Numerics/MatrixPerturbation.lean`); Mathlib's Cauchy-Schwarz inequality
`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`. `ExactCert/Capture/Final.lean` concludes the bound of
the next eigenvalue with `exists_submodule_le_dotProduct_mulVec_of_columns_cons`
(`Upstream/PDEAtlas/Analysis/Matrix/DeflatedMaxMin.lean`).

## What stays open

The bound is not the best that the vector gives. `δ = 7267/16384` is the least multiple of `2⁻¹⁴`
that is at least `0.4435`, which is what the rounding of the printed value needs from below. With
smaller margins in the place of `1/10000`, `10⁻⁶` and `10⁻⁴` the same vector would give a bound
closer to its quotient, which is `0.444064` in floating point. No such bound is checked. Written
by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness Matrix PDE.Analysis.Matrix Finset
open NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball NavierStokes.Nonuniqueness.Exact.Ball.Capture
open NavierStokes.Nonuniqueness.Exact.Ball.Pairing MeasureTheory PDE.Fluid.Stokes.Ball
open scoped RealInnerProductSpace

/-- The new vector of the odd sector in the raw coordinates. -/
def oddNextVec (k : Fin 1260) : ℝ := oddEigenTable.sign k * ((oddNextXn k : ℝ) / 2 ^ 98)

/-- The product of the sign of a raw mode with the new vector is the numerator over `2 ^ 98`. -/
theorem oddNextVec_sign (k : Fin 1260) :
    oddEigenTable.sign k * oddNextVec k = (oddNextXn k : ℝ) / 2 ^ 98 := by
  unfold oddNextVec
  rw [← mul_assoc, ← sq, oddSign_sq, one_mul]

/-- The exact product of the centre with the scaled new vector. -/
theorem oddNextT_eq (k : Fin 1260) :
    oddNextT k = ∑ l : Fin 1260,
      signedSlot 107 k (oddCenterRows.getNat l) * (oddNextXn l * 2 ^ oddCapP l) := by
  have h0 : slot (107 * 1260) 0 oddNextTLit = oddNextTRow 0 := oddNextT_check ⟨0, by norm_num⟩
  have h1 : slot (107 * 1260) 1 oddNextTLit = oddNextTRow 1 := oddNextT_check ⟨1, by norm_num⟩
  have key := oddCenter_limbRow (z := oddNextXt) (fun l hl ↦ oddNextXt_le ⟨l, hl⟩) k
  unfold oddNextT
  rw [h0, h1]
  unfold oddNextTRow
  have hc : ((2 ^ 49 : ℕ) : ℤ) = 2 ^ 49 := by norm_num
  rw [hc, key]
  rfl

/-- The tables of the new vector, as one column: the envelope of the pairing matrix, the
numerators of the vector, its exact product with the centre and its three weighted sums. -/
theorem oddNext_columns : Columns 1260 1 oddPairing (fun k _ ↦ (oddNextXn k : ℝ) / 2 ^ 98)
    40 0 98 110 113 48 40 955393 2
    (fun k l ↦ signedSlot 107 k (oddCenterRows.getNat l)) oddCapP oddSumW1 oddSumW2
    (fun k _ ↦ oddNextXn k) (fun k _ ↦ oddNextT k) (fun _ ↦ oddNextIM)
    (fun _ ↦ oddNextIA) (fun _ ↦ oddNextIL) :=
  ⟨oddSum_entry, fun _ _ ↦ rfl, fun k _ ↦ oddNextT_eq k, fun _ ↦ absColumnSum_eq _ _ _,
    fun _ ↦ absColumnSum_eq _ _ _, fun _ ↦ absColumnSum_eq _ _ _⟩

/-- The form of the pairing matrix on the new vector, enclosed. -/
theorem oddNext_gram :
    |(∑ k : Fin 1260, ∑ l : Fin 1260,
        ((oddNextXn k : ℝ) / 2 ^ 98) * oddPairing k l * ((oddNextXn l : ℝ) / 2 ^ 98)) -
        (oddNextG0 : ℝ) / 2 ^ (40 + 2 * 0 + 2 * 98)| ≤
      ((955393 * oddNextIM * oddNextIM * 2 ^ 0 + 2 * oddNextIA * oddNextIA * 2 ^ 42 +
        oddNextIL * oddNextIL * 2 ^ 228 : ℕ) : ℝ) / 2 ^ 464 :=
  oddNext_columns.abs_gram_sub_le (G0 := fun _ _ ↦ oddNextG0)
    (fun _ _ ↦ by rw [oddNextG0, intSum_eq_sum, Finset.sum_range]; rfl)
    (b := 0) (c := 42) (d := 228) (Z := 464)
    (by norm_num) (by norm_num) (by norm_num) 0 0

/-- The form of `A` on the new vector is the form of the pairing matrix on its numerators. -/
theorem oddNext_form :
    oddNextVec ⬝ᵥ oddMatrixQ *ᵥ oddNextVec = ∑ k : Fin 1260, ∑ l : Fin 1260,
      ((oddNextXn k : ℝ) / 2 ^ 98) * oddPairing k l * ((oddNextXn l : ℝ) / 2 ^ 98) := by
  unfold oddMatrixQ
  rw [oddMatrixQ_eq_signed]
  have h := dotProduct_signed_mulVec oddPairing (fun k (_ : Fin 1) ↦ oddNextVec k)
    (fun p ↦ oddEigenTable.sign p) 0 0
  simp only [oddNextVec_sign] at h
  exact h

/-- The square of a coordinate of the new vector. -/
theorem oddNextVec_sq (k : Fin 1260) :
    oddNextVec k ^ 2 = (((oddNextXn k).natAbs : ℕ) : ℝ) ^ 2 / 2 ^ (2 * 98) := by
  have hs := oddSign_sq k
  unfold oddNextVec
  rw [mul_pow, hs, one_mul, div_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← pow_mul,
    Nat.mul_comm]

/-- The form of `B` on the new vector is at most the integer sum of the upper energies over
`(200 * 2 ^ 202) · 2 ^ 196`. -/
theorem oddNext_mass_le :
    oddNextVec ⬝ᵥ Matrix.diagonal oddEnergy *ᵥ oddNextVec ≤
      (oddNextSB : ℝ) / (((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 98)) := by
  have hd : (0 : ℝ) < ((200 * 2 ^ 202 : ℕ) : ℝ) := by positivity
  rw [dotProduct_diagonal_mulVec, oddNextSB, absColumnSum_eq, Nat.cast_sum, sum_div]
  refine sum_le_sum fun k _ ↦ ?_
  have hhi := (oddSumEnergy_mem k).2
  rw [oddNextVec_sq]
  calc oddEnergy k * ((((oddNextXn k).natAbs : ℕ) : ℝ) ^ 2 / 2 ^ (2 * 98))
      ≤ (oddSumEhI k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) *
          ((((oddNextXn k).natAbs : ℕ) : ℝ) ^ 2 / 2 ^ (2 * 98)) :=
        mul_le_mul_of_nonneg_right hhi (by positivity)
    _ = _ := by
        push_cast
        field_simp

set_option exponentiation.threshold 2048 in
/-- **The gap of the new vector**: `xᵀ (A - δ B) x ≥ 1/10000` for `δ = 7267/16384`, for the
matrices `A`, `B` of (6.6). The form of `A` is enclosed by the Gram entry of the centre and the
envelope of the pairing matrix, the form of `B` by the upper energies, and the kernel has
checked the resulting inequality between integers (`oddNextGap_check`). This is the hypothesis
on the new vector of `exists_submodule_le_dotProduct_mulVec_of_columns_cons` in
`exists_odd_next_rayleigh_ge`. -/
theorem oddNext_gap :
    1 / 10000 ≤ oddNextVec ⬝ᵥ (oddMatrixQ - (7267 / 16384 : ℝ) •
      Matrix.diagonal oddEnergy) *ᵥ oddNextVec := by
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, oddNext_form]
  have hg := (abs_le.mp oddNext_gram).1
  have hm := oddNext_mass_le
  have hc := (Int.cast_le (R := ℝ)).mpr (oddNextGap_check 0)
  push_cast at hc hg hm
  linarith

/-- All `B`-products of the stored eigenvectors with the new vector are checked. -/
theorem oddNextCross_check (j : Fin 25) :
    ((oddNextBJ j.val).natAbs + oddNextWJ j.val) * 10 ^ 6 ≤ 200 * 2 ^ 202 * 2 ^ (2 * 98) := by
  rcases Nat.lt_or_ge j.val 1 with h0 | h0
  · exact oddNextCross_check_00 j (Nat.zero_le _) h0
  rcases Nat.lt_or_ge j.val 2 with h1 | h1
  · exact oddNextCross_check_01 j h0 h1
  rcases Nat.lt_or_ge j.val 3 with h2 | h2
  · exact oddNextCross_check_02 j h1 h2
  rcases Nat.lt_or_ge j.val 4 with h3 | h3
  · exact oddNextCross_check_03 j h2 h3
  rcases Nat.lt_or_ge j.val 5 with h4 | h4
  · exact oddNextCross_check_04 j h3 h4
  rcases Nat.lt_or_ge j.val 6 with h5 | h5
  · exact oddNextCross_check_05 j h4 h5
  rcases Nat.lt_or_ge j.val 7 with h6 | h6
  · exact oddNextCross_check_06 j h5 h6
  rcases Nat.lt_or_ge j.val 8 with h7 | h7
  · exact oddNextCross_check_07 j h6 h7
  rcases Nat.lt_or_ge j.val 9 with h8 | h8
  · exact oddNextCross_check_08 j h7 h8
  rcases Nat.lt_or_ge j.val 10 with h9 | h9
  · exact oddNextCross_check_09 j h8 h9
  rcases Nat.lt_or_ge j.val 11 with h10 | h10
  · exact oddNextCross_check_10 j h9 h10
  rcases Nat.lt_or_ge j.val 12 with h11 | h11
  · exact oddNextCross_check_11 j h10 h11
  rcases Nat.lt_or_ge j.val 13 with h12 | h12
  · exact oddNextCross_check_12 j h11 h12
  rcases Nat.lt_or_ge j.val 14 with h13 | h13
  · exact oddNextCross_check_13 j h12 h13
  rcases Nat.lt_or_ge j.val 15 with h14 | h14
  · exact oddNextCross_check_14 j h13 h14
  rcases Nat.lt_or_ge j.val 16 with h15 | h15
  · exact oddNextCross_check_15 j h14 h15
  rcases Nat.lt_or_ge j.val 17 with h16 | h16
  · exact oddNextCross_check_16 j h15 h16
  rcases Nat.lt_or_ge j.val 18 with h17 | h17
  · exact oddNextCross_check_17 j h16 h17
  rcases Nat.lt_or_ge j.val 19 with h18 | h18
  · exact oddNextCross_check_18 j h17 h18
  rcases Nat.lt_or_ge j.val 20 with h19 | h19
  · exact oddNextCross_check_19 j h18 h19
  rcases Nat.lt_or_ge j.val 21 with h20 | h20
  · exact oddNextCross_check_20 j h19 h20
  rcases Nat.lt_or_ge j.val 22 with h21 | h21
  · exact oddNextCross_check_21 j h20 h21
  rcases Nat.lt_or_ge j.val 23 with h22 | h22
  · exact oddNextCross_check_22 j h21 h22
  rcases Nat.lt_or_ge j.val 24 with h23 | h23
  · exact oddNextCross_check_23 j h22 h23
  exact oddNextCross_check_24 j h23 j.isLt

/-- A product of a coordinate of a stored eigenvector and of the new vector, in integers. -/
theorem oddNext_coeff_mul (k : Fin 1260) (j : Fin 25) :
    oddStoredVector j k * oddNextVec k =
      ((oddSumCn k j * oddNextXn k : ℤ) : ℝ) / 2 ^ (2 * 98) := by
  have hs := oddSign_sq k
  have hc : oddEigenTable.sign k * oddEigenTable.coeff k j = (oddSumCn k j : ℝ) / 2 ^ 98 :=
    oddSum_coeff k j
  unfold oddNextVec oddStoredVector
  calc oddEigenTable.coeff k j * (oddEigenTable.sign k * ((oddNextXn k : ℝ) / 2 ^ 98))
      = oddEigenTable.sign k * oddEigenTable.coeff k j * ((oddNextXn k : ℝ) / 2 ^ 98) := by ring
    _ = (oddSumCn k j : ℝ) / 2 ^ 98 * ((oddNextXn k : ℝ) / 2 ^ 98) := by rw [hc]
    _ = _ := by
        push_cast
        rw [pow_mul' (2 : ℝ) 2 98]
        field_simp

/-- **The `B`-product of a stored eigenvector with the new vector is at most `10⁻⁶` in absolute
value**: `|C_jᵀ B x| ≤ 10⁻⁶`. It is the integer sum at the lower energies (`oddNextBJ`) plus a
term that is at most the width of the energies (`oddNextWJ`), and the kernel has checked the
two against `10⁻⁶` (`oddNextCross_check`). -/
theorem oddNext_bprod_le (j : Fin 25) :
    |∑ k, oddEnergy k * (oddStoredVector j k * oddNextVec k)| ≤ 1 / 10 ^ 6 := by
  have hd : (0 : ℝ) < ((200 * 2 ^ 202 : ℕ) : ℝ) := by positivity
  have hlo : ∀ k : Fin 1260, (oddSumElO k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) ≤ oddEnergy k :=
    fun k ↦ (oddSumEnergy_mem k).1
  have hhi : ∀ k : Fin 1260, oddEnergy k ≤ (oddSumEhI k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) :=
    fun k ↦ (oddSumEnergy_mem k).2
  have hle : ∀ k : Fin 1260, oddSumElO k ≤ oddSumEhI k := fun k ↦ by
    have h := (hlo k).trans (hhi k)
    rw [div_le_div_iff_of_pos_right hd] at h
    exact_mod_cast h
  simp only [oddNext_coeff_mul]
  have hsplit : ∑ k : Fin 1260, oddEnergy k *
      (((oddSumCn k j * oddNextXn k : ℤ) : ℝ) / 2 ^ (2 * 98)) =
      (oddNextBJ j : ℝ) / (((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 98)) +
        ∑ k : Fin 1260, (oddEnergy k - (oddSumElO k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ)) *
          (((oddSumCn k j * oddNextXn k : ℤ) : ℝ) / 2 ^ (2 * 98)) := by
    rw [oddNextBJ, intSum_eq_sum, Finset.sum_range, Int.cast_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    push_cast
    field_simp
    ring
  have hwidth : |∑ k : Fin 1260, (oddEnergy k - (oddSumElO k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ)) *
      (((oddSumCn k j * oddNextXn k : ℤ) : ℝ) / 2 ^ (2 * 98))| ≤
      (oddNextWJ j : ℝ) / (((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 98)) := by
    rw [oddNextWJ, absColumnSum_eq, Nat.cast_sum, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hlo k))]
    have h1 : oddEnergy k - (oddSumElO k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) ≤
        ((oddSumEhI k - oddSumElO k : ℕ) : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hle k), sub_div]
      linarith [hhi k]
    have h2 : |((oddSumCn k j * oddNextXn k : ℤ) : ℝ) / 2 ^ (2 * 98)| =
        (((oddSumCn k j).natAbs : ℕ) : ℝ) * (((oddNextXn k).natAbs : ℕ) : ℝ) / 2 ^ (2 * 98) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * 98)), Int.cast_mul, abs_mul,
        Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    rw [h2]
    calc (oddEnergy k - (oddSumElO k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ)) *
          ((((oddSumCn k j).natAbs : ℕ) : ℝ) * (((oddNextXn k).natAbs : ℕ) : ℝ) / 2 ^ (2 * 98))
        ≤ ((oddSumEhI k - oddSumElO k : ℕ) : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) *
          ((((oddSumCn k j).natAbs : ℕ) : ℝ) * (((oddNextXn k).natAbs : ℕ) : ℝ) /
            2 ^ (2 * 98)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by
          push_cast
          field_simp
  have hchk := (Nat.cast_le (α := ℝ)).mpr (oddNextCross_check j)
  push_cast [Nat.cast_natAbs] at hchk
  rw [hsplit]
  have hD : (0 : ℝ) < ((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 98) := by positivity
  calc |(oddNextBJ j : ℝ) / (((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 98)) +
        ∑ k : Fin 1260, (oddEnergy k - (oddSumElO k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ)) *
          (((oddSumCn k j * oddNextXn k : ℤ) : ℝ) / 2 ^ (2 * 98))|
      ≤ |(oddNextBJ j : ℝ)| / (((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 98)) +
          (oddNextWJ j : ℝ) / (((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 98)) :=
        (abs_add_le _ _).trans (add_le_add (by rw [abs_div, abs_of_pos hD]) hwidth)
    _ = (|(oddNextBJ j : ℝ)| + (oddNextWJ j : ℝ)) /
          (((200 * 2 ^ 202 : ℕ) : ℝ) * 2 ^ (2 * 98)) := by
        ring
    _ ≤ 1 / 10 ^ 6 := by
        rw [div_le_div_iff₀ hD (by positivity)]
        push_cast
        linarith

/-- The stored eigenvalues are at most `64`. -/
theorem oddEigenvalue_le (j : Fin 25) : oddEigenTable.eigenvalue j ≤ 64 := by
  have h := (Nat.cast_le (α := ℝ)).mpr (oddNextLam_le j)
  push_cast at h
  rw [oddSum_eigenvalue, div_le_iff₀ (by positivity)]
  linarith

/-- **The cross terms of the new vector**: for every stored eigenvector `C_j`,
`|C_jᵀ (A - δ B) x| ≤ 10⁻⁴` for `δ = 7267/16384`. The cross term is `(λ̄_j - δ) C_jᵀ B x` plus
the residual of `C_j` against `x`; the first is small by `oddNext_bprod_le`, the second by the
residual sum `oddResidueSum_le` of (4.76) and the Cauchy-Schwarz inequality with the weights
`B k k`. With `λ̄_j ≤ 64` (`oddEigenvalue_le`) and `xᵀ B x ≤ 2` (`oddNextSB_le`) the two parts are
at most `64 · 10⁻⁶` and `(3/2) · 2.799·10⁻⁷ · 64`, together `9.09·10⁻⁵`. This is the hypothesis
on the cross terms of `exists_submodule_le_dotProduct_mulVec_of_columns_cons` in
`exists_odd_next_rayleigh_ge`. -/
theorem oddNext_cross (j : Fin 25) :
    |oddStoredVector j ⬝ᵥ (oddMatrixQ - (7267 / 16384 : ℝ) • Matrix.diagonal oddEnergy) *ᵥ
      oddNextVec| ≤ 1 / 10 ^ 4 := by
  have hlam0 := oddEigenTable_eigenvalue_pos j
  have hlam := oddEigenvalue_le j
  have hb := oddNext_bprod_le j
  -- the residual of the stored eigenvector, from the second sum of (4.76)
  have hres : ∑ k, ((oddStoredVector j ᵥ* oddMatrixQ) k -
      oddEigenTable.eigenvalue j * (oddEnergy k * oddStoredVector j k)) ^ 2 / oddEnergy k ≤
      (2799 / 10 ^ 10 : ℝ) ^ 2 * oddEigenTable.eigenvalue j ^ 2 := by
    have hterm := Finset.single_le_sum (f := fun j ↦ (∑ k,
      (((fun p ↦ oddEigenTable.coeff p j) ᵥ* oddEigenTable.matrixQ QBall) k -
        oddEigenTable.eigenvalue j * (oddEigenTable.energyDiag eta2 k *
          oddEigenTable.coeff k j)) ^ 2 / oddEigenTable.energyDiag eta2 k) /
      oddEigenTable.eigenvalue j ^ 2) (fun i _ ↦ div_nonneg (Finset.sum_nonneg fun k _ ↦
        div_nonneg (sq_nonneg _) (oddEnergy_pos k).le) (sq_nonneg _)) (Finset.mem_univ j)
    have h := hterm.trans oddResidueSum_le
    rw [div_le_iff₀ (by positivity)] at h
    exact h
  have hCS : (∑ k, oddNextVec k * ((oddStoredVector j ᵥ* oddMatrixQ) k -
      oddEigenTable.eigenvalue j * (oddEnergy k * oddStoredVector j k))) ^ 2 ≤
      (∑ k, oddEnergy k * oddNextVec k ^ 2) * ∑ k, ((oddStoredVector j ᵥ* oddMatrixQ) k -
        oddEigenTable.eigenvalue j * (oddEnergy k * oddStoredVector j k)) ^ 2 / oddEnergy k :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun k _ ↦ mul_nonneg (oddEnergy_pos k).le (sq_nonneg _))
      (fun k _ ↦ div_nonneg (sq_nonneg _) (oddEnergy_pos k).le)
      (fun k _ ↦ le_of_eq (by
        have := (oddEnergy_pos k).ne'
        field_simp))
  have hmass : ∑ k, oddEnergy k * oddNextVec k ^ 2 ≤ 2 := by
    have h1 := oddNext_mass_le
    rw [dotProduct_diagonal_mulVec] at h1
    have h2 := (Nat.cast_le (α := ℝ)).mpr (oddNextSB_le 0)
    push_cast at h2
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have hR : |∑ k, oddNextVec k * ((oddStoredVector j ᵥ* oddMatrixQ) k -
      oddEigenTable.eigenvalue j * (oddEnergy k * oddStoredVector j k))| ≤
      3 / 2 * (2799 / 10 ^ 10) * oddEigenTable.eigenvalue j := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ _ := hCS
      _ ≤ 2 * ((2799 / 10 ^ 10 : ℝ) ^ 2 * oddEigenTable.eigenvalue j ^ 2) :=
          mul_le_mul hmass hres (Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _)
            (oddEnergy_pos k).le) (by norm_num)
      _ ≤ (3 / 2 * (2799 / 10 ^ 10) * oddEigenTable.eigenvalue j) ^ 2 := by
          nlinarith [sq_nonneg (oddEigenTable.eigenvalue j)]
  -- the two parts of the cross term
  have hA : oddStoredVector j ⬝ᵥ oddMatrixQ *ᵥ oddNextVec =
      ∑ k, oddNextVec k * ((oddStoredVector j ᵥ* oddMatrixQ) k -
        oddEigenTable.eigenvalue j * (oddEnergy k * oddStoredVector j k)) +
      oddEigenTable.eigenvalue j * ∑ k, oddEnergy k * (oddStoredVector j k * oddNextVec k) := by
    rw [dotProduct_mulVec, mul_sum, ← sum_add_distrib]
    simp only [dotProduct]
    exact sum_congr rfl fun k _ ↦ by ring
  have hB : oddStoredVector j ⬝ᵥ Matrix.diagonal oddEnergy *ᵥ oddNextVec =
      ∑ k, oddEnergy k * (oddStoredVector j k * oddNextVec k) := by
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hA, hB]
  set b := ∑ k, oddEnergy k * (oddStoredVector j k * oddNextVec k)
  set r := ∑ k, oddNextVec k * ((oddStoredVector j ᵥ* oddMatrixQ) k -
    oddEigenTable.eigenvalue j * (oddEnergy k * oddStoredVector j k))
  have e1 : r + oddEigenTable.eigenvalue j * b - 7267 / 16384 * b =
      r + (oddEigenTable.eigenvalue j - 7267 / 16384) * b := by ring
  have hd : |oddEigenTable.eigenvalue j - 7267 / 16384| ≤ 64 := by
    rw [abs_le]
    constructor <;> linarith
  rw [e1]
  calc |r + (oddEigenTable.eigenvalue j - 7267 / 16384) * b|
      ≤ |r| + |oddEigenTable.eigenvalue j - 7267 / 16384| * |b| :=
        (abs_add_le _ _).trans (by rw [abs_mul])
    _ ≤ 3 / 2 * (2799 / 10 ^ 10) * oddEigenTable.eigenvalue j + 64 * (1 / 10 ^ 6) :=
        add_le_add hR (mul_le_mul hd hb (abs_nonneg _) (by norm_num))
    _ ≤ 1 / 10 ^ 4 := by linarith

end NavierStokes.Nonuniqueness.Exact.November
