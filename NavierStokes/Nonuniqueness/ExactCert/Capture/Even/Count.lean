/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.CountCheck
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.CountG1Rows0
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.CountG1Rows1
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.CountG1Rows2
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.CountG2Rows0
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.CountG2Rows1
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.CountG2Rows2
public import Upstream.PDEAtlas.Analysis.Matrix.GramWeightWidth

/-!
# The retained even eigenvalues from below, and the Gram matrix of the energies

## Motivation

Section 6.3 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 64) says that the `18` retained
eigenvalues of the even matrix problem are at least `0.45`. Is the quotient `uᵀ A u / uᵀ B u` at
least `0.45` on the span of the stored eigenvectors, and are these vectors orthonormal for `B` up
to a small error, as (4.76) needs?

## The idea

The Gram matrix of `P - δ B` on the stored eigenvectors is close to `Λ̄ - δ`: the centre of the
pairing matrix gives it up to the bilinear bound, and the upper energy weights of level 8 bound
`B`. One dense check on `18 × 18` integers shows that it stays above `(1/100) Λ̄` for `δ = 29/64`,
with a margin `1/1000` that pays for the errors. The same Gram rows of the upper energy weights
are within `221·10⁻⁸` of the identity in every entry, and the width of the weights adds the rest
of the Gram defect.

## Main results

All for one example, the even sector and the November data.

* `evenRetained_gram`: `Cᵀ (P - (29/64) B) C - (1/100) diag(λ̄) ⪰ 0` for the signed stored
  eigenvectors `C` and the pairing matrix `P`.
* `evenGramDefect_sq_le`: the sum of the squares of the entries of `Cᵀ B C - I` is at most
  `(1/5000)²`, for the matrix `B` of (6.6) and the stored eigenvectors.

## Relations

`gramMatrix_nonneg_of_center`, `gram_cert_of_check`, `sum_sq_le_of_gramCheck`,
`frobenius_le_of_productChecks`, `signedSlot_eq_gram_of_rows` (PDEAtlas); the centre, the products
and the norm check of the certificate of (4.74) (`Center.lean`, `K6.lean`); level 8's
`evenCapEh_abs`. Level 8's twin is its field `evenCapture_eps3`, with the mass shift in place of
`B`. `ExactCert/Capture/Final.lean` states the bound for the matrices of (6.6).
`sum_sq_weightedGram_sub_one_le` (`Upstream/PDEAtlas/Analysis/Matrix/GramWeightWidth.lean`) turns
the width of the energy table into the Gram defect.

## What stays open

The Gram defect is bounded by the width of level 8's table of the energies, not by its true size,
which is below `10⁻¹²` in floating point. Written by `Computation/Exact/generate-ball-capture.py`;
do not edit.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness Matrix PDE.Analysis.Matrix
open NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball NavierStokes.Nonuniqueness.Exact.Ball.Capture
open NavierStokes.Nonuniqueness.Exact.Ball.Pairing MeasureTheory PDE.Fluid.Stokes.Ball
open scoped RealInnerProductSpace

set_option exponentiation.threshold 4096 in
/-- **The Gram form of `P - (29/64) B` on the stored even eigenvectors.** With the pairing matrix
`P`, the energies `B`, the signed stored eigenvectors `C` and the stored eigenvalues `λ̄`,
`Cᵀ (P - (29/64) B) C - (1/100) diag(λ̄) ⪰ 0`. -/
theorem evenRetained_gram (d : Fin 18 → ℝ) :
    0 ≤ d ⬝ᵥ ((evenSignedCoeffᵀ * (Matrix.of evenPairing - (29 / 64 : ℝ) • diagonal evenEnergy) *
      evenSignedCoeff - (1 / 100 : ℝ) • diagonal evenEigenTable.eigenvalue) *ᵥ d) := by
  have hζ' := sum_sq_le_of_gramCheck (c := 97 + 3)
    (fun k j ↦ evenK6Cnum k j * 2 ^ evenCapP k)
    (signedSlot_eq_gram_of_rows _ _ evenK6Ct_le evenK6Ct_le (w := 244) (by norm_num)
      (fun j ↦ by
    rcases Nat.lt_or_ge j.val 6 with h0 | h0
    · exact evenK6GzRows_eq_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 12 with h1 | h1
    · exact evenK6GzRows_eq_1 j h0 h1
    exact evenK6GzRows_eq_2 j h1 j.isLt)) (by decide) (evenK6zeta_check 0)
  have hΦ' := frobenius_le_of_productChecks (c := 97 + 3) (w := 104)
    (αv := 4611686018427387904)
    (sA := 40) (sC := 50) (tV := 28) (gb := 63) (ab := 43)
    (vb := 32) (BB := 1125899906842624) (Arow := evenCenterRows.getNat) (Vcol := evenK6V.getNat)
    evenK6Cnum (fun k ↦ evenCapP k) (by decide) (by decide) (by decide) (by decide) (by decide)
    (forall_lt_of_forall_fin evenCenterRows_guard) (forall_lt_of_forall_fin evenK6V_guard)
    evenK6Cr_bound (by decide) (by decide) (by decide)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 6 with h0 | h0
    · exact evenK6V_check_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 12 with h1 | h1
    · exact evenK6V_check_1 j h0 h1
    exact evenK6V_check_2 j h1 j.isLt)
    (η := 2098409 / 562949953421312) (Φ := 140173103 / 250000000000000)
    (by simp only [slotBias_eq]; norm_num) (by norm_num)
  have hG1 := signedSlot_eq_gram_of_rows (fun k j ↦ evenK6Cnum k j * 2 ^ evenCapP k)
    (fun (k : Fin 1257) (j : Fin 18) ↦ signedSlot 104 k.val (evenK6V.getNat j.val))
    evenK6Ct_le evenK6Vt_le (w := 159) (by simp only [slotBias_eq]; norm_num)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 6 with h0 | h0
    · exact evenCountG1Rows_eq_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 12 with h1 | h1
    · exact evenCountG1Rows_eq_1 j h0 h1
    exact evenCountG1Rows_eq_2 j h1 j.isLt)
  have hG2 := signedSlot_eq_gram_of_rows (fun k j ↦ evenK6Cnum k j * 2 ^ evenCapP k)
    (fun (k : Fin 1257) (j : Fin 18) ↦
      evenCountDg k * (evenK6Cnum k j * 2 ^ evenCapP k))
    evenK6Ct_le (fun k j ↦ by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (evenCountDg_le k) (evenK6Ct_le k j))
    (w := 309) (by norm_num)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 6 with h0 | h0
    · exact evenCountG2Rows_eq_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 12 with h1 | h1
    · exact evenCountG2Rows_eq_1 j h0 h1
    exact evenCountG2Rows_eq_2 j h1 j.isLt)
  have hcert := gram_cert_of_check (fun k j ↦ evenK6Cnum k j * 2 ^ evenCapP k)
    (fun (k : Fin 1257) (j : Fin 18) ↦ signedSlot 104 k.val (evenK6V.getNat j.val))
    (fun k ↦ evenCountDg k) evenK6Lam (cg := 97 + 3) (tV := 28) (c := 54)
    (sd := 66) (by norm_num) (pn := 1) (pd := 400)
    (νn := 1) (νd := 1000)
    (G := fun i j ↦ signedSlot 159 j.val (evenCountG1Rows i.val) * 2 ^ 138 -
      signedSlot 309 j.val (evenCountG2Rows i.val))
    (fun i j ↦ by
      rw [hG1, hG2, show (97 + 3 + 66 - 28 : ℕ) = 138 by norm_num, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring)
    (by norm_num) (by norm_num) (evenCount_check 0)
  refine gramMatrix_nonneg_of_center (S := Matrix.of evenPairing) (M := diagonal evenEnergy)
    (σ := evenCapSigma) (fun k ↦ by simp [evenCapSigma]) rfl (a := evenCenter)
    (mhi := fun k ↦ ((evenCapEh k : ℝ) * 2 ^ 20 + 1969372928455) / 2 ^ 60)
    (V := fun k j ↦ (signedSlot 104 k.val (evenK6V.getNat j.val) : ℝ) / 2 ^ 28)
    (ζ := (1260503 : ℝ) / 1000000) (Φ := 140173103 / 250000000000000)
    (ν := (1 : ℝ) / 1000)
    evenCenter_bound (by positivity) ?_ (fun k l h ↦ diagonal_apply_ne _ h) ?_ (by norm_num)
    (by norm_num) ?_ (by norm_num) ?_ d
  · intro v
    simp only [evenCoeff_div_sigma]
    simpa using hζ' v
  · intro k
    rw [diagonal_apply_eq]
    have h := evenCapEh_abs k
    rw [evenEnergy_eq, abs_le] at h
    have e : ((evenCapEh k : ℝ) * 2 ^ 20 + 1969372928455) / 2 ^ 60 =
        (evenCapEh k : ℝ) / 2 ^ 40 + 1969372928455 / 2 ^ 60 := by ring
    rw [e]
    linarith [h.2]
  · simp only [evenCoeff_div_sigma, evenCenter]
    simpa using hΦ'
  · intro u
    have h := hcert u
    have hT2 : ∀ Q : Fin 1257 → ℝ,
        ∑ k : Fin 1257, (((evenCountDg k : ℤ)) : ℝ) / 2 ^ 66 * Q k ^ 2 =
          29 / 64 * ∑ k : Fin 1257,
            ((evenCapEh k : ℝ) * 2 ^ 20 + 1969372928455) / 2 ^ 60 * Q k ^ 2 := fun Q ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [evenCountDg]
      push_cast
      ring
    simp only [evenCoeff_div_sigma, evenEigenvalue_eq]
    simp only [hT2] at h
    push_cast at h ⊢
    linarith [h]

set_option exponentiation.threshold 4096 in
/-- **The Gram matrix of the energies on the stored even eigenvectors is the identity up to
`1/5000`**: with the matrix `B` of (6.6) and the stored eigenvectors `C`, the sum of the squares
of the entries of `Cᵀ B C - I` is at most `(1/5000)²`. So the Frobenius norm of `I - G_E` in
(4.76) is at most `1/5000`. The bound is that of level 8's table of the energies, whose width on
the scaled modes
is `2 · 1969372928455 / 2 ^ 60`: the Gram rows of the upper weights are within `221·10⁻⁸` of the
identity (`evenGramDefect_check`), and `sum_sq_weightedGram_sub_one_le` adds the width. -/
theorem evenGramDefect_sq_le :
    ∑ i : Fin 18, ∑ j : Fin 18, ((∑ k : Fin 1257, evenEigenTable.energyDiag eta2 k *
      evenEigenTable.coeff k i * evenEigenTable.coeff k j) - if i = j then 1 else 0) ^ 2 ≤
        (1 / 5000 : ℝ) ^ 2 := by
  have hζ' := sum_sq_le_of_gramCheck (c := 97 + 3)
    (fun k j ↦ evenK6Cnum k j * 2 ^ evenCapP k)
    (signedSlot_eq_gram_of_rows _ _ evenK6Ct_le evenK6Ct_le (w := 244) (by norm_num)
      (fun j ↦ by
    rcases Nat.lt_or_ge j.val 6 with h0 | h0
    · exact evenK6GzRows_eq_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 12 with h1 | h1
    · exact evenK6GzRows_eq_1 j h0 h1
    exact evenK6GzRows_eq_2 j h1 j.isLt)) (by decide) (evenK6zeta_check 0)
  have hG2 := signedSlot_eq_gram_of_rows (fun k j ↦ evenK6Cnum k j * 2 ^ evenCapP k)
    (fun (k : Fin 1257) (j : Fin 18) ↦
      evenCountDg k * (evenK6Cnum k j * 2 ^ evenCapP k))
    evenK6Ct_le (fun k j ↦ by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (evenCountDg_le k) (evenK6Ct_le k j))
    (w := 309) (by norm_num)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 6 with h0 | h0
    · exact evenCountG2Rows_eq_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 12 with h1 | h1
    · exact evenCountG2Rows_eq_1 j h0 h1
    exact evenCountG2Rows_eq_2 j h1 j.isLt)
  have hσ : ∀ k : Fin 1257, evenCapSigma k ≠ 0 := fun k ↦ by simp [evenCapSigma]
  have hE : ∀ k : Fin 1257, |evenCapSigma k ^ 2 * evenEnergy k - (evenCapEh k : ℝ) / 2 ^ 40| ≤
      (1969372928455 : ℝ) / 2 ^ 60 := fun k ↦ by
    have h := evenCapEh_abs k
    rwa [evenEnergy_eq] at h
  have hwu : ∀ k : Fin 1257, evenCapSigma k ^ 2 * evenEnergy k ≤
      ((evenCapEh k : ℝ) * 2 ^ 20 + 1969372928455) / 2 ^ 60 := fun k ↦ by
    have h := abs_le.mp (hE k)
    have e : ((evenCapEh k : ℝ) * 2 ^ 20 + 1969372928455) / 2 ^ 60 =
        (evenCapEh k : ℝ) / 2 ^ 40 + 1969372928455 / 2 ^ 60 := by ring
    rw [e]
    linarith [h.2]
  have huw : ∀ k : Fin 1257, ((evenCapEh k : ℝ) * 2 ^ 20 + 1969372928455) / 2 ^ 60 -
      2 * 1969372928455 / 2 ^ 60 ≤ evenCapSigma k ^ 2 * evenEnergy k := fun k ↦ by
    have h := abs_le.mp (hE k)
    have e : ((evenCapEh k : ℝ) * 2 ^ 20 + 1969372928455) / 2 ^ 60 -
        2 * 1969372928455 / 2 ^ 60 = (evenCapEh k : ℝ) / 2 ^ 40 - 1969372928455 / 2 ^ 60 := by ring
    rw [e]
    linarith [h.1]
  have hζ : ∀ j : Fin 18, ∑ k : Fin 1257, (evenSignedCoeff k j / evenCapSigma k) ^ 2 ≤
      ((1260503 : ℝ) / 1000000) ^ 2 := fun j ↦ by
    have h := hζ' (fun j' : Fin 18 ↦ if j' = j then (1 : ℝ) else 0)
    have e1 : ∀ l : Fin 1257, ∑ j' : Fin 18,
        (((evenK6Cnum l j' * 2 ^ evenCapP l : ℤ) : ℝ) / 2 ^ (97 + 3)) *
          (if j' = j then (1 : ℝ) else 0) =
        ((evenK6Cnum l j * 2 ^ evenCapP l : ℤ) : ℝ) / 2 ^ (97 + 3) := fun l ↦ by
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by rw [ite_eq_right hb, mul_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), ite_eq_left rfl, mul_one]
    have e2 : ∑ j' : Fin 18, (if j' = j then (1 : ℝ) else 0) ^ 2 = 1 := by
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by rw [ite_eq_right hb]; norm_num)
        (fun hj ↦ absurd (Finset.mem_univ j) hj), ite_eq_left rfl, one_pow]
    simp only [e1] at h
    rw [e2, mul_one] at h
    simp only [evenCoeff_div_sigma]
    simpa using h
  have hε : ∀ i j : Fin 18, |(∑ k : Fin 1257,
      ((evenCapEh k : ℝ) * 2 ^ 20 + 1969372928455) / 2 ^ 60 *
        (evenSignedCoeff k i / evenCapSigma k) * (evenSignedCoeff k j / evenCapSigma k)) -
      if i = j then 1 else 0| ≤ 221 / 10 ^ 8 := by
    intro i j
    have hsum : (∑ k : Fin 1257, ((evenCapEh k : ℝ) * 2 ^ 20 + 1969372928455) / 2 ^ 60 *
        (evenSignedCoeff k i / evenCapSigma k) * (evenSignedCoeff k j / evenCapSigma k)) =
        64 * ((signedSlot 309 j.val (evenCountG2Rows i.val) : ℤ) : ℝ) / (29 * 2 ^ 266) := by
      rw [hG2 i j, Int.cast_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [evenCoeff_div_sigma, evenCoeff_div_sigma]
      simp only [evenCountDg]
      push_cast
      ring
    have hc := Nat.le_of_ble_eq_true
      (CAS.Numerics.natAll_spec (evenGramDefect_check i) j.isLt)
    have hT : (0 : ℝ) < 29 * 2 ^ 266 := by positivity
    have hcast : ∀ z : ℤ, z.natAbs * 10 ^ 8 ≤ 221 * (29 * 2 ^ 266) →
        |(z : ℝ)| * 10 ^ 8 ≤ 221 * (29 * 2 ^ 266) := fun z hz ↦ by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast hz
    rw [hsum]
    by_cases hij : i = j
    · have hv : i.val = j.val := congrArg Fin.val hij
      rw [ite_eq_left hv] at hc
      have h := hcast _ hc
      have hz : ((64 * signedSlot 309 j.val (evenCountG2Rows i.val) - 29 * 2 ^ 266 : ℤ) : ℝ) =
          64 * ((signedSlot 309 j.val (evenCountG2Rows i.val) : ℤ) : ℝ) - 29 * 2 ^ 266 := by
        push_cast
        ring
      have e : 64 * ((signedSlot 309 j.val (evenCountG2Rows i.val) : ℤ) : ℝ) / (29 * 2 ^ 266) - 1 =
          (64 * ((signedSlot 309 j.val (evenCountG2Rows i.val) : ℤ) : ℝ) - 29 * 2 ^ 266) /
            (29 * 2 ^ 266) := by
        field_simp
      rw [hz] at h
      rw [ite_eq_left hij, e, abs_div, abs_of_pos hT, div_le_div_iff₀ hT (by norm_num)]
      exact h
    · have hv : ¬ i.val = j.val := fun h ↦ hij (Fin.ext h)
      rw [ite_eq_right hv] at hc
      have h := hcast _ hc
      have hz : ((64 * signedSlot 309 j.val (evenCountG2Rows i.val) - 0 : ℤ) : ℝ) =
          64 * ((signedSlot 309 j.val (evenCountG2Rows i.val) : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hz] at h
      rw [ite_eq_right hij, sub_zero, abs_div, abs_of_pos hT, div_le_div_iff₀ hT (by norm_num)]
      exact h
  have hmain := sum_sq_weightedGram_sub_one_le
    (fun k : Fin 1257 ↦ evenCapSigma k ^ 2 * evenEnergy k)
    (fun k : Fin 1257 ↦ ((evenCapEh k : ℝ) * 2 ^ 20 + 1969372928455) / 2 ^ 60)
    (fun (k : Fin 1257) (j : Fin 18) ↦ evenSignedCoeff k j / evenCapSigma k)
    (τ := 2 * 1969372928455 / 2 ^ 60) (ζ := ((1260503 : ℝ) / 1000000) ^ 2) (ε := 221 / 10 ^ 8)
    (by positivity) hwu huw hζ hε
  have hconv : ∀ (k : Fin 1257) (i j : Fin 18), evenCapSigma k ^ 2 * evenEnergy k *
      (evenSignedCoeff k i / evenCapSigma k) * (evenSignedCoeff k j / evenCapSigma k) =
      evenEigenTable.energyDiag eta2 k * evenEigenTable.coeff k i * evenEigenTable.coeff k j :=
    fun k i j ↦ by
    have hs := evenSign_sq k
    have e : evenCapSigma k ^ 2 * evenEnergy k *
        (evenEigenTable.sign k * evenEigenTable.coeff k i / evenCapSigma k) *
        (evenEigenTable.sign k * evenEigenTable.coeff k j / evenCapSigma k) =
        (evenCapSigma k / evenCapSigma k) ^ 2 * evenEigenTable.sign k ^ 2 *
          (evenEnergy k * evenEigenTable.coeff k i * evenEigenTable.coeff k j) := by ring
    rw [evenSignedCoeff, Matrix.of_apply, Matrix.of_apply, e, div_self (hσ k), hs, one_pow,
      one_mul, one_mul, evenEnergy]
  simp only [hconv, Fintype.card_fin] at hmain
  exact hmain.trans (by norm_num)

end NavierStokes.Nonuniqueness.Exact.November
