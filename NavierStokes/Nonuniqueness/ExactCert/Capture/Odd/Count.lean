/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.CountCheck
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.CountG1Rows0
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.CountG1Rows1
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.CountG1Rows2
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.CountG2Rows0
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.CountG2Rows1
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.CountG2Rows2
public import Upstream.PDEAtlas.Analysis.Matrix.GramWeightWidth

/-!
# The retained odd eigenvalues from below, and the Gram matrix of the energies

## Motivation

Section 6.3 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 64) says that the `25` retained
eigenvalues of the odd matrix problem are at least `0.45`. Is the quotient `uᵀ A u / uᵀ B u` at
least `0.45` on the span of the stored eigenvectors, and are these vectors orthonormal for `B` up
to a small error, as (4.76) needs?

## The idea

The Gram matrix of `P - δ B` on the stored eigenvectors is close to `Λ̄ - δ`: the centre of the
pairing matrix gives it up to the bilinear bound, and the upper energy weights of level 8 bound
`B`. One dense check on `25 × 25` integers shows that it stays above `(1/100) Λ̄` for `δ = 29/64`,
with a margin `1/1000` that pays for the errors. The same Gram rows of the upper energy weights
are within `21·10⁻⁸` of the identity in every entry, and the width of the weights adds the rest of
the Gram defect.

## Main results

All for one example, the odd sector and the November data.

* `oddRetained_gram`: `Cᵀ (P - (29/64) B) C - (1/100) diag(λ̄) ⪰ 0` for the signed stored
  eigenvectors `C` and the pairing matrix `P`.
* `oddGramDefect_sq_le`: the sum of the squares of the entries of `Cᵀ B C - I` is at most
  `(1/5000)²`, for the matrix `B` of (6.6) and the stored eigenvectors.

## Relations

`gramMatrix_nonneg_of_center`, `gram_cert_of_check`, `sum_sq_le_of_gramCheck`,
`frobenius_le_of_productChecks`, `signedSlot_eq_gram_of_rows` (PDEAtlas); the centre, the products
and the norm check of the certificate of (4.75) (`Center.lean`, `K6.lean`); level 8's
`oddCapEh_abs`. Level 8's twin is its field `oddCapture_eps3`, with the mass shift in place of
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
/-- **The Gram form of `P - (29/64) B` on the stored odd eigenvectors.** With the pairing matrix
`P`, the energies `B`, the signed stored eigenvectors `C` and the stored eigenvalues `λ̄`,
`Cᵀ (P - (29/64) B) C - (1/100) diag(λ̄) ⪰ 0`. -/
theorem oddRetained_gram (d : Fin 25 → ℝ) :
    0 ≤ d ⬝ᵥ ((oddSignedCoeffᵀ * (Matrix.of oddPairing - (29 / 64 : ℝ) • diagonal oddEnergy) *
      oddSignedCoeff - (1 / 100 : ℝ) • diagonal oddEigenTable.eigenvalue) *ᵥ d) := by
  have hζ' := sum_sq_le_of_gramCheck (c := 98 + 0)
    (fun k j ↦ oddK6Cnum k j * 2 ^ oddCapP k)
    (signedSlot_eq_gram_of_rows _ _ oddK6Ct_le oddK6Ct_le (w := 234) (by norm_num)
      (fun j ↦ by
    rcases Nat.lt_or_ge j.val 8 with h0 | h0
    · exact oddK6GzRows_eq_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 17 with h1 | h1
    · exact oddK6GzRows_eq_1 j h0 h1
    exact oddK6GzRows_eq_2 j h1 j.isLt)) (by decide) (oddK6zeta_check 0)
  have hΦ' := frobenius_le_of_productChecks (c := 98 + 0) (w := 107)
    (αv := 4611686018427387904)
    (sA := 40) (sC := 50) (tV := 28) (gb := 63) (ab := 46)
    (vb := 34) (BB := 1125899906842624) (Arow := oddCenterRows.getNat) (Vcol := oddK6V.getNat)
    oddK6Cnum (fun k ↦ oddCapP k) (by decide) (by decide) (by decide) (by decide) (by decide)
    (forall_lt_of_forall_fin oddCenterRows_guard) (forall_lt_of_forall_fin oddK6V_guard)
    oddK6Cr_bound (by decide) (by decide) (by decide)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 8 with h0 | h0
    · exact oddK6V_check_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 17 with h1 | h1
    · exact oddK6V_check_1 j h0 h1
    exact oddK6V_check_2 j h1 j.isLt)
    (η := 65851 / 17592186044416) (Φ := 332176023 / 500000000000000)
    (by simp only [slotBias_eq]; norm_num) (by norm_num)
  have hG1 := signedSlot_eq_gram_of_rows (fun k j ↦ oddK6Cnum k j * 2 ^ oddCapP k)
    (fun (k : Fin 1260) (j : Fin 25) ↦ signedSlot 107 k.val (oddK6V.getNat j.val))
    oddK6Ct_le oddK6Vt_le (w := 156) (by simp only [slotBias_eq]; norm_num)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 8 with h0 | h0
    · exact oddCountG1Rows_eq_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 17 with h1 | h1
    · exact oddCountG1Rows_eq_1 j h0 h1
    exact oddCountG1Rows_eq_2 j h1 j.isLt)
  have hG2 := signedSlot_eq_gram_of_rows (fun k j ↦ oddK6Cnum k j * 2 ^ oddCapP k)
    (fun (k : Fin 1260) (j : Fin 25) ↦
      oddCountDg k * (oddK6Cnum k j * 2 ^ oddCapP k))
    oddK6Ct_le (fun k j ↦ by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (oddCountDg_le k) (oddK6Ct_le k j))
    (w := 299) (by norm_num)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 8 with h0 | h0
    · exact oddCountG2Rows_eq_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 17 with h1 | h1
    · exact oddCountG2Rows_eq_1 j h0 h1
    exact oddCountG2Rows_eq_2 j h1 j.isLt)
  have hcert := gram_cert_of_check (fun k j ↦ oddK6Cnum k j * 2 ^ oddCapP k)
    (fun (k : Fin 1260) (j : Fin 25) ↦ signedSlot 107 k.val (oddK6V.getNat j.val))
    (fun k ↦ oddCountDg k) oddK6Lam (cg := 98 + 0) (tV := 28) (c := 54)
    (sd := 66) (by norm_num) (pn := 1) (pd := 400)
    (νn := 1) (νd := 1000)
    (G := fun i j ↦ signedSlot 156 j.val (oddCountG1Rows i.val) * 2 ^ 136 -
      signedSlot 299 j.val (oddCountG2Rows i.val))
    (fun i j ↦ by
      rw [hG1, hG2, show (98 + 0 + 66 - 28 : ℕ) = 136 by norm_num, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring)
    (by norm_num) (by norm_num) (oddCount_check 0)
  refine gramMatrix_nonneg_of_center (S := Matrix.of oddPairing) (M := diagonal oddEnergy)
    (σ := oddCapSigma) (fun k ↦ by simp [oddCapSigma]) rfl (a := oddCenter)
    (mhi := fun k ↦ ((oddCapEh k : ℝ) * 2 ^ 20 + 195068458213) / 2 ^ 60)
    (V := fun k j ↦ (signedSlot 107 k.val (oddK6V.getNat j.val) : ℝ) / 2 ^ 28)
    (ζ := (1192296 : ℝ) / 1000000) (Φ := 332176023 / 500000000000000)
    (ν := (1 : ℝ) / 1000)
    oddCenter_bound (by positivity) ?_ (fun k l h ↦ diagonal_apply_ne _ h) ?_ (by norm_num)
    (by norm_num) ?_ (by norm_num) ?_ d
  · intro v
    simp only [oddCoeff_div_sigma]
    simpa using hζ' v
  · intro k
    rw [diagonal_apply_eq]
    have h := oddCapEh_abs k
    rw [oddEnergy_eq, abs_le] at h
    have e : ((oddCapEh k : ℝ) * 2 ^ 20 + 195068458213) / 2 ^ 60 =
        (oddCapEh k : ℝ) / 2 ^ 40 + 195068458213 / 2 ^ 60 := by ring
    rw [e]
    linarith [h.2]
  · simp only [oddCoeff_div_sigma, oddCenter]
    simpa using hΦ'
  · intro u
    have h := hcert u
    have hT2 : ∀ Q : Fin 1260 → ℝ,
        ∑ k : Fin 1260, (((oddCountDg k : ℤ)) : ℝ) / 2 ^ 66 * Q k ^ 2 =
          29 / 64 * ∑ k : Fin 1260,
            ((oddCapEh k : ℝ) * 2 ^ 20 + 195068458213) / 2 ^ 60 * Q k ^ 2 := fun Q ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [oddCountDg]
      push_cast
      ring
    simp only [oddCoeff_div_sigma, oddEigenvalue_eq]
    simp only [hT2] at h
    push_cast at h ⊢
    linarith [h]

set_option exponentiation.threshold 4096 in
/-- **The Gram matrix of the energies on the stored odd eigenvectors is the identity up to
`1/5000`**: with the matrix `B` of (6.6) and the stored eigenvectors `C`, the sum of the squares
of the entries of `Cᵀ B C - I` is at most `(1/5000)²`. So the Frobenius norm of `I - G_E` in
(4.76) is at most `1/5000`. The bound is that of level 8's table of the energies, whose width on
the scaled modes
is `2 · 195068458213 / 2 ^ 60`: the Gram rows of the upper weights are within `21·10⁻⁸` of the
identity (`oddGramDefect_check`), and `sum_sq_weightedGram_sub_one_le` adds the width. -/
theorem oddGramDefect_sq_le :
    ∑ i : Fin 25, ∑ j : Fin 25, ((∑ k : Fin 1260, oddEigenTable.energyDiag eta2 k *
      oddEigenTable.coeff k i * oddEigenTable.coeff k j) - if i = j then 1 else 0) ^ 2 ≤
        (1 / 5000 : ℝ) ^ 2 := by
  have hζ' := sum_sq_le_of_gramCheck (c := 98 + 0)
    (fun k j ↦ oddK6Cnum k j * 2 ^ oddCapP k)
    (signedSlot_eq_gram_of_rows _ _ oddK6Ct_le oddK6Ct_le (w := 234) (by norm_num)
      (fun j ↦ by
    rcases Nat.lt_or_ge j.val 8 with h0 | h0
    · exact oddK6GzRows_eq_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 17 with h1 | h1
    · exact oddK6GzRows_eq_1 j h0 h1
    exact oddK6GzRows_eq_2 j h1 j.isLt)) (by decide) (oddK6zeta_check 0)
  have hG2 := signedSlot_eq_gram_of_rows (fun k j ↦ oddK6Cnum k j * 2 ^ oddCapP k)
    (fun (k : Fin 1260) (j : Fin 25) ↦
      oddCountDg k * (oddK6Cnum k j * 2 ^ oddCapP k))
    oddK6Ct_le (fun k j ↦ by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (oddCountDg_le k) (oddK6Ct_le k j))
    (w := 299) (by norm_num)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 8 with h0 | h0
    · exact oddCountG2Rows_eq_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 17 with h1 | h1
    · exact oddCountG2Rows_eq_1 j h0 h1
    exact oddCountG2Rows_eq_2 j h1 j.isLt)
  have hσ : ∀ k : Fin 1260, oddCapSigma k ≠ 0 := fun k ↦ by simp [oddCapSigma]
  have hE : ∀ k : Fin 1260, |oddCapSigma k ^ 2 * oddEnergy k - (oddCapEh k : ℝ) / 2 ^ 40| ≤
      (195068458213 : ℝ) / 2 ^ 60 := fun k ↦ by
    have h := oddCapEh_abs k
    rwa [oddEnergy_eq] at h
  have hwu : ∀ k : Fin 1260, oddCapSigma k ^ 2 * oddEnergy k ≤
      ((oddCapEh k : ℝ) * 2 ^ 20 + 195068458213) / 2 ^ 60 := fun k ↦ by
    have h := abs_le.mp (hE k)
    have e : ((oddCapEh k : ℝ) * 2 ^ 20 + 195068458213) / 2 ^ 60 =
        (oddCapEh k : ℝ) / 2 ^ 40 + 195068458213 / 2 ^ 60 := by ring
    rw [e]
    linarith [h.2]
  have huw : ∀ k : Fin 1260, ((oddCapEh k : ℝ) * 2 ^ 20 + 195068458213) / 2 ^ 60 -
      2 * 195068458213 / 2 ^ 60 ≤ oddCapSigma k ^ 2 * oddEnergy k := fun k ↦ by
    have h := abs_le.mp (hE k)
    have e : ((oddCapEh k : ℝ) * 2 ^ 20 + 195068458213) / 2 ^ 60 -
        2 * 195068458213 / 2 ^ 60 = (oddCapEh k : ℝ) / 2 ^ 40 - 195068458213 / 2 ^ 60 := by ring
    rw [e]
    linarith [h.1]
  have hζ : ∀ j : Fin 25, ∑ k : Fin 1260, (oddSignedCoeff k j / oddCapSigma k) ^ 2 ≤
      ((1192296 : ℝ) / 1000000) ^ 2 := fun j ↦ by
    have h := hζ' (fun j' : Fin 25 ↦ if j' = j then (1 : ℝ) else 0)
    have e1 : ∀ l : Fin 1260, ∑ j' : Fin 25,
        (((oddK6Cnum l j' * 2 ^ oddCapP l : ℤ) : ℝ) / 2 ^ (98 + 0)) *
          (if j' = j then (1 : ℝ) else 0) =
        ((oddK6Cnum l j * 2 ^ oddCapP l : ℤ) : ℝ) / 2 ^ (98 + 0) := fun l ↦ by
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by rw [ite_eq_right hb, mul_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), ite_eq_left rfl, mul_one]
    have e2 : ∑ j' : Fin 25, (if j' = j then (1 : ℝ) else 0) ^ 2 = 1 := by
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by rw [ite_eq_right hb]; norm_num)
        (fun hj ↦ absurd (Finset.mem_univ j) hj), ite_eq_left rfl, one_pow]
    simp only [e1] at h
    rw [e2, mul_one] at h
    simp only [oddCoeff_div_sigma]
    simpa using h
  have hε : ∀ i j : Fin 25, |(∑ k : Fin 1260,
      ((oddCapEh k : ℝ) * 2 ^ 20 + 195068458213) / 2 ^ 60 *
        (oddSignedCoeff k i / oddCapSigma k) * (oddSignedCoeff k j / oddCapSigma k)) -
      if i = j then 1 else 0| ≤ 21 / 10 ^ 8 := by
    intro i j
    have hsum : (∑ k : Fin 1260, ((oddCapEh k : ℝ) * 2 ^ 20 + 195068458213) / 2 ^ 60 *
        (oddSignedCoeff k i / oddCapSigma k) * (oddSignedCoeff k j / oddCapSigma k)) =
        64 * ((signedSlot 299 j.val (oddCountG2Rows i.val) : ℤ) : ℝ) / (29 * 2 ^ 262) := by
      rw [hG2 i j, Int.cast_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [oddCoeff_div_sigma, oddCoeff_div_sigma]
      simp only [oddCountDg]
      push_cast
      ring
    have hc := Nat.le_of_ble_eq_true
      (CAS.Numerics.natAll_spec (oddGramDefect_check i) j.isLt)
    have hT : (0 : ℝ) < 29 * 2 ^ 262 := by positivity
    have hcast : ∀ z : ℤ, z.natAbs * 10 ^ 8 ≤ 21 * (29 * 2 ^ 262) →
        |(z : ℝ)| * 10 ^ 8 ≤ 21 * (29 * 2 ^ 262) := fun z hz ↦ by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast hz
    rw [hsum]
    by_cases hij : i = j
    · have hv : i.val = j.val := congrArg Fin.val hij
      rw [ite_eq_left hv] at hc
      have h := hcast _ hc
      have hz : ((64 * signedSlot 299 j.val (oddCountG2Rows i.val) - 29 * 2 ^ 262 : ℤ) : ℝ) =
          64 * ((signedSlot 299 j.val (oddCountG2Rows i.val) : ℤ) : ℝ) - 29 * 2 ^ 262 := by
        push_cast
        ring
      have e : 64 * ((signedSlot 299 j.val (oddCountG2Rows i.val) : ℤ) : ℝ) / (29 * 2 ^ 262) - 1 =
          (64 * ((signedSlot 299 j.val (oddCountG2Rows i.val) : ℤ) : ℝ) - 29 * 2 ^ 262) /
            (29 * 2 ^ 262) := by
        field_simp
      rw [hz] at h
      rw [ite_eq_left hij, e, abs_div, abs_of_pos hT, div_le_div_iff₀ hT (by norm_num)]
      exact h
    · have hv : ¬ i.val = j.val := fun h ↦ hij (Fin.ext h)
      rw [ite_eq_right hv] at hc
      have h := hcast _ hc
      have hz : ((64 * signedSlot 299 j.val (oddCountG2Rows i.val) - 0 : ℤ) : ℝ) =
          64 * ((signedSlot 299 j.val (oddCountG2Rows i.val) : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hz] at h
      rw [ite_eq_right hij, sub_zero, abs_div, abs_of_pos hT, div_le_div_iff₀ hT (by norm_num)]
      exact h
  have hmain := sum_sq_weightedGram_sub_one_le
    (fun k : Fin 1260 ↦ oddCapSigma k ^ 2 * oddEnergy k)
    (fun k : Fin 1260 ↦ ((oddCapEh k : ℝ) * 2 ^ 20 + 195068458213) / 2 ^ 60)
    (fun (k : Fin 1260) (j : Fin 25) ↦ oddSignedCoeff k j / oddCapSigma k)
    (τ := 2 * 195068458213 / 2 ^ 60) (ζ := ((1192296 : ℝ) / 1000000) ^ 2) (ε := 21 / 10 ^ 8)
    (by positivity) hwu huw hζ hε
  have hconv : ∀ (k : Fin 1260) (i j : Fin 25), oddCapSigma k ^ 2 * oddEnergy k *
      (oddSignedCoeff k i / oddCapSigma k) * (oddSignedCoeff k j / oddCapSigma k) =
      oddEigenTable.energyDiag eta2 k * oddEigenTable.coeff k i * oddEigenTable.coeff k j :=
    fun k i j ↦ by
    have hs := oddSign_sq k
    have e : oddCapSigma k ^ 2 * oddEnergy k *
        (oddEigenTable.sign k * oddEigenTable.coeff k i / oddCapSigma k) *
        (oddEigenTable.sign k * oddEigenTable.coeff k j / oddCapSigma k) =
        (oddCapSigma k / oddCapSigma k) ^ 2 * oddEigenTable.sign k ^ 2 *
          (oddEnergy k * oddEigenTable.coeff k i * oddEigenTable.coeff k j) := by ring
    rw [oddSignedCoeff, Matrix.of_apply, Matrix.of_apply, e, div_self (hσ k), hs, one_pow,
      one_mul, one_mul, oddEnergy]
  simp only [hconv, Fintype.card_fin] at hmain
  exact hmain.trans (by norm_num)

end NavierStokes.Nonuniqueness.Exact.November
