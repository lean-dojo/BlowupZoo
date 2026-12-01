/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E3Check
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E3G10
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E3G11
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E3G20
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E3G21
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificateReduction

/-!
# The ε₃ field of the even capture certificate

`evenCapture_eps3` is the `eps3` field of `EvenCaptureCertificate`, from the dense check
`evenE3_check` of `C̃ᵀ Ṽ - C̃ᵀ diag(dg + 356) C̃ / 2 ^ 40 - 4 π (1 - ε₃) Λ̃ - ν I` at the
center, its Gram rows and the norms of the K₆ certificate, through
`evenCapture_eps3_of_center`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Lemma 1: the constant `ε₃` of equation (4.16), in one-sided form.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Analysis.Matrix NavierStokes.Nonuniqueness Matrix

set_option exponentiation.threshold 4096 in
/-- **The ε₃ field of the even capture certificate.** -/
theorem evenCapture_eps3 (d : Fin 19 → ℝ) :
    0 ≤ d ⬝ᵥ ((evenCaptureCoefficientsᵀ * ballCompensationMatrix evenTrialFunction *
      evenCaptureCoefficients - (1 - (Frozen.eps3 : ℝ)) • diagonal evenCaptureEigenvalue) *ᵥ
        d) := by
  have hζ' := sum_sq_le_of_gramCheck (c := 96 + 3) (fun k j ↦ evenK6Cnum k j * 2 ^ evenCapP k)
    (signedSlot_eq_gram_of_rows _ _ evenE4_Ct_le evenE4_Ct_le (w := 246) (by norm_num)
      (fun j ↦ by
    rcases Nat.lt_or_ge j.val 6 with h0 | h0
    · exact evenK6GzRows_eq_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 13 with h1 | h1
    · exact evenK6GzRows_eq_1 j h0 h1
    exact evenK6GzRows_eq_2 j h1 j.isLt)) (by decide) (evenK6zeta_check 0)
  have hCr : ∀ (j : Fin 19) (l : ℕ),
      (roundedColumn evenK6Cnum (fun k ↦ evenCapP k) (96 + 3) 50 j l).natAbs ≤
        4503599627370496 := by
    intro j l
    unfold roundedColumn
    split_ifs with hl
    · have := natAll_spec (evenK6Cr_le ⟨l, hl⟩) j.isLt
      simp only [j.isLt, dite_true, Nat.ble_eq] at this
      exact this
    · simp
  have hΦ' := frobenius_le_of_productChecks (c := 96 + 3) (w := 106) (αv := 73786976294838206464)
    (sA := 40) (sC := 50) (tV := 24) (gb := 67) (ab := 43)
    (vb := 30) (BB := 4503599627370496) (Arow := evenCapA.getNat) (Vcol := evenK6V.getNat)
    evenK6Cnum (fun k ↦ evenCapP k) (by decide) (by decide) (by decide) (by decide) (by decide)
    (forall_lt_of_forall_fin evenCapA_guard) (forall_lt_of_forall_fin evenK6V_guard) hCr
    (by decide) (by decide) (by decide)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 6 with h0 | h0
    · exact evenK6V_check_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 13 with h1 | h1
    · exact evenK6V_check_1 j h0 h1
    exact evenK6V_check_2 j h1 j.isLt)
    (η := 33555689 / 562949953421312) (Φ := 9211730989 / 1000000000000000)
    (by simp only [slotBias_eq]; norm_num) (by norm_num)
  have hDg : ∀ k : Fin 1257, (((evenCapDg k + 356 : ℕ) : ℤ)).natAbs ≤ 18479739046 := fun k ↦ by
    have := (evenCapModeOk_spec k).2.2.2.2.1
    simp only [Int.natAbs_natCast]
    omega
  have hG1 := signedSlot_eq_gram_of_rows (fun k j ↦ evenK6Cnum k j * 2 ^ evenCapP k)
    (fun (k : Fin 1257) (j : Fin 19) ↦ signedSlot 106 k.val (evenK6V.getNat j.val))
    evenE4_Ct_le evenE4_Vt_le (w := 158) (by simp only [slotBias_eq]; norm_num)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 10 with h0 | h0
    · exact evenE3G1Rows_eq_0 j (Nat.zero_le _) h0
    exact evenE3G1Rows_eq_1 j h0 j.isLt)
  have hG2 := signedSlot_eq_gram_of_rows (fun k j ↦ evenK6Cnum k j * 2 ^ evenCapP k)
    (fun (k : Fin 1257) (j : Fin 19) ↦
      (((evenCapDg k + 356 : ℕ) : ℤ)) * (evenK6Cnum k j * 2 ^ evenCapP k))
    evenE4_Ct_le (fun k j ↦ by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hDg k) (evenE4_Ct_le k j))
    (w := 279) (by norm_num)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 10 with h0 | h0
    · exact evenE3G2Rows_eq_0 j (Nat.zero_le _) h0
    exact evenE3G2Rows_eq_1 j h0 j.isLt)
  have hcert := gram_cert_of_check (fun k j ↦ evenK6Cnum k j * 2 ^ evenCapP k)
    (fun (k : Fin 1257) (j : Fin 19) ↦ signedSlot 106 k.val (evenK6V.getNat j.val))
    (fun k ↦ ((evenCapDg k + 356 : ℕ) : ℤ)) evenK6Lam (cg := 96 + 3) (tV := 24) (c := 108)
    (sd := 40) (by norm_num) (pn := 3141599968584) (pd := 1000000000000)
    (νn := 100721647) (νd := 200000000000)
    (G := fun i j ↦ signedSlot 158 j.val (evenE3G1Rows i.val) * 2 ^ 115 -
      signedSlot 279 j.val (evenE3G2Rows i.val))
    (fun i j ↦ by
      rw [hG1, hG2, show (96 + 3 + 40 - 24 : ℕ) = 115 by norm_num, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring)
    (by norm_num) (by norm_num) (evenE3_check 0)
  refine evenCapture_eps3_of_center (σ := evenCapSigma) (a := evenCapCenter)
    (mhi := fun k ↦ 5000 * (((evenCapDg k + 356 : ℕ) : ℝ) / 2 ^ 40))
    (V := fun k j ↦ (signedSlot 106 k.val (evenK6V.getNat j.val) : ℝ) / 2 ^ 24)
    (ζ := (4468135 : ℝ) / 1000000) (Φ := 9211730989 / 1000000000000000)
    (ν := (100721647 : ℝ) / 200000000000)
    (fun k ↦ by simp [evenCapSigma]) evenCapCenter_bound (by positivity) ?_ ?_ (by norm_num) ?_
    (by norm_num) ?_ d
  · intro v
    simp only [evenE4_coeff]
    simpa using hζ' v
  · intro k
    have h := evenCapMassShift k
    rw [abs_le] at h
    have hδ : (Frozen.deltaQ : ℝ) = 1 / 5000 := by norm_num [Frozen.deltaQ]
    rw [hδ] at h
    push_cast
    linarith [h.2]
  · simp only [evenE4_coeff, evenCapCenter]
    simpa using hΦ'
  · intro u
    have h := hcert u
    have hlam : ∀ j, evenCaptureEigenvalue j = ((evenK6Lam j : ℤ) : ℝ) / 2 ^ 108 := fun j ↦ by
      rw [evenCaptureEigenvalue_eq_numerator]; simp only [evenK6Lam]
    have hm : ∀ A B : Fin 1257 → ℝ,
        (Frozen.deltaQ : ℝ) * ∑ k, 5000 * A k * B k = ∑ k, A k * B k := fun A B ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by norm_num [Frozen.deltaQ]; ring
    have hL : 0 ≤ ∑ j, ((evenK6Lam j : ℤ) : ℝ) / 2 ^ 108 * u j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ by
        rw [← hlam]; exact mul_nonneg (evenCaptureEigenvalue_pos j).le (sq_nonneg _)
    have hpi : 4 * Real.pi * (1 - (Frozen.eps3 : ℝ)) ≤ 4 * (3141599968584 / 1000000000000 : ℝ) := by
      have := Real.pi_lt_d4
      norm_num [Frozen.eps3]
      nlinarith
    simp only [evenE4_coeff]
    simp only [Nat.cast_ofNat, Int.cast_natCast] at h
    rw [hm]
    simp only [hlam]
    nlinarith [h, mul_le_mul_of_nonneg_right hpi hL]

end NavierStokes.Nonuniqueness.Ball
