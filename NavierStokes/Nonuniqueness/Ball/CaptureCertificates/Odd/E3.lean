/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3Check
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3G10
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3G11
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3G20
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3G21
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificateReduction

/-!
# The ε₃ field of the odd capture certificate

`oddCapture_eps3` is the `eps3` field of `OddCaptureCertificate`, from the dense check
`oddE3_check` of `C̃ᵀ Ṽ - C̃ᵀ diag(dg + 118) C̃ / 2 ^ 40 - 4 π (1 - ε₃) Λ̃ - ν I` at the
center, its Gram rows and the norms of the K₆ certificate, through
`oddCapture_eps3_of_center`.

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
/-- **The ε₃ field of the odd capture certificate.** -/
theorem oddCapture_eps3 (d : Fin 25 → ℝ) :
    0 ≤ d ⬝ᵥ ((oddCaptureCoefficientsᵀ * ballCompensationMatrix oddTrialFunction *
      oddCaptureCoefficients - (1 - (Frozen.eps3 : ℝ)) • diagonal oddCaptureEigenvalue) *ᵥ
        d) := by
  have hζ' := sum_sq_le_of_gramCheck (c := 96 + 0) (fun k j ↦ oddK6Cnum k j * 2 ^ oddCapP k)
    (signedSlot_eq_gram_of_rows _ _ oddE4_Ct_le oddE4_Ct_le (w := 234) (by norm_num)
      (fun j ↦ by
    rcases Nat.lt_or_ge j.val 8 with h0 | h0
    · exact oddK6GzRows_eq_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 17 with h1 | h1
    · exact oddK6GzRows_eq_1 j h0 h1
    exact oddK6GzRows_eq_2 j h1 j.isLt)) (by decide) (oddK6zeta_check 0)
  have hCr : ∀ (j : Fin 25) (l : ℕ),
      (roundedColumn oddK6Cnum (fun k ↦ oddCapP k) (96 + 0) 50 j l).natAbs ≤
        4503599627370496 := by
    intro j l
    unfold roundedColumn
    split_ifs with hl
    · have := natAll_spec (oddK6Cr_le ⟨l, hl⟩) j.isLt
      simp only [j.isLt, dite_true, Nat.ble_eq] at this
      exact this
    · simp
  have hΦ' := frobenius_le_of_productChecks (c := 96 + 0) (w := 109) (αv := 73786976294838206464)
    (sA := 40) (sC := 50) (tV := 24) (gb := 67) (ab := 46)
    (vb := 32) (BB := 4503599627370496) (Arow := oddCapA.getNat) (Vcol := oddK6V.getNat)
    oddK6Cnum (fun k ↦ oddCapP k) (by decide) (by decide) (by decide) (by decide) (by decide)
    (forall_lt_of_forall_fin oddCapA_guard) (forall_lt_of_forall_fin oddK6V_guard) hCr
    (by decide) (by decide) (by decide)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 8 with h0 | h0
    · exact oddK6V_check_0 j (Nat.zero_le _) h0
    rcases Nat.lt_or_ge j.val 17 with h1 | h1
    · exact oddK6V_check_1 j h0 h1
    exact oddK6V_check_2 j h1 j.isLt)
    (η := 1048891 / 17592186044416) (Φ := 10581963543 / 1000000000000000)
    (by simp only [slotBias_eq]; norm_num) (by norm_num)
  have hDg : ∀ k : Fin 1260, (((oddCapDg k + 118 : ℕ) : ℤ)).natAbs ≤ 29475990751 := fun k ↦ by
    have := (oddCapModeOk_spec k).2.2.2.2.1
    simp only [Int.natAbs_natCast]
    omega
  have hG1 := signedSlot_eq_gram_of_rows (fun k j ↦ oddK6Cnum k j * 2 ^ oddCapP k)
    (fun (k : Fin 1260) (j : Fin 25) ↦ signedSlot 109 k.val (oddK6V.getNat j.val))
    oddE4_Ct_le oddE4_Vt_le (w := 154) (by simp only [slotBias_eq]; norm_num)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 12 with h0 | h0
    · exact oddE3G1Rows_eq_0 j (Nat.zero_le _) h0
    exact oddE3G1Rows_eq_1 j h0 j.isLt)
  have hG2 := signedSlot_eq_gram_of_rows (fun k j ↦ oddK6Cnum k j * 2 ^ oddCapP k)
    (fun (k : Fin 1260) (j : Fin 25) ↦
      (((oddCapDg k + 118 : ℕ) : ℤ)) * (oddK6Cnum k j * 2 ^ oddCapP k))
    oddE4_Ct_le (fun k j ↦ by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hDg k) (oddE4_Ct_le k j))
    (w := 268) (by norm_num)
    (fun j ↦ by
    rcases Nat.lt_or_ge j.val 12 with h0 | h0
    · exact oddE3G2Rows_eq_0 j (Nat.zero_le _) h0
    exact oddE3G2Rows_eq_1 j h0 j.isLt)
  have hcert := gram_cert_of_check (fun k j ↦ oddK6Cnum k j * 2 ^ oddCapP k)
    (fun (k : Fin 1260) (j : Fin 25) ↦ signedSlot 109 k.val (oddK6V.getNat j.val))
    (fun k ↦ ((oddCapDg k + 118 : ℕ) : ℤ)) oddK6Lam (cg := 96 + 0) (tV := 24) (c := 108)
    (sd := 40) (by norm_num) (pn := 3141599968584) (pd := 1000000000000)
    (νn := 43285847) (νd := 100000000000)
    (G := fun i j ↦ signedSlot 154 j.val (oddE3G1Rows i.val) * 2 ^ 112 -
      signedSlot 268 j.val (oddE3G2Rows i.val))
    (fun i j ↦ by
      rw [hG1, hG2, show (96 + 0 + 40 - 24 : ℕ) = 112 by norm_num, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring)
    (by norm_num) (by norm_num) (oddE3_check 0)
  refine oddCapture_eps3_of_center (σ := oddCapSigma) (a := oddCapCenter)
    (mhi := fun k ↦ 5000 * (((oddCapDg k + 118 : ℕ) : ℝ) / 2 ^ 40))
    (V := fun k j ↦ (signedSlot 109 k.val (oddK6V.getNat j.val) : ℝ) / 2 ^ 24)
    (ζ := (4226225 : ℝ) / 1000000) (Φ := 10581963543 / 1000000000000000)
    (ν := (43285847 : ℝ) / 100000000000)
    (fun k ↦ by simp [oddCapSigma]) oddCapCenter_bound (by positivity) ?_ ?_ (by norm_num) ?_
    (by norm_num) ?_ d
  · intro v
    simp only [oddE4_coeff]
    simpa using hζ' v
  · intro k
    have h := oddCapMassShift k
    rw [abs_le] at h
    have hδ : (Frozen.deltaQ : ℝ) = 1 / 5000 := by norm_num [Frozen.deltaQ]
    rw [hδ] at h
    push_cast
    linarith [h.2]
  · simp only [oddE4_coeff, oddCapCenter]
    simpa using hΦ'
  · intro u
    have h := hcert u
    have hlam : ∀ j, oddCaptureEigenvalue j = ((oddK6Lam j : ℤ) : ℝ) / 2 ^ 108 := fun j ↦ by
      rw [oddCaptureEigenvalue_eq_numerator]; simp only [oddK6Lam]
    have hm : ∀ A B : Fin 1260 → ℝ,
        (Frozen.deltaQ : ℝ) * ∑ k, 5000 * A k * B k = ∑ k, A k * B k := fun A B ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by norm_num [Frozen.deltaQ]; ring
    have hL : 0 ≤ ∑ j, ((oddK6Lam j : ℤ) : ℝ) / 2 ^ 108 * u j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ by
        rw [← hlam]; exact mul_nonneg (oddCaptureEigenvalue_pos j).le (sq_nonneg _)
    have hpi : 4 * Real.pi * (1 - (Frozen.eps3 : ℝ)) ≤ 4 * (3141599968584 / 1000000000000 : ℝ) := by
      have := Real.pi_lt_d4
      norm_num [Frozen.eps3]
      nlinarith
    simp only [oddE4_coeff]
    simp only [Nat.cast_ofNat, Int.cast_natCast] at h
    rw [hm]
    simp only [hlam]
    nlinarith [h, mul_le_mul_of_nonneg_right hpi hL]

end NavierStokes.Nonuniqueness.Ball
