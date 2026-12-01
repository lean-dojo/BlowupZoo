/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4Check
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4GE0
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4GE1
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4G10
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4G11
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4G20
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4G21
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4G30
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4G31
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificateReduction

/-!
# The ε₄ field of the odd capture certificate

`oddCapture_eps4` is the `eps4` field of `OddCaptureCertificate`, from the dense check
`oddE4_check` of the residual certificate at the center, its Gram rows and the energy
weights `oddCapEl_le`, `oddCapEh_abs`, through `oddCapture_eps4_of_center`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Lemma 2: the constant `ε₄`, in Loewner form.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Analysis.Matrix NavierStokes.Nonuniqueness Matrix

/-- Dividing the odd capture coefficient by its mode scale gives exactly
`(Cnum l j * 2^(p_l)) / 2^(96+0)` in `ℝ`, for all 1260 modes and 25 columns.
The mode scale itself uses an integer exponent difference, not natural subtraction. -/
theorem oddE4_coeff (l : Fin 1260) (j : Fin 25) :
    oddEigenvectorMatrix l j / oddCapSigma l =
      ((oddK6Cnum l j * 2 ^ oddCapP l : ℤ) : ℝ) / 2 ^ (96 + 0) := by
  rw [show ((2 : ℝ) ^ (96 + 0)) = 2 ^ 96 * 2 ^ 0 from pow_add _ _ _]
  simp only [oddEigenvectorMatrix, Matrix.of_apply, oddEigenvectors,
    cast_binaryGridToRat_ninetySix, oddCapSigma, oddK6Cnum]
  push_cast
  field_simp

/-- All 1260 by 25 odd scaled coefficient numerators `Cnum * 2^p` have absolute value
at most `2^110`. The bound concerns integers before division by the coefficient scale. -/
theorem oddE4_Ct_le (k : Fin 1260) (j : Fin 25) :
    (oddK6Cnum k j * 2 ^ oddCapP k).natAbs ≤ 2 ^ 110 := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  have h1 := natAbs_oddEigenvectorNumerator_le k j
  have h2 := oddK6Pexp_le k
  calc _ ≤ 2 ^ 95 * 2 ^ 15 :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by norm_num) h2)
    _ = 2 ^ 110 := by norm_num

/-- Every signed 109-bit slot of the 25 odd product columns, at rows below 1260, has
absolute value at most `slotBias 32`. This is the decoded integer consequence
of the product-column guard. -/
theorem oddE4_Vt_le (k : Fin 1260) (j : Fin 25) :
    (signedSlot 109 k.val (oddK6V.getNat j.val)).natAbs ≤ slotBias 32 :=
  natAbs_signedSlot_le_of_signedGuardCheck (by decide) (oddK6V_guard j) k.isLt

set_option exponentiation.threshold 4096 in
/-- **The ε₄ field of the odd capture certificate.** -/
theorem oddCapture_eps4 (b : Fin 25 → ℝ) :
    ∑ k, (∑ j, ballResidualMatrix oddRoot oddTrialFunction oddCaptureCoefficients
        oddCaptureEigenvalue k j * (b j / oddCaptureEigenvalue j)) ^ 2 /
        ballEnergyWeight oddRoot oddTrialFunction k ≤
      (Frozen.eps4Odd : ℝ) ^ 2 * ∑ k, ballEnergyWeight oddRoot oddTrialFunction k *
        (oddCaptureCoefficients *ᵥ b) k ^ 2 := by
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
  have hcert' := residual_cert_of_check (fun (k : Fin 1260) (j : Fin 25) ↦
      signedSlot 109 k.val (oddK6V.getNat j.val)) (fun k j ↦ oddK6Cnum k j * 2 ^ oddCapP k)
    oddK6Lam oddE4Eh oddE4El oddE4Ei (tV := 24) (cg := 96 + 0) (c := 108) (se := 40)
    (sl := 40) (si := 40) (by decide) (εn := 29) (εd := 2000) (θn := 1)
    (θd := 2) (νn := 74555413) (νd := 250000000000000) (by decide) (by decide) (by decide)
    (fun j ↦ mul_pos (oddEigenvalueNumerator_pos j) (by norm_num))
    (signedSlot_eq_gram_of_rows _ _ (fun k i ↦ by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (oddE4_bounds k).1 (oddE4_Ct_le k i))
      oddE4_Ct_le (w := 275) (by norm_num) (fun j ↦ by
    rcases Nat.lt_or_ge j.val 12 with h0 | h0
    · exact oddE4GERows_eq_0 j (Nat.zero_le _) h0
    exact oddE4GERows_eq_1 j h0 j.isLt))
    (residualGram_eq _
      (signedSlot_eq_gram_of_rows _ _ (fun k i ↦ by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul (oddE4_bounds k).2.1 (oddE4_Vt_le k i))
        oddE4_Vt_le (w := 117) (by simp only [slotBias_eq]; norm_num)
        (fun j ↦ by
    rcases Nat.lt_or_ge j.val 12 with h0 | h0
    · exact oddE4G1Rows_eq_0 j (Nat.zero_le _) h0
    exact oddE4G1Rows_eq_1 j h0 j.isLt))
      (signedSlot_eq_gram_of_rows _ _ (fun k i ↦ by
          rw [Int.natAbs_mul, Int.natAbs_mul]
          exact Nat.mul_le_mul (Nat.mul_le_mul (oddE4_bounds k).2.1 (oddE4_bounds k).2.2)
            (oddE4_Vt_le k i))
        oddE4_Ct_le (w := 238) (by simp only [slotBias_eq]; norm_num)
        (fun j ↦ by
    rcases Nat.lt_or_ge j.val 12 with h0 | h0
    · exact oddE4G2Rows_eq_0 j (Nat.zero_le _) h0
    exact oddE4G2Rows_eq_1 j h0 j.isLt))
      (signedSlot_eq_gram_of_rows _ _ (fun k i ↦ by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
          exact Nat.mul_le_mul (Nat.mul_le_mul (oddE4_bounds k).2.1
            (Nat.pow_le_pow_left (oddE4_bounds k).2.2 2)) (oddE4_Ct_le k i))
        oddE4_Ct_le (w := 359) (by norm_num) (fun j ↦ by
    rcases Nat.lt_or_ge j.val 12 with h0 | h0
    · exact oddE4G3Rows_eq_0 j (Nat.zero_le _) h0
    exact oddE4G3Rows_eq_1 j h0 j.isLt)))
    (oddE4_check 0)
  refine oddCapture_eps4_of_center (σ := oddCapSigma) (a := oddCapCenter)
    (elo := fun k ↦ (oddE4El k : ℝ) / 2 ^ 40) (einv := fun k ↦ (oddE4Ei k : ℝ) / 2 ^ 40)
    (ehat := fun k ↦ (oddE4Eh k : ℝ) / 2 ^ 40)
    (V := fun k j ↦ (signedSlot 109 k.val (oddK6V.getNat j.val) : ℝ) / 2 ^ 24)
    (θ := (1 : ℝ) / 2) (ζ := (4226225 : ℝ) / 1000000) (Φ := 10581963543 / 1000000000000000)
    (εe := 195068458213 / 2 ^ 60) (μlo := 46 / 100) (emax := (2188405194710 : ℝ) / 2 ^ 40)
    (ν := (74555413 : ℝ) / 250000000000000)
    (fun k ↦ by simp [oddCapSigma]) oddCapCenter_bound (by positivity) ?_ (by norm_num) ?_
    ?_ ?_ ?_ ?_ (by positivity) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_ ?_ b
  · intro v
    simp only [oddE4_coeff]
    simpa using hζ' v
  · simp only [oddE4_coeff, oddCapCenter]
    simpa using hΦ'
  · intro k
    have e : ((oddE4El k : ℤ) : ℝ) = (oddCapEl k : ℝ) := Int.cast_natCast _
    rw [e]
    exact oddCapEl_le k
  · intro k; have := (oddE4_inv k).1; positivity
  · intro k
    have h := (oddE4_inv k).2.1
    have h' : ((2 : ℝ) ^ 80) ≤ (oddE4Ei k : ℝ) * oddE4El k := by exact_mod_cast h
    rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul, ← pow_add]
    exact h'
  · intro k
    have h := (oddE4_inv k).2.2
    have h' : (oddE4Ei k : ℝ) ≤ 2188405194710 := by exact_mod_cast h
    exact div_le_div_of_nonneg_right h' (by positivity)
  · intro k
    have e : ((oddE4Eh k : ℤ) : ℝ) = (oddCapEh k : ℝ) := Int.cast_natCast _
    rw [e]
    exact oddCapEh_abs k
  · exact oddCaptureEigenvalue_ge
  · norm_num
  · intro b'
    have h := hcert' b'
    simp only [oddE4_coeff, oddCaptureEigenvalue_eq_numerator]
    simpa [Frozen.eps4Odd, oddK6Lam] using h

end NavierStokes.Nonuniqueness.Ball
