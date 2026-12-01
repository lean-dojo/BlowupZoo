/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4Check
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4GE0
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4GE1
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4G10
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4G11
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4G20
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4G21
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4G30
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4G31
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificateReduction

/-!
# The ε₄ field of the even capture certificate

`evenCapture_eps4` is the `eps4` field of `EvenCaptureCertificate`, from the dense check
`evenE4_check` of the residual certificate at the center, its Gram rows and the energy
weights `evenCapEl_le`, `evenCapEh_abs`, through `evenCapture_eps4_of_center`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Lemma 2: the constant `ε₄`, in Loewner form.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Analysis.Matrix NavierStokes.Nonuniqueness Matrix

/-- Dividing the even capture coefficient by its mode scale gives exactly
`(Cnum l j * 2^(p_l)) / 2^(96+3)` in `ℝ`, for all 1257 modes and 19 columns.
The mode scale itself uses an integer exponent difference, not natural subtraction. -/
theorem evenE4_coeff (l : Fin 1257) (j : Fin 19) :
    evenEigenvectorMatrix l j / evenCapSigma l =
      ((evenK6Cnum l j * 2 ^ evenCapP l : ℤ) : ℝ) / 2 ^ (96 + 3) := by
  rw [show ((2 : ℝ) ^ (96 + 3)) = 2 ^ 96 * 2 ^ 3 from pow_add _ _ _]
  simp only [evenEigenvectorMatrix, Matrix.of_apply, evenEigenvectors,
    cast_binaryGridToRat_ninetySix, evenCapSigma, evenK6Cnum]
  push_cast
  field_simp

/-- All 1257 by 19 even scaled coefficient numerators `Cnum * 2^p` have absolute value
at most `2^116`. The bound concerns integers before division by the coefficient scale. -/
theorem evenE4_Ct_le (k : Fin 1257) (j : Fin 19) :
    (evenK6Cnum k j * 2 ^ evenCapP k).natAbs ≤ 2 ^ 116 := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  have h1 := natAbs_evenEigenvectorNumerator_le k j
  have h2 := evenK6Pexp_le k
  calc _ ≤ 2 ^ 99 * 2 ^ 17 :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by norm_num) h2)
    _ = 2 ^ 116 := by norm_num

/-- Every signed 106-bit slot of the 19 even product columns, at rows below 1257, has
absolute value at most `slotBias 30`. This is the decoded integer consequence
of the product-column guard. -/
theorem evenE4_Vt_le (k : Fin 1257) (j : Fin 19) :
    (signedSlot 106 k.val (evenK6V.getNat j.val)).natAbs ≤ slotBias 30 :=
  natAbs_signedSlot_le_of_signedGuardCheck (by decide) (evenK6V_guard j) k.isLt

set_option exponentiation.threshold 4096 in
/-- **The ε₄ field of the even capture certificate.** -/
theorem evenCapture_eps4 (b : Fin 19 → ℝ) :
    ∑ k, (∑ j, ballResidualMatrix evenRoot evenTrialFunction evenCaptureCoefficients
        evenCaptureEigenvalue k j * (b j / evenCaptureEigenvalue j)) ^ 2 /
        ballEnergyWeight evenRoot evenTrialFunction k ≤
      (Frozen.eps4Even : ℝ) ^ 2 * ∑ k, ballEnergyWeight evenRoot evenTrialFunction k *
        (evenCaptureCoefficients *ᵥ b) k ^ 2 := by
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
  have hcert' := residual_cert_of_check (fun (k : Fin 1257) (j : Fin 19) ↦
      signedSlot 106 k.val (evenK6V.getNat j.val)) (fun k j ↦ evenK6Cnum k j * 2 ^ evenCapP k)
    evenK6Lam evenE4Eh evenE4El evenE4Ei (tV := 24) (cg := 96 + 3) (c := 108) (se := 40)
    (sl := 40) (si := 40) (by decide) (εn := 3) (εd := 200) (θn := 1)
    (θd := 2) (νn := 417863167) (νd := 1000000000000000) (by decide) (by decide) (by decide)
    (fun j ↦ mul_pos (evenEigenvalueNumerator_pos j) (by norm_num))
    (signedSlot_eq_gram_of_rows _ _ (fun k i ↦ by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (evenE4_bounds k).1 (evenE4_Ct_le k i))
      evenE4_Ct_le (w := 287) (by norm_num) (fun j ↦ by
    rcases Nat.lt_or_ge j.val 10 with h0 | h0
    · exact evenE4GERows_eq_0 j (Nat.zero_le _) h0
    exact evenE4GERows_eq_1 j h0 j.isLt))
    (residualGram_eq _
      (signedSlot_eq_gram_of_rows _ _ (fun k i ↦ by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul (evenE4_bounds k).2.1 (evenE4_Vt_le k i))
        evenE4_Vt_le (w := 113) (by simp only [slotBias_eq]; norm_num)
        (fun j ↦ by
    rcases Nat.lt_or_ge j.val 10 with h0 | h0
    · exact evenE4G1Rows_eq_0 j (Nat.zero_le _) h0
    exact evenE4G1Rows_eq_1 j h0 j.isLt))
      (signedSlot_eq_gram_of_rows _ _ (fun k i ↦ by
          rw [Int.natAbs_mul, Int.natAbs_mul]
          exact Nat.mul_le_mul (Nat.mul_le_mul (evenE4_bounds k).2.1 (evenE4_bounds k).2.2)
            (evenE4_Vt_le k i))
        evenE4_Ct_le (w := 242) (by simp only [slotBias_eq]; norm_num)
        (fun j ↦ by
    rcases Nat.lt_or_ge j.val 10 with h0 | h0
    · exact evenE4G2Rows_eq_0 j (Nat.zero_le _) h0
    exact evenE4G2Rows_eq_1 j h0 j.isLt))
      (signedSlot_eq_gram_of_rows _ _ (fun k i ↦ by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
          exact Nat.mul_le_mul (Nat.mul_le_mul (evenE4_bounds k).2.1
            (Nat.pow_le_pow_left (evenE4_bounds k).2.2 2)) (evenE4_Ct_le k i))
        evenE4_Ct_le (w := 371) (by norm_num) (fun j ↦ by
    rcases Nat.lt_or_ge j.val 10 with h0 | h0
    · exact evenE4G3Rows_eq_0 j (Nat.zero_le _) h0
    exact evenE4G3Rows_eq_1 j h0 j.isLt)))
    (evenE4_check 0)
  refine evenCapture_eps4_of_center (σ := evenCapSigma) (a := evenCapCenter)
    (elo := fun k ↦ (evenE4El k : ℝ) / 2 ^ 40) (einv := fun k ↦ (evenE4Ei k : ℝ) / 2 ^ 40)
    (ehat := fun k ↦ (evenE4Eh k : ℝ) / 2 ^ 40)
    (V := fun k j ↦ (signedSlot 106 k.val (evenK6V.getNat j.val) : ℝ) / 2 ^ 24)
    (θ := (1 : ℝ) / 2) (ζ := (4468135 : ℝ) / 1000000) (Φ := 9211730989 / 1000000000000000)
    (εe := 1969372928455 / 2 ^ 60) (μlo := 44 / 100) (emax := (2198616419410 : ℝ) / 2 ^ 40)
    (ν := (417863167 : ℝ) / 1000000000000000)
    (fun k ↦ by simp [evenCapSigma]) evenCapCenter_bound (by positivity) ?_ (by norm_num) ?_
    ?_ ?_ ?_ ?_ (by positivity) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_ ?_ b
  · intro v
    simp only [evenE4_coeff]
    simpa using hζ' v
  · simp only [evenE4_coeff, evenCapCenter]
    simpa using hΦ'
  · intro k
    have e : ((evenE4El k : ℤ) : ℝ) = (evenCapEl k : ℝ) := Int.cast_natCast _
    rw [e]
    exact evenCapEl_le k
  · intro k; have := (evenE4_inv k).1; positivity
  · intro k
    have h := (evenE4_inv k).2.1
    have h' : ((2 : ℝ) ^ 80) ≤ (evenE4Ei k : ℝ) * evenE4El k := by exact_mod_cast h
    rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul, ← pow_add]
    exact h'
  · intro k
    have h := (evenE4_inv k).2.2
    have h' : (evenE4Ei k : ℝ) ≤ 2198616419410 := by exact_mod_cast h
    exact div_le_div_of_nonneg_right h' (by positivity)
  · intro k
    have e : ((evenE4Eh k : ℤ) : ℝ) = (evenCapEh k : ℝ) := Int.cast_natCast _
    rw [e]
    exact evenCapEh_abs k
  · exact evenCaptureEigenvalue_ge
  · norm_num
  · intro b'
    have h := hcert' b'
    simp only [evenE4_coeff, evenCaptureEigenvalue_eq_numerator]
    simpa [Frozen.eps4Even, evenK6Lam] using h

end NavierStokes.Nonuniqueness.Ball
