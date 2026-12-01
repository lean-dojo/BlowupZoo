/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3
public import CAS.Numerics.CompactRows
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificateReduction
public import NavierStokes.Nonuniqueness.Ball.QGram.GramEnclosures
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public meta import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import CAS.Numerics.PackedLDL
public meta import CAS.Numerics.Binary64
public meta import NavierStokes.Nonuniqueness.Ball.OddEigenvectorData
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramEnclosures

/-!
# The gram field of the odd capture certificate

`oddCapture_gram_of_entries` proves the `gram` field from an entrywise bound of the Gram matrix
`H_ij = ∫⟪Qψ̄_i, Qψ̄_j⟫` against a stored centre, through the dense check `oddGram_check` of
`diag(g λ̃² - 25 h) - Ĥ` and `oddCapture_gram_of_center`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics NavierStokes.Nonuniqueness NavierStokes.SpectralProfile Matrix
open scoped RealInnerProductSpace

/-- The factor of the dense check. -/
def oddGramL : Binary64WordTree 25 :=
  hex_rows% 383 25 (include_str "../../Data/CaptureCertificates/odd-gram-L.hex")

/-- The diagonal of the dense check. -/
def oddGramD : Binary64WordTree 1 :=
  hex_rows% 383 25 (include_str "../../Data/CaptureCertificates/odd-gram-d.hex")

/-- Entry `(i, k)` of the factor `oddGramL` of the dense check, as a signed integer. -/
def oddGramLf (i k : Fin 25) : ℤ := signedSlot 383 k.val (oddGramL.getNat i.val)
/-- Entry `k` of the diagonal `oddGramD` of the dense check, as a natural number. -/
def oddGramDf (k : Fin 25) : ℕ := Int.toNat (signedSlot 383 k.val (oddGramD.getNat 0))

/-- The odd Gram field matrix passes the dense LDLᵀ residual test at scale `2^380`
and shift zero. Its center is `oddGramCenterNum / 2^60`, with uniform error
`288230376152711744/288230376151711744000000`,
and target bound is `301/50` times the square of `Lam / 2^108`; the matrix includes
the dimension times the uniform error on its diagonal. -/
theorem oddGram_check : ∀ _i : Fin 1, ldltCheck (gramFieldMatrix oddGramCenterNum oddK6Lam 60 108
    288230376152711744 288230376151711744000000 301 50) oddGramLf oddGramDf 380 0 = true := by
  cega [fast]

/-- **The gram field from an enclosure of the Gram matrix at the stored centre.** -/
theorem oddCapture_gram_of_entries
    (hH : ∀ i j, |(∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪publishedCompensation.cartesianOperator x (oddApproximateEigenfunction i x),
        publishedCompensation.cartesianOperator x (oddApproximateEigenfunction j x)⟫) -
        (oddGramCenterNum i j : ℝ) / 2 ^ 60| ≤
          (288230376152711744 : ℝ) / 288230376151711744000000)
    (c : Fin 25 → ℝ) :
    c ⬝ᵥ (ballProjectionGram oddApproximateEigenfunction oddCaptureEigenvalue *ᵥ c) ≤
      (Frozen.gramOdd : ℝ) * ∑ j, c j ^ 2 := by
  refine oddCapture_gram_of_center hH (fun y ↦ ?_) c
  have h := gram_field_of_check (by norm_num) (by norm_num) (oddGram_check 0) y
  have hlam : ∀ j, oddCaptureEigenvalue j = ((oddK6Lam j : ℤ) : ℝ) / 2 ^ 108 := fun j ↦ by
    rw [oddCaptureEigenvalue_eq_numerator]; simp only [oddK6Lam]
  simp only [hlam]
  have hg : (Frozen.gramOdd : ℝ) = (301 : ℕ) / (50 : ℕ) := by norm_num [Frozen.gramOdd]
  rw [hg]
  push_cast at h ⊢
  linarith

/-- **The odd capture certificate.** -/
instance : OddCaptureCertificate :=
  ⟨oddCapture_k6, oddCapture_eps3, oddCapture_eps4,
    oddCapture_gram_of_entries (fun i j ↦ (oddGram_mem i j).trans_eq (by norm_num))⟩

end NavierStokes.Nonuniqueness.Ball
