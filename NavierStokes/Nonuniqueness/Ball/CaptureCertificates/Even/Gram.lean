/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E3
public import CAS.Numerics.CompactRows
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificateReduction
public import NavierStokes.Nonuniqueness.Ball.QGram.GramEnclosures
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public meta import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import CAS.Numerics.PackedLDL
public meta import CAS.Numerics.Binary64
public meta import NavierStokes.Nonuniqueness.Ball.EvenEigenvectorData
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramEnclosures

/-!
# The gram field of the even capture certificate

`evenCapture_gram_of_entries` proves the `gram` field from an entrywise bound of the Gram matrix
`H_ij = ∫⟪Qψ̄_i, Qψ̄_j⟫` against a stored centre, through the dense check `evenGram_check` of
`diag(g λ̃² - 19 h) - Ĥ` and `evenCapture_gram_of_center`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics NavierStokes.Nonuniqueness NavierStokes.SpectralProfile Matrix
open scoped RealInnerProductSpace

/-- The factor of the dense check. -/
def evenGramL : Binary64WordTree 19 :=
  hex_rows% 379 19 (include_str "../../Data/CaptureCertificates/even-gram-L.hex")

/-- The diagonal of the dense check. -/
def evenGramD : Binary64WordTree 1 :=
  hex_rows% 379 19 (include_str "../../Data/CaptureCertificates/even-gram-d.hex")

/-- Entry `(i, k)` of the factor `evenGramL` of the dense check, as a signed integer. -/
def evenGramLf (i k : Fin 19) : ℤ := signedSlot 379 k.val (evenGramL.getNat i.val)
/-- Entry `k` of the diagonal `evenGramD` of the dense check, as a natural number. -/
def evenGramDf (k : Fin 19) : ℕ := Int.toNat (signedSlot 379 k.val (evenGramD.getNat 0))

/-- The even Gram field matrix passes the dense LDLᵀ residual test at scale `2^376`
and shift zero. Its center is `evenGramCenterNum / 2^60`, with uniform error
`1152921504607846976/288230376151711744000000`,
and target bound is `139/25` times the square of `Lam / 2^108`; the matrix includes
the dimension times the uniform error on its diagonal. -/
theorem evenGram_check : ∀ _i : Fin 1, ldltCheck (gramFieldMatrix evenGramCenterNum evenK6Lam 60 108
    1152921504607846976 288230376151711744000000 139 25) evenGramLf evenGramDf 376 0 = true := by
  cega [fast]

/-- **The gram field from an enclosure of the Gram matrix at the stored centre.** -/
theorem evenCapture_gram_of_entries
    (hH : ∀ i j, |(∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪publishedCompensation.cartesianOperator x (evenApproximateEigenfunction i x),
        publishedCompensation.cartesianOperator x (evenApproximateEigenfunction j x)⟫) -
        (evenGramCenterNum i j : ℝ) / 2 ^ 60| ≤
          (1152921504607846976 : ℝ) / 288230376151711744000000)
    (c : Fin 19 → ℝ) :
    c ⬝ᵥ (ballProjectionGram evenApproximateEigenfunction evenCaptureEigenvalue *ᵥ c) ≤
      (Frozen.gram : ℝ) * ∑ j, c j ^ 2 := by
  refine evenCapture_gram_of_center hH (fun y ↦ ?_) c
  have h := gram_field_of_check (by norm_num) (by norm_num) (evenGram_check 0) y
  have hlam : ∀ j, evenCaptureEigenvalue j = ((evenK6Lam j : ℤ) : ℝ) / 2 ^ 108 := fun j ↦ by
    rw [evenCaptureEigenvalue_eq_numerator]; simp only [evenK6Lam]
  simp only [hlam]
  have hg : (Frozen.gram : ℝ) = (139 : ℕ) / (25 : ℕ) := by norm_num [Frozen.gram]
  rw [hg]
  push_cast at h ⊢
  linarith

/-- **The even capture certificate.** -/
instance : EvenCaptureCertificate :=
  ⟨evenCapture_k6, evenCapture_eps3, evenCapture_eps4,
    evenCapture_gram_of_entries (fun i j ↦ (evenGram_mem i j).trans_eq (by norm_num))⟩

end NavierStokes.Nonuniqueness.Ball
