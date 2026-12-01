/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddFields
public import CAS.Numerics.SandwichCheck

/-!
# Dyadic data of the determinant certificates

The certificates of the determinant route read every midpoint matrix as integer numerators at
one dyadic scale `2 ^ (-s)`, `dyadicMatrix X s`, and every enclosure radius as a numerator at
the same scale. The upper bounds of the quadratic forms are then dyadic as well: the energy Gram
bound `E₀ + m εE 1` has the numerators `shiftDiagNumerator E (m eE)`. `cert_tG_of_sandwichCheck`
turns a passing `sandwichCheck` of these numerators into the certificate hypothesis of
`tG_le_odd`.
-/

@[expose] public noncomputable section

open Finset
open scoped Matrix

namespace NavierStokes.Nonuniqueness.Determinant

variable {m : ℕ}

/-- The real matrix of integer numerators at the scale `2 ^ (-s)`. -/
def dyadicMatrix (X : Fin m → Fin m → ℤ) (s : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (X i j : ℝ) / 2 ^ s

/-- Numerators shifted by `r` on the diagonal. -/
def shiftDiagNumerator (X : Fin m → Fin m → ℤ) (r : ℤ) (i j : Fin m) : ℤ :=
  X i j + if i = j then r else 0

/-- Adding `m*r` to each integer diagonal entry becomes the scalar diagonal shift `m*r/2^s` after
dyadic decoding, including an empty matrix. -/
theorem dyadicMatrix_shiftDiagNumerator (X : Fin m → Fin m → ℤ) (r : ℤ) (s : ℕ) :
    dyadicMatrix (shiftDiagNumerator X ((m : ℤ) * r)) s =
      dyadicMatrix X s + ((m : ℝ) * ((r : ℝ) / 2 ^ s)) • 1 := by
  ext i j
  simp only [dyadicMatrix, shiftDiagNumerator, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- Symmetric integer numerators give a symmetric real matrix at any dyadic scale. -/
theorem isSymm_dyadicMatrix {X : Fin m → Fin m → ℤ} (h : ∀ i j, X i j = X j i) (s : ℕ) :
    (dyadicMatrix X s).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [dyadicMatrix, h i j]

/-- **Amplification certificate.** A passing `sandwichCheck` for `B = E + m eE 1` and
`A = Q + m eQ 1` at the scale `2 ^ (-s)` gives the certificate hypothesis of `tG_le_odd` with
`g = g' / 2 ^ γ`. -/
theorem cert_tG_of_sandwichCheck {E Q BA Lf : Fin m → Fin m → ℤ} {d : Fin m → ℕ} {eE eQ g' : ℤ}
    {s γ : ℕ} {τ : ℚ}
    (h : CAS.Numerics.sandwichCheck (shiftDiagNumerator Q ((m : ℤ) * eQ))
      (shiftDiagNumerator E ((m : ℤ) * eE)) BA Lf d g' s s γ τ = true) (v : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, (((g' : ℝ) / 2 ^ γ) *
      (dyadicMatrix E s + ((m : ℝ) * ((eE : ℝ) / 2 ^ s)) • 1) i j -
      ((dyadicMatrix E s + ((m : ℝ) * ((eE : ℝ) / 2 ^ s)) • 1) *
        (dyadicMatrix Q s + ((m : ℝ) * ((eQ : ℝ) / 2 ^ s)) • 1) *
        (dyadicMatrix E s + ((m : ℝ) * ((eE : ℝ) / 2 ^ s)) • 1)) i j) * v i * v j := by
  have hc := CAS.Numerics.quadForm_sandwich_nonneg_of_sandwichCheck h v
  rw [← dyadicMatrix_shiftDiagNumerator, ← dyadicMatrix_shiftDiagNumerator]
  exact hc

end NavierStokes.Nonuniqueness.Determinant
