/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.Binary64Grid
public import CAS.Numerics.PackedJson
public import CAS.Numerics.PackedLinearAlgebra
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The even eigenpair tables of `eig-besselbasis.mat`

The file `eig-besselbasis.mat` of this repository (written by
`Computation/BallEigenpairs/solve.py`, SHA-256
`057b877b26730a442eca7ac27d87112efae5a832ca2e3f57ad61e6e1c5d6f2b7`, recorded with the digests of the
word files in `Data/Eigenvectors/provenance.json`) holds the leading eigenpairs of the
finite-dimensional capture problem of Section 6.3 of Hou, Wang and Yang on the divergence-free ball
modes `besselBasis 32` of `B(0, 32)`: in the even class 19 eigenvalues `eig_val_even` with
eigenvectors `eig_vec_even` over the 1257 functions `evenBasisFunction i (evenRoot i)`, in the order
of `evenMode`. The pencil is `A V = B V Λ` with `A k l = ⟨b_k, Q b_l⟩` and `B` the energy Gram
matrix of the basis functions (`η₂ = 1/200`), both integrals over `B(0, 32)` in Euclidean volume
divided by `4π`, normalized by `Vᵀ B V = I`, the eigenvalues in decreasing order. The coordinates
refer to `besselBasis 32`, so `(4π)^(-1/2) ∑ i, V i j • b_i` is the approximate eigenfunction `ψ̄_j`
(`evenApproximateEigenfunction`).

Every entry is stored as its numerator on the grid with `96` fractional bits in signed slots of
`104` bits (`packed_int_rows%`, from `Data/Eigenvectors/grid.json`), and the eigenvector words
also as words in rows (`binary64_word_rows%`); the kernel checks every eigenvector numerator
against the shift decoding of its word (`evenEigenvectorGrid_check`). Certificates compute with
the packed numerators. Apart from bounds on the stored numbers (`evenEigenvalues_ge`,
`evenEigenvalues_pos`, `evenEigenvalues_le`, `natAbs_evenEigenvectorNumerator_le`), nothing is
claimed about the eigenpairs.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics FloatLib.Numerics.Interval

/-! ### Words -/

/-- The pinned words of `eig_vec_even` of `eig-besselbasis.mat`, one row of `19` words per mode. -/
def evenEigenvectorWords : Binary64WordTree 1257 :=
  binary64_word_rows% 19 (include_str "Data/Eigenvectors/eig_vec_even.hex")

/-! ### Grid numerators -/

/-- The numerators of the even eigenvalues on the grid with `96` fractional bits. -/
def evenEigenvalueGrid : Binary64WordTree 1 :=
  packed_int_rows% 104 19 (include_str "Data/Eigenvectors/grid.json") "eig_val_even"

/-- The numerators of the even eigenvectors on the grid with `96` fractional bits, one row of
`19` signed `104`-bit slots per mode. -/
def evenEigenvectorGrid : Binary64WordTree 1257 :=
  packed_int_rows% 104 19 (include_str "Data/Eigenvectors/grid.json") "eig_vec_even"

/-! ### Exact values -/

/-- The grid numerator of the even eigenvalue `j`. -/
def evenEigenvalueNumerator (j : Fin 19) : ℤ :=
  signedSlot 104 j (evenEigenvalueGrid.get 0)

/-- The grid numerator of coordinate `i` of the even eigenvector `j`. -/
def evenEigenvectorNumerator (i : Fin 1257) (j : Fin 19) : ℤ :=
  signedSlot 104 j (evenEigenvectorGrid.get i)

/-- The even eigenvalue `λ̄_j` of `eig-besselbasis.mat`. -/
def evenEigenvalues (j : Fin 19) : ℚ :=
  BinaryGrid.toRat 96 (evenEigenvalueNumerator j)

/-- Coordinate `i` of the even eigenvector `j` of `eig-besselbasis.mat`, over `besselBasis 32`. -/
def evenEigenvectors (i : Fin 1257) (j : Fin 19) : ℚ :=
  BinaryGrid.toRat 96 (evenEigenvectorNumerator i j)

/-! ### Decoding -/

/-- The kernel decodes every even eigenvector word and compares it with its numerator, and
bounds the numerators of the row by `2 ^ 99`. -/
theorem evenEigenvectorGrid_check (i : Fin 1257) :
    (gridRowCheck 104 96 (evenEigenvectorGrid.get i)
        (evenEigenvectorWords.get i) 19 &&
      signedGuardCheck 104 100 19 (evenEigenvectorGrid.get i)) = true := by
  revert i
  cega [batch := 64]

/-- The numerators of the even eigenvectors are bounded by `2 ^ 99`, as packed products
with the eigenvectors require. -/
theorem natAbs_evenEigenvectorNumerator_le (i : Fin 1257) (j : Fin 19) :
    (evenEigenvectorNumerator i j).natAbs ≤ 2 ^ 99 := by
  rw [← slotBias_succ 99]
  exact natAbs_signedSlot_le_of_signedGuardCheck (by norm_num)
    (Bool.and_eq_true_iff.mp (evenEigenvectorGrid_check i)).2 j.isLt

/-! ### Eigenvalue bounds -/

/-- Every stored even eigenvalue is at least `44 / 100`. The smallest is `0.44863...`, below the
threshold `46 / 100` of Section 6.3. -/
theorem evenEigenvalues_ge (j : Fin 19) : (44 / 100 : ℚ) ≤ evenEigenvalues j := by
  revert j
  decide +kernel

/-- Every stored even eigenvalue is positive. -/
theorem evenEigenvalues_pos (j : Fin 19) : 0 < evenEigenvalues j :=
  lt_of_lt_of_le (by norm_num) (evenEigenvalues_ge j)

/-- Every stored even eigenvalue is at most `1466 / 125`. -/
theorem evenEigenvalues_le (j : Fin 19) :
    evenEigenvalues j ≤ (1466 / 125 : ℚ) := by
  revert j
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
