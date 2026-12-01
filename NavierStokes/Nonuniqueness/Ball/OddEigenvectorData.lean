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
# The odd eigenpair tables of `eig-besselbasis.mat`

The file `eig-besselbasis.mat` of this repository (written by
`Computation/BallEigenpairs/solve.py`, SHA-256
`057b877b26730a442eca7ac27d87112efae5a832ca2e3f57ad61e6e1c5d6f2b7`, recorded with the digests of the
word files in `Data/Eigenvectors/provenance.json`) holds the leading eigenpairs of the
finite-dimensional capture problem of Section 6.3 of Hou, Wang and Yang on the divergence-free ball
modes `besselBasis 32` of `B(0, 32)`: in the odd class 25 eigenvalues `eig_val_odd` with
eigenvectors `eig_vec_odd` over the 1260 functions `oddBasisFunction i (oddRoot i)`, the zero mode
`e_z` first, in the order of `oddMode`. The pencil is `A V = B V Λ` with `A k l = ⟨b_k, Q b_l⟩` and
`B` the energy Gram matrix of the basis functions (`η₂ = 1/200`), both integrals over `B(0, 32)` in
Euclidean volume divided by `4π`, normalized by `Vᵀ B V = I`, the eigenvalues in decreasing order.
The coordinates refer to `besselBasis 32`, so `(4π)^(-1/2) ∑ i, V i j • b_i` is the approximate
eigenfunction `ψ̄_j` (`oddApproximateEigenfunction`).

Every entry is stored as its numerator on the grid with `96` fractional bits in signed slots of
`104` bits (`packed_int_rows%`, from `Data/Eigenvectors/grid.json`), and the eigenvector words
also as words in rows (`binary64_word_rows%`); the kernel checks every eigenvector numerator
against the shift decoding of its word (`oddEigenvectorGrid_check`). Certificates compute with
the packed numerators. Apart from bounds on the stored numbers (`oddEigenvalues_ge`,
`oddEigenvalues_pos`, `oddEigenvalues_le`, `natAbs_oddEigenvectorNumerator_le`), nothing is
claimed about the eigenpairs.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics FloatLib.Numerics.Interval

/-! ### Words -/

/-- The pinned words of `eig_vec_odd` of `eig-besselbasis.mat`, one row of `25` words per mode. -/
def oddEigenvectorWords : Binary64WordTree 1260 :=
  binary64_word_rows% 25 (include_str "Data/Eigenvectors/eig_vec_odd.hex")

/-! ### Grid numerators -/

/-- The numerators of the odd eigenvalues on the grid with `96` fractional bits. -/
def oddEigenvalueGrid : Binary64WordTree 1 :=
  packed_int_rows% 104 25 (include_str "Data/Eigenvectors/grid.json") "eig_val_odd"

/-- The numerators of the odd eigenvectors on the grid with `96` fractional bits, one row of
`25` signed `104`-bit slots per mode. -/
def oddEigenvectorGrid : Binary64WordTree 1260 :=
  packed_int_rows% 104 25 (include_str "Data/Eigenvectors/grid.json") "eig_vec_odd"

/-! ### Exact values -/

/-- The grid numerator of the odd eigenvalue `j`. -/
def oddEigenvalueNumerator (j : Fin 25) : ℤ :=
  signedSlot 104 j (oddEigenvalueGrid.get 0)

/-- The grid numerator of coordinate `i` of the odd eigenvector `j`. -/
def oddEigenvectorNumerator (i : Fin 1260) (j : Fin 25) : ℤ :=
  signedSlot 104 j (oddEigenvectorGrid.get i)

/-- The odd eigenvalue `λ̄_j` of `eig-besselbasis.mat`. -/
def oddEigenvalues (j : Fin 25) : ℚ :=
  BinaryGrid.toRat 96 (oddEigenvalueNumerator j)

/-- Coordinate `i` of the odd eigenvector `j` of `eig-besselbasis.mat`, over `besselBasis 32`. -/
def oddEigenvectors (i : Fin 1260) (j : Fin 25) : ℚ :=
  BinaryGrid.toRat 96 (oddEigenvectorNumerator i j)

/-! ### Decoding -/

/-- The kernel decodes every odd eigenvector word and compares it with its numerator, and
bounds the numerators of the row by `2 ^ 95`. -/
theorem oddEigenvectorGrid_check (i : Fin 1260) :
    (gridRowCheck 104 96 (oddEigenvectorGrid.get i)
        (oddEigenvectorWords.get i) 25 &&
      signedGuardCheck 104 96 25 (oddEigenvectorGrid.get i)) = true := by
  revert i
  cega [batch := 64]

/-- The numerators of the odd eigenvectors are bounded by `2 ^ 95`, as packed products
with the eigenvectors require. -/
theorem natAbs_oddEigenvectorNumerator_le (i : Fin 1260) (j : Fin 25) :
    (oddEigenvectorNumerator i j).natAbs ≤ 2 ^ 95 := by
  rw [← slotBias_succ 95]
  exact natAbs_signedSlot_le_of_signedGuardCheck (by norm_num)
    (Bool.and_eq_true_iff.mp (oddEigenvectorGrid_check i)).2 j.isLt

/-! ### Eigenvalue bounds -/

/-- Every stored odd eigenvalue is at least `46 / 100`, the threshold of Section 6.3. -/
theorem oddEigenvalues_ge (j : Fin 25) : (46 / 100 : ℚ) ≤ oddEigenvalues j := by
  revert j
  decide +kernel

/-- Every stored odd eigenvalue is positive. -/
theorem oddEigenvalues_pos (j : Fin 25) : 0 < oddEigenvalues j :=
  lt_of_lt_of_le (by norm_num) (oddEigenvalues_ge j)

/-- Every stored odd eigenvalue is at most `42873 / 1000`. -/
theorem oddEigenvalues_le (j : Fin 25) :
    oddEigenvalues j ≤ (42873 / 1000 : ℚ) := by
  revert j
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
