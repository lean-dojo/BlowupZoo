/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json
public import Mathlib.Data.Matrix.Basic

/-!
# Data of the amplification certificate of the frozen odd fields

Integer tables written by `Computation/Determinant/amplification-certificate.py`: the numerators
at `2^-40` of rational bounds `sLo ≤ √μ ≤ sHi` of the capture eigenvalues, the midpoints `Q` at
`2^-30` of the dual Gram matrix `κ_a κ_b ∫_{B(0,32)} ⟪Q ψ̄_a, Q ψ̄_b⟫`, and the product `B A` and
the `LDLᵀ` factor of the sandwich certificate `g B - B A B ⪰ 0`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Eigenvalue

/-- The table `Q` of the certificate data. -/
def ampQRows : Array (Array Int) :=
  json_data% (include_str "../Computation/Determinant/Data/amplification-certificate.json") "Q"

/-- The dual Gram midpoints at `2^-30`. -/
def ampQ (i j : Fin 25) : ℤ := (ampQRows.getD i.val #[]).getD j.val 0

/-- The table `BA` of the certificate data. -/
def ampBARows : Array (Array Int) :=
  json_data% (include_str "../Computation/Determinant/Data/amplification-certificate.json") "BAt"

/-- The product `B A` of the sandwich certificate. -/
def ampBA (i j : Fin 25) : ℤ := (ampBARows.getD i.val #[]).getD j.val 0

/-- The table `L` of the certificate data. -/
def ampLRows : Array (Array Int) :=
  json_data% (include_str "../Computation/Determinant/Data/amplification-certificate.json") "Lt"

/-- The `LDLᵀ` factor of the sandwich certificate. -/
def ampL (i j : Fin 25) : ℤ := (ampLRows.getD i.val #[]).getD j.val 0

/-- The weights `d` of the certificate data. -/
def ampDRow : Array Nat :=
  json_data% (include_str "../Computation/Determinant/Data/amplification-certificate.json") "dt"

/-- The diagonal of the `LDLᵀ` factor. -/
def ampD (i : Fin 25) : ℕ := ampDRow.getD i.val 0

/-- The lower square-root bounds of the certificate data. -/
def ampSLoRow : Array Nat :=
  json_data% (include_str "../Computation/Determinant/Data/amplification-certificate.json") "sLo"

/-- The numerator at `2^-40` of a lower bound of `√μ_j`. -/
def ampSLo (i : Fin 25) : ℕ := ampSLoRow.getD i.val 0

/-- The upper square-root bounds of the certificate data. -/
def ampSHiRow : Array Nat :=
  json_data% (include_str "../Computation/Determinant/Data/amplification-certificate.json") "sHi"

/-- The numerator at `2^-40` of an upper bound of `√μ_j`. -/
def ampSHi (i : Fin 25) : ℕ := ampSHiRow.getD i.val 0

end NavierStokes.Nonuniqueness.Eigenvalue
