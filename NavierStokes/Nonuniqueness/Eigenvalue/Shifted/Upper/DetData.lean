/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.Json
public import Mathlib.Data.Matrix.Basic

/-!
# Data of the determinant certificate of the upper family

Integer tables written by `Computation/Determinant/det-neg-certificate.py`: the numerators `X₀` at
`2^-40` of the matrix `-(1 + Λ⁰)`, `Λ⁰ = 4 κ κ Lc` with the centres `Lc` of the ball cross integrals
of the frozen fields of the family, and the factors `L`, `U` and the product `P` of the
determinant check `detSignCheck`. Written by `Computation/Shifted/det-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- The table `X0` of the certificate data. -/
def detX0Rows : Array (Array Int) :=
  json_data% (include_str "../../../Computation/Shifted/Data/Upper/det-certificate.json") "X0"

/-- The numerators at `2^-40` of `-(1 + Λ⁰)`. -/
def detX0 (i j : Fin 25) : ℤ := (detX0Rows.getD i.val #[]).getD j.val 0

/-- The table `L` of the certificate data. -/
def detLRows : Array (Array Int) :=
  json_data% (include_str "../../../Computation/Shifted/Data/Upper/det-certificate.json") "L"

/-- The lower factor of the determinant check. -/
def detL (i j : Fin 25) : ℤ := (detLRows.getD i.val #[]).getD j.val 0

/-- The table `U` of the certificate data. -/
def detURows : Array (Array Int) :=
  json_data% (include_str "../../../Computation/Shifted/Data/Upper/det-certificate.json") "U"

/-- The upper factor of the determinant check. -/
def detU (i j : Fin 25) : ℤ := (detURows.getD i.val #[]).getD j.val 0

/-- The table `P` of the certificate data. -/
def detPRows : Array (Array Int) :=
  json_data% (include_str "../../../Computation/Shifted/Data/Upper/det-certificate.json") "P"

/-- The product of the factors of the determinant check. -/
def detP (i j : Fin 25) : ℤ := (detPRows.getD i.val #[]).getD j.val 0

end NavierStokes.Nonuniqueness.Shifted.Upper
