/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.Json
public import Mathlib.Data.Matrix.Basic

/-!
# Data of the residual certificate of the upper family

Integer tables written by `Computation/Shifted/residual-certificate.py`: the midpoints `A` at
`2^-60` of the weighted residual Gram `16 κ_a κ_b 22³ gramCenter a b / 2^80` of the stored fields
less their tables, and the product `R Q` and the `LDLᵀ` factor of the sandwich certificate
`g R - R Q R ⪰ 0` of the split matrix `R`. Written by
`Computation/Shifted/residual-bound-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- The table `A` of the certificate data. -/
def resARows : Array (Array Int) :=
  json_data% (include_str "../../../Computation/Shifted/Data/Upper/residual-certificate.json") "A"

/-- The midpoints at `2^-60` of the weighted residual Gram of the fields less their tables. -/
def resA (i j : Fin 25) : ℤ := (resARows.getD i.val #[]).getD j.val 0

/-- The table `RQ` of the certificate data. -/
def resRQRows : Array (Array Int) :=
  json_data% (include_str "../../../Computation/Shifted/Data/Upper/residual-certificate.json") "RQ"

/-- The product `R Q` of the sandwich certificate. -/
def resRQ (i j : Fin 25) : ℤ := (resRQRows.getD i.val #[]).getD j.val 0

/-- The table `L` of the certificate data. -/
def resLRows : Array (Array Int) :=
  json_data% (include_str "../../../Computation/Shifted/Data/Upper/residual-certificate.json") "L"

/-- The `LDLᵀ` factor of the sandwich certificate. -/
def resL (i j : Fin 25) : ℤ := (resLRows.getD i.val #[]).getD j.val 0

/-- The table `d` of the certificate data. -/
def resDRow : Array Nat :=
  json_data% (include_str "../../../Computation/Shifted/Data/Upper/residual-certificate.json") "d"

/-- The diagonal of the `LDLᵀ` factor. -/
def resD (i : Fin 25) : ℕ := resDRow.getD i.val 0

end NavierStokes.Nonuniqueness.Shifted.Upper
