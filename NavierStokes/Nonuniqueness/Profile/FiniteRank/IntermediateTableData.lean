/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The coefficients of the intermediate table

The coefficients of the intermediate tables of the 19 even fields on the grid `2^-30`, written by
`Computation/FiniteRankCertificates/generate-intermediate-table.py` (a rounded float fit of the
compensated eigenfunctions; any table is valid). For the component `k` the row `m` of
`intermediateTableRows k` holds the coefficient of `cos (2mβ) Θ_{k,l}(θ)` of the field `j` in the
signed slot `150 j + l` of width `25`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics

/-- The radial coefficients. -/
def intermediateTableRows0 : Binary64WordTree 301 :=
  hex_rows% 25 2850 (include_str "Data/intermediate-table-c0.hex")

/-- The polar coefficients. -/
def intermediateTableRows1 : Binary64WordTree 301 :=
  hex_rows% 25 2850 (include_str "Data/intermediate-table-c1.hex")

/-- The swirl coefficients. -/
def intermediateTableRows2 : Binary64WordTree 301 :=
  hex_rows% 25 2850 (include_str "Data/intermediate-table-c2.hex")

/-- The packed row `m` of the component `k`. -/
def intermediateTableRow (k : Fin 3) (m : ℕ) : ℕ :=
  cond (Nat.beq k.val 0) (intermediateTableRows0.getNat m) <|
  cond (Nat.beq k.val 1) (intermediateTableRows1.getNat m) (intermediateTableRows2.getNat m)

end NavierStokes.Nonuniqueness.FiniteRank
