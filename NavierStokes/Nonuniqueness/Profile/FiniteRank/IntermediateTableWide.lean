/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The coefficients of the intermediate table in wide slots

The rows of `IntermediateTableData` read from the same files into signed slots of width `135`
(biased by `2^134`), the layout of the row combinations of `IntermediateBallNodes`; they agree with
the rows of width `25` spread to width `135` (`wideRowsSpec`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics

/-- The radial coefficients in slots of width `135`. -/
def intermediateWideRows0 : Binary64WordTree 301 :=
  hex_rows% 135 2850 (include_str "Data/intermediate-table-c0.hex")

/-- The polar coefficients in slots of width `135`. -/
def intermediateWideRows1 : Binary64WordTree 301 :=
  hex_rows% 135 2850 (include_str "Data/intermediate-table-c1.hex")

/-- The swirl coefficients in slots of width `135`. -/
def intermediateWideRows2 : Binary64WordTree 301 :=
  hex_rows% 135 2850 (include_str "Data/intermediate-table-c2.hex")

/-- The wide packed row `m` of the component `k`. -/
def intermediateWideRow (k : Fin 3) (m : ℕ) : ℕ :=
  cond (Nat.beq k.val 0) (intermediateWideRows0.getNat m) <|
  cond (Nat.beq k.val 1) (intermediateWideRows1.getNat m) (intermediateWideRows2.getNat m)

end NavierStokes.Nonuniqueness.FiniteRank
