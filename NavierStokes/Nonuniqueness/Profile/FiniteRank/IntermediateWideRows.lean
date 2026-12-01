/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallSound

/-!
# The wide coefficient rows of the intermediate table

The stored rows `intermediateWideRow k m` (slots of width `135`) are the rows
`intermediateTableRow k m` spread to the width `135` and biased by `2^134` (`spreadTableRow k m`),
for the three components and all `m ≤ 300`: one kernel comparison per component
(`wideRows_check`), hence `wideRowsSpec`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- All 301 stored widened rows equal the coefficient-preserving spread of the intermediate table in
each component. -/
theorem wideRows_check (k : Fin 3) :
    (List.range 301).all (fun m ↦ Nat.beq (intermediateWideRow k m) (spreadTableRow k m)) =
      true := by
  fin_cases k <;> decide +kernel

/-- The stored intermediate wide rows agree with their spread-table specification for every
component and active radial row. -/
theorem wideRowsSpec : WideRowsSpec := fun k m hm ↦
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp (wideRows_check k) m (List.mem_range.mpr hm))

end NavierStokes.Nonuniqueness.FiniteRank
