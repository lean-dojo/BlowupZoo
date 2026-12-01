/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.MagnitudeSums
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.Tactic

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.EvenResidual.MagnitudeSums -- shake: keep

/-!
# The weighted absolute columns of the even data source 2

The weighted absolute columns `evStageCols 2 a` of the data rows of source `2` (the swirl entries)
for the 19 fields, computed during elaboration (`evStageLit2`), and their check against the stored
rows, field by field, with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

/-- The weighted absolute columns of the even data source `2`. -/
def evStageLit2 : ℕ := nat_literal% (evStagePack 2)

/-- For all nineteen fields, the source-2 literal reproduces the three weighted absolute-column sums
of the swirl source, with weights `1`, `2*m+1` and `(2*m+1)^2` in 150-column blocks. -/
theorem evStageLit2_check : ∀ a : Fin 19, evStageCheck evStageLit2 2 a = true := by
  cega [fast, batch := 19]

end NavierStokes.Nonuniqueness.EvenResidual
