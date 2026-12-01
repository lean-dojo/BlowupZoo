/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualMagnitudeSums
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualMagnitudeSums -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData -- shake: keep

/-!
# The weighted columns of the upper family, source 5

The weighted absolute columns `resStageField residualData 5 a` of the data rows of source `5` (the
polar component of `Q`) for the 25 fields, computed during elaboration. `ResidualStages.Check5Part*`
check them field by field. Written by `Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- The weighted absolute columns of the data source `5`. -/
def stageLit5 : ℕ := nat_literal% (resStagePack residualData 5)

end NavierStokes.Nonuniqueness.Shifted.Upper
