/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualMagnitudeSums
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.ResidualData
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualMagnitudeSums -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.ResidualData -- shake: keep

/-!
# The weighted columns of the zero family, source 4

The weighted absolute columns `resStageField residualData 4 a` of the data rows of source `4` (the
radial component of `P`) for the 25 fields, computed during elaboration.
`ResidualStages.Check4Part*` check them field by field. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Zero

/-- The weighted absolute columns of the data source `4`. -/
def stageLit4 : ℕ := nat_literal% (resStagePack residualData 4)

end NavierStokes.Nonuniqueness.Shifted.Zero
