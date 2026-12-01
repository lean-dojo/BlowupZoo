/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualMagnitudeSums
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualMagnitudeSums -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData -- shake: keep

/-!
# The weighted columns of the lower family, source 6

The weighted absolute columns `resStageField residualData 6 a` of the data rows of source `6` (the
swirl component of `Q`) for the 25 fields, computed during elaboration. `ResidualStages.Check6Part*`
check them field by field. Written by `Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

/-- The weighted absolute columns of the data source `6`. -/
def stageLit6 : ℕ := nat_literal% (resStagePack residualData 6)

end NavierStokes.Nonuniqueness.Shifted.Lower
