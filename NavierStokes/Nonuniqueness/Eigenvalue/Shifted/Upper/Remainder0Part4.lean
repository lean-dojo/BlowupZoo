/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ConversionRows
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ConversionRows -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.EnergyData -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.QRows -- shake: keep

/-!
# The remainder check of the upper family, component 0, rows 152 to 189

The kernel checks `remainderRowCheck` of the rows `152` to `189` of the component `0` of the
remainder of the tables `Q` of the upper family, shift `3/25`, guard exponents `72` and `8`. Written
by `Computation/Shifted/remainder-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- The rows `152` to `189` of the component `0` pass the remainder check. -/
theorem remainder0_check4 (j : Fin 38) :
    remainderRowCheck energyDataTable qRowAt convRowsAt convSumAt 3 25 72 8 0
      (152 + j) = true := by
  revert j
  cega [fast, batch := 38]

end NavierStokes.Nonuniqueness.Shifted.Upper
