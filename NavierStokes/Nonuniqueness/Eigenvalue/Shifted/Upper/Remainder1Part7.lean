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
# The remainder check of the upper family, component 1, rows 266 to 300

The kernel checks `remainderRowCheck` of the rows `266` to `300` of the component `1` of the
remainder of the tables `Q` of the upper family, shift `3/25`, guard exponents `72` and `8`. Written
by `Computation/Shifted/remainder-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- The rows `266` to `300` of the component `1` pass the remainder check. -/
theorem remainder1_check7 (j : Fin 35) :
    remainderRowCheck energyDataTable qRowAt convRowsAt convSumAt 3 25 72 8 1
      (266 + j) = true := by
  revert j
  cega [fast, batch := 35]

end NavierStokes.Nonuniqueness.Shifted.Upper
