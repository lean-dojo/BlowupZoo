/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ConversionRows
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ConversionRows -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.EnergyData -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.QRows -- shake: keep

/-!
# The remainder check of the lower family, component 2, rows 190 to 227

The kernel checks `remainderRowCheck` of the rows `190` to `227` of the component `2` of the
remainder of the tables `Q` of the lower family, shift `21/200`, guard exponents `75` and `11`.
Written by `Computation/Shifted/remainder-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

/-- The rows `190` to `227` of the component `2` pass the remainder check. -/
theorem remainder2_check5 (j : Fin 38) :
    remainderRowCheck energyDataTable qRowAt convRowsAt convSumAt 21 200 75 11 2
      (190 + j) = true := by
  revert j
  cega [fast, batch := 38]

end NavierStokes.Nonuniqueness.Shifted.Lower
