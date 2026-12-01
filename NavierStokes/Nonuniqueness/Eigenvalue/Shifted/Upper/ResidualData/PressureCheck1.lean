/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.PressureRows
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.PressureRows -- shake: keep

/-!
# The pressure rows of the upper family, rows 100 to 199

Every stored pressure row in this range is `pressFast family`. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- The pressure rows `100` to `199` are the fast rows. -/
theorem pressureRow_check1 (j : Fin 100) :
    pressureRowAt (100 + j) = pressFast family (100 + j) := by
  revert j
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Shifted.Upper
