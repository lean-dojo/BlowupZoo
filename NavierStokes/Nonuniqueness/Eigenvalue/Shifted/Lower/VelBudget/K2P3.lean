/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddBallVelTablesSpec
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The budgets of the velocity series of the lower family: component `2`, fields `15` to `19`

Checked in the kernel. Written by `Computation/Shifted/vel-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open NavierStokes.Nonuniqueness.Determinant

/-- The budgets of the component `2` for the fields `15` to `19`. -/
theorem velBudget2_check_part3 :
    ∀ j : Fin 5, velFieldOk (velColSum velKernel 2) 2 (5 * 3 + j) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
