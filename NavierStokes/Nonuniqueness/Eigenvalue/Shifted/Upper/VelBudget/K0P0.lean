/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddBallVelTablesSpec
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The budgets of the velocity series of the upper family: component `0`, fields `0` to `4`

Checked in the kernel. Written by `Computation/Shifted/vel-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open NavierStokes.Nonuniqueness.Determinant

/-- The budgets of the component `0` for the fields `0` to `4`. -/
theorem velBudget0_check_part0 :
    ∀ j : Fin 5, velFieldOk (velColSum velKernel 0) 0 (5 * 0 + j) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
