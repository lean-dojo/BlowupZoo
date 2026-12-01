/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.VelData
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.ResidualStages

/-!
# The velocity data of the stored odd fields

The weighted columns of order `0` of the stored odd fields pass the budgets of the velocity series
(`velBudget_check`), so the residual kernel of the route holds the velocity data of the stored
fields (**`isVelData`**).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Zero

open Determinant (residualKernel IsVelData velBudgetOk velBudgetOk_congr)

set_option linter.missingDocs true

/-- The budgets of the velocity series, from the weighted columns of order `0`. -/
theorem velBudget_check :
    ∀ k < 3, velBudgetOk (fun a l ↦ resStageS residualStages k 0 a l) k = true := by
  decide +kernel

/-- **The stored odd fields are velocity data of the residual kernel.** -/
theorem isVelData : IsVelData residualKernel family.fieldN :=
  isVelData_kernel residualData fun k hk ↦
    (velBudgetOk_congr (fun _ ha _ hl ↦ velColSum_kernel residualStages hk ha hl) k).trans
      (velBudget_check k hk)

end NavierStokes.Nonuniqueness.Shifted.Zero
