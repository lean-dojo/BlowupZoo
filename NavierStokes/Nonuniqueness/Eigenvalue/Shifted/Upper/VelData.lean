/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.VelData
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K0P0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K0P1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K0P2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K0P3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K0P4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K1P0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K1P1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K1P2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K1P3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K1P4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K2P0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K2P1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K2P2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K2P3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelBudget.K2P4

/-!
# The velocity data of the upper family

The sums of the data rows of the kernel `velKernel` (`velSums_eq`), the budgets of its velocity
series (`velBudget*_check`, from the checks of `VelBudget/K*P*`) and **`isVelData`**: the kernel
holds the velocity data of the stored fields of the family. Written by
`Computation/Shifted/vel-data-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics NavierStokes.Nonuniqueness.Determinant

/-- The stored sums of the data rows. -/
theorem velSums_eq : ∀ src < 3, velSums src = listRowSum (velRows energyDataTable src) := by
  decide +kernel

/-- The budgets of the component `0`. -/
theorem velBudget0_check : velBudgetOk (velColSum velKernel 0) 0 = true :=
  velBudgetOk_of_parts fun q hq ↦ by
    interval_cases q
    exacts [velBudget0_check_part0, velBudget0_check_part1, velBudget0_check_part2,
      velBudget0_check_part3, velBudget0_check_part4]

/-- The budgets of the component `1`. -/
theorem velBudget1_check : velBudgetOk (velColSum velKernel 1) 1 = true :=
  velBudgetOk_of_parts fun q hq ↦ by
    interval_cases q
    exacts [velBudget1_check_part0, velBudget1_check_part1, velBudget1_check_part2,
      velBudget1_check_part3, velBudget1_check_part4]

/-- The budgets of the component `2`. -/
theorem velBudget2_check : velBudgetOk (velColSum velKernel 2) 2 = true :=
  velBudgetOk_of_parts fun q hq ↦ by
    interval_cases q
    exacts [velBudget2_check_part0, velBudget2_check_part1, velBudget2_check_part2,
      velBudget2_check_part3, velBudget2_check_part4]

/-- **The kernel of the ball cross integrals holds the velocity data of the family.** -/
theorem isVelData : IsVelData velKernel family.fieldN :=
  isVelData_velKernelOf isDataTable velSums_eq fun k hk ↦ by
    interval_cases k
    exacts [velBudget0_check, velBudget1_check, velBudget2_check]

end NavierStokes.Nonuniqueness.Shifted.Upper
