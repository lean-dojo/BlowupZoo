/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualBudgets.Field0Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualBudgets.Field0Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualBudgets.Field1Part0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualBudgets.Field1Part1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualRowBudgetStored

/-!
# The budgets of the field series of the lower family

The stored numerators of the budgets of the field series of the lower family, checked
(`ResidualBudgets.Field*`), as a `Shifted.ResidualBudgets family`. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics

/-- The budgets of the fields `0` to `12`. -/
theorem fieldBudget0_check : ∀ i : Fin 13, natAll 16 (fun p ↦
      Nat.beq (slot 256 (16 * i + p) sl1Lit0) (resSL1Nat residualStages (0 + i) p) &&
        Nat.beq (slot 256 (16 * i + p) xaLit0) (resXANat residualStages (0 + i) p)) = true := by
  intro i
  by_cases h0 : i.val < 7
  · exact fieldBudget0_check0 i (by omega) h0
  · exact fieldBudget0_check1 i (by omega) (by omega)

/-- The budgets of the fields `13` to `24`. -/
theorem fieldBudget1_check : ∀ i : Fin 12, natAll 16 (fun p ↦
      Nat.beq (slot 256 (16 * i + p) sl1Lit1) (resSL1Nat residualStages (13 + i) p) &&
        Nat.beq (slot 256 (16 * i + p) xaLit1) (resXANat residualStages (13 + i) p)) = true := by
  intro i
  by_cases h0 : i.val < 6
  · exact fieldBudget1_check0 i (by omega) h0
  · exact fieldBudget1_check1 i (by omega) (by omega)

/-- **The weighted columns of the family with the budgets of its field series.** -/
def residualBudgets : ResidualBudgets family :=
  { residualStages with
    sl1Lit0 := sl1Lit0
    sl1Lit1 := sl1Lit1
    xaLit0 := xaLit0
    xaLit1 := xaLit1
    fieldBudget_check0 := fieldBudget0_check
    fieldBudget_check1 := fieldBudget1_check }

end NavierStokes.Nonuniqueness.Shifted.Lower
