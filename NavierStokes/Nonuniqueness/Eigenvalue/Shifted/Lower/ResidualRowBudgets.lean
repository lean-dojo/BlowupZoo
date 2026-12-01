/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualBudgets
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualRowBudgetNumbers
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.Tactic

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualBudgets -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualRowBudgetStored -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The row bounds of the lower family

The bounds of the residual rows and of the reduced pressure rows of the lower family over `2^80`,
rounded up and checked against their numerators, as a `Shifted.ResidualRowBudgets family`. Written
by `Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics

set_option exponentiation.threshold 2000

/-- The row bounds over `2^80`, rounded up, slot `3 a + k` of `128` bits. -/
def errRowLit : ℕ := nat_literal% (packSlots 128 75 fun t ↦
  (resErrRowNat residualBudgets (t / 3) (t % 3) + 2 ^ 472 - 1) / 2 ^ 472)

/-- The pressure row bounds over `2^80`, rounded up, slot `2 a + k` of `128` bits. -/
def errYLit : ℕ := nat_literal% (packSlots 128 50 fun t ↦
  (resErrYNat residualBudgets (t / 2) (t % 2) + 2 ^ 152 - 1) / 2 ^ 152)

/-- The row bounds bound their numerators. -/
theorem errRowLit_check : ∀ t : Fin 75,
    Nat.ble (resErrRowNat residualBudgets (t / 3) (t % 3)) (slot 128 t errRowLit * 2 ^ 472) =
      true := by
  cega [fast, batch := 75]

/-- The pressure row bounds bound their numerators. -/
theorem errYLit_check : ∀ t : Fin 50,
    Nat.ble (resErrYNat residualBudgets (t / 2) (t % 2)) (slot 128 t errYLit * 2 ^ 152) =
      true := by
  cega [fast, batch := 50]

/-- **The budgets of the family with the bounds of its residual and pressure rows.** -/
def residualRowBudgets : ResidualRowBudgets family :=
  { residualBudgets with
    errRowLit := errRowLit
    errYLit := errYLit
    errRowLit_check := errRowLit_check
    errYLit_check := errYLit_check }

end NavierStokes.Nonuniqueness.Shifted.Lower
