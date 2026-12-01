/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualRowBudget
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.Tactic

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Determinant.ResidualRowBudget -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The budget numbers of the profile combinations

The numerators `resCL1Nat g` and `resCANat g` of the bounds of the `ℓ¹` errors and sizes of the
profile combinations `g < 14`, computed during elaboration, and their check with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The numerators `resCL1Nat g` (slots of `512` bits). -/
def resCL1Lit : ℕ := nat_literal% (packSlots 512 14 resCL1Nat)

/-- The numerators `resCANat g` (slots of `512` bits). -/
def resCALit : ℕ := nat_literal% (packSlots 512 14 resCANat)

/-- For each of the 14 profile combinations, both stored 512-bit budget slots recover their exact
error-mass and size numerators; this is an identity check before interpreting the budgets
analytically. -/
theorem resComboBudgetLit_check : ∀ g : Fin 14,
    (Nat.beq (slot 512 g resCL1Lit) (resCL1Nat g) && Nat.beq (slot 512 g resCALit) (resCANat g)) =
      true := by
  cega [fast, batch := 14]

end NavierStokes.Nonuniqueness.Determinant
