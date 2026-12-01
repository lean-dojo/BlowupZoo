/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.RowBudgetStored
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.Tactic

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.EvenResidual.RowBudgetStored -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The row bounds of the even residual rows over `2^80`

The row bounds `evErrRowNat a k / 2^551` and the pressure row bounds `evErrYNat a k / 2^231`
rounded up to numerators over `2^80`, computed during elaboration, and their check with
`cega [fast]`.
-/

@[expose] public section

set_option exponentiation.threshold 2000

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The row bounds over `2^80`, rounded up, slot `3 a + k` of `128` bits. -/
def evErrRowLit : ℕ :=
  nat_literal% (packSlots 128 57 fun t ↦ (evErrRowNat (t / 3) (t % 3) + 2 ^ 471 - 1) / 2 ^ 471)

/-- The pressure row bounds over `2^80`, rounded up, slot `2 a + k` of `128` bits. -/
def evErrYLit : ℕ :=
  nat_literal% (packSlots 128 38 fun t ↦ (evErrYNat (t / 2) (t % 2) + 2 ^ 151 - 1) / 2 ^ 151)

/-- Each of the 57 field/component slots bounds its residual-row error numerator after
multiplication by `2^471`, converting the denominator `2^551` to the stored scale `2^-80`. -/
theorem evErrRowLit_check : ∀ t : Fin 57,
    Nat.ble (evErrRowNat (t / 3) (t % 3)) (slot 128 t evErrRowLit * 2 ^ 471) = true := by
  cega [fast, batch := 57]

/-- Each of the 38 field/pressure-component slots bounds its pressure-row error numerator after
multiplication by `2^151`, converting the denominator `2^231` to the stored scale `2^-80`. -/
theorem evErrYLit_check : ∀ t : Fin 38,
    Nat.ble (evErrYNat (t / 2) (t % 2)) (slot 128 t evErrYLit * 2 ^ 151) = true := by
  cega [fast, batch := 38]

end NavierStokes.Nonuniqueness.EvenResidual
