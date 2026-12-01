/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.RowBudget
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.Tactic

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.EvenResidual.RowBudget -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The budget numbers of the even field series, fields 15 to 18

The numerators `evSL1Nat a p` and `evXANat a p` of the bounds of the `ℓ¹` errors and sizes of
the even field series `p < 16` of the fields `15 ≤ a ≤ 18`, computed during elaboration, and
their check with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The numerators `evSL1Nat (15 + i) p` (slots `16 i + p` of `256` bits). -/
def evSL1Lit3 : ℕ :=
  nat_literal% (packSlots 256 64 fun t ↦ evSL1Nat (15 + t / 16) (t % 16))

/-- The numerators `evXANat (15 + i) p` (slots `16 i + p` of `256` bits). -/
def evXALit3 : ℕ :=
  nat_literal% (packSlots 256 64 fun t ↦ evXANat (15 + t / 16) (t % 16))

/-- For fields 15 through 18, both 256-bit literal tables reproduce the computed error and size
numerators for all sixteen series, at slot `16*i+p` within this field block. -/
theorem evFieldBudgetLit3_check : ∀ i : Fin 4, natAll 16 (fun p ↦
    Nat.beq (slot 256 (16 * i + p) evSL1Lit3) (evSL1Nat (15 + i) p) &&
      Nat.beq (slot 256 (16 * i + p) evXALit3) (evXANat (15 + i) p)) = true := by
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.EvenResidual
