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
# The budget numbers of the even field series, fields 10 to 14

The numerators `evSL1Nat a p` and `evXANat a p` of the bounds of the `ℓ¹` errors and sizes of
the even field series `p < 16` of the fields `10 ≤ a ≤ 14`, computed during elaboration, and
their check with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The numerators `evSL1Nat (10 + i) p` (slots `16 i + p` of `256` bits). -/
def evSL1Lit2 : ℕ :=
  nat_literal% (packSlots 256 80 fun t ↦ evSL1Nat (10 + t / 16) (t % 16))

/-- The numerators `evXANat (10 + i) p` (slots `16 i + p` of `256` bits). -/
def evXALit2 : ℕ :=
  nat_literal% (packSlots 256 80 fun t ↦ evXANat (10 + t / 16) (t % 16))

/-- For fields 10 through 14, both 256-bit literal tables reproduce the computed error and size
numerators for all sixteen series, at slot `16*i+p` within this field block. -/
theorem evFieldBudgetLit2_check : ∀ i : Fin 5, natAll 16 (fun p ↦
    Nat.beq (slot 256 (16 * i + p) evSL1Lit2) (evSL1Nat (10 + i) p) &&
      Nat.beq (slot 256 (16 * i + p) evXALit2) (evXANat (10 + i) p)) = true := by
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.EvenResidual
