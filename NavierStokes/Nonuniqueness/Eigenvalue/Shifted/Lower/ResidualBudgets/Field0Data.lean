/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualRowBudget
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualStages
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualRowBudget -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualStages -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The budgets of the field series of the lower family, fields 0 to 12

The numerators `resSL1Nat` and `resXANat` of the bounds of the `ℓ¹` errors and sizes of the field
series `p < 16` of the fields `0 ≤ a < 13`, computed during elaboration.
`ResidualBudgets.Field0Part*` check them. Written by `Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics

/-- The numerators `resSL1Nat residualStages (0 + i) p`, slot `16 i + p` of `256` bits. -/
def sl1Lit0 : ℕ :=
  nat_literal% (packSlots 256 208 fun t ↦
    resSL1Nat residualStages (0 + t / 16) (t % 16))

/-- The numerators `resXANat residualStages (0 + i) p`, slot `16 i + p` of `256` bits. -/
def xaLit0 : ℕ :=
  nat_literal% (packSlots 256 208 fun t ↦
    resXANat residualStages (0 + t / 16) (t % 16))

end NavierStokes.Nonuniqueness.Shifted.Lower
