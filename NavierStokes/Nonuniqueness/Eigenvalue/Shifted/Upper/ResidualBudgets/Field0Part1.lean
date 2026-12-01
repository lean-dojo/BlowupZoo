/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualBudgets.Field0Data
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualBudgets.Field0Data -- shake: keep

/-!
# The budgets of the field series of the upper family, fields 7 to 12

The check of the stored budget numerators of these fields with `cega [fast]`. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics

/-- The budgets of the fields `7` to `12`. -/
theorem fieldBudget0_check1 : ∀ i : Fin 13, 7 ≤ i.val → i.val < 13 →
    natAll 16 (fun p ↦
      Nat.beq (slot 256 (16 * i + p) sl1Lit0) (resSL1Nat residualStages (0 + i) p) &&
        Nat.beq (slot 256 (16 * i + p) xaLit0) (resXANat residualStages (0 + i) p)) = true := by
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Shifted.Upper
