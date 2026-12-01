/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualStages.Data0
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualStages.Data0 -- shake: keep

/-!
# The weighted columns of the upper family, source 0, fields 20 to 21

The check of the stored weighted columns of source `0` against the data rows, field by field, with
`cega [fast]`. Written by `Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- The weighted columns of source `0` at the fields `20` to `21`. -/
theorem stageLit0_check10 : ∀ a : Fin 25, 20 ≤ a.val → a.val < 22 →
    resStageCheck residualData stageLit0 0 a = true := by
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Shifted.Upper
