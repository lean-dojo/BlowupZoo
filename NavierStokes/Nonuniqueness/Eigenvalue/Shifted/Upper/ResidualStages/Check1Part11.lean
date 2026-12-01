/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualStages.Data1
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualStages.Data1 -- shake: keep

/-!
# The weighted columns of the upper family, source 1, fields 22 to 23

The check of the stored weighted columns of source `1` against the data rows, field by field, with
`cega [fast]`. Written by `Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- The weighted columns of source `1` at the fields `22` to `23`. -/
theorem stageLit1_check11 : ∀ a : Fin 25, 22 ≤ a.val → a.val < 24 →
    resStageCheck residualData stageLit1 1 a = true := by
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Shifted.Upper
