/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualStages.Data6
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualStages.Data6 -- shake: keep

/-!
# The weighted columns of the upper family, source 6, fields 24 to 24

The check of the stored weighted columns of source `6` against the data rows, field by field, with
`cega [fast]`. Written by `Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- The weighted columns of source `6` at the fields `24` to `24`. -/
theorem stageLit6_check12 : ∀ a : Fin 25, 24 ≤ a.val → a.val < 25 →
    resStageCheck residualData stageLit6 6 a = true := by
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Shifted.Upper
