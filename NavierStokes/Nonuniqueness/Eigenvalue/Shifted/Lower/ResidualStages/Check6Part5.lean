/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualStages.Data6
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualStages.Data6 -- shake: keep

/-!
# The weighted columns of the lower family, source 6, fields 10 to 11

The check of the stored weighted columns of source `6` against the data rows, field by field, with
`cega [fast]`. Written by `Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

/-- The weighted columns of source `6` at the fields `10` to `11`. -/
theorem stageLit6_check5 : ∀ a : Fin 25, 10 ≤ a.val → a.val < 12 →
    resStageCheck residualData stageLit6 6 a = true := by
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Shifted.Lower
