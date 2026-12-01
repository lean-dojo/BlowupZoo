/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualStages.Data4
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualStages.Data4 -- shake: keep

/-!
# The weighted columns of the lower family, source 4, fields 24 to 24

The check of the stored weighted columns of source `4` against the data rows, field by field, with
`cega [fast]`. Written by `Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

/-- The weighted columns of source `4` at the fields `24` to `24`. -/
theorem stageLit4_check12 : ∀ a : Fin 25, 24 ≤ a.val → a.val < 25 →
    resStageCheck residualData stageLit4 4 a = true := by
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Shifted.Lower
