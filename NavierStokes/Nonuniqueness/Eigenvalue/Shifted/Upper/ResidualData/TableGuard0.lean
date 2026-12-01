/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists
public import CAS.Numerics.PackedLinearAlgebra

/-!
# The bound of the subtracted table of the upper family, component 0

Every row of the component `0` of the table subtracted by the residual kernel passes
`signedGuardCheck 128 45 3750`: all 3750 entries are at most `2 ^ 44` in absolute value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics

/-- Every row of the component `0` of the table has entries at most `2 ^ 44` in absolute
value. -/
theorem dataList4_guard : dataList4.all (signedGuardCheck 128 45 3750) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
