/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 9

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_9_0`,
`oddExtValue_9_1` and `oddExtValue_9_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 9, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_9_0 :
    oddExtValue 9 0 =
      3800353596011727513373153182516730319077376 := by
  decide +kernel

/-- The exact exterior-program integer for field 9, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_9_1 :
    oddExtValue 9 1 =
      3657820680876598063685652522088095253266432 := by
  decide +kernel

/-- The exact exterior-program integer for field 9, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_9_2 :
    oddExtValue 9 2 =
      2623528166764453917036064927862213376737280 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
