/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 14

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_14_0`,
`oddExtValue_14_1` and `oddExtValue_14_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 14, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_14_0 :
    oddExtValue 14 0 =
      4082355196462678729224466731238888835383296 := by
  decide +kernel

/-- The exact exterior-program integer for field 14, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_14_1 :
    oddExtValue 14 1 =
      3415747254360838287067900478466216266825728 := by
  decide +kernel

/-- The exact exterior-program integer for field 14, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_14_2 :
    oddExtValue 14 2 =
      2409937279776469025357916360030909690019840 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
