/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 3

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_3_0`,
`oddExtValue_3_1` and `oddExtValue_3_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 3, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_3_0 :
    oddExtValue 3 0 =
      4517425820184277340575141505653331483426816 := by
  decide +kernel

/-- The exact exterior-program integer for field 3, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_3_1 :
    oddExtValue 3 1 =
      5365744430981272075658542235344975599239168 := by
  decide +kernel

/-- The exact exterior-program integer for field 3, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_3_2 :
    oddExtValue 3 2 =
      3156076831943963865032455495315578312982528 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
