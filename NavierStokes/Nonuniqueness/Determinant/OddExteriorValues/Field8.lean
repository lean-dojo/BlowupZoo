/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 8

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_8_0`,
`oddExtValue_8_1` and `oddExtValue_8_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 8, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_8_0 :
    oddExtValue 8 0 =
      3613969756005124718748765773638382487601152 := by
  decide +kernel

/-- The exact exterior-program integer for field 8, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_8_1 :
    oddExtValue 8 1 =
      3552820018070158475826256222126347515330560 := by
  decide +kernel

/-- The exact exterior-program integer for field 8, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_8_2 :
    oddExtValue 8 2 =
      2965927350217840377239753336550417203986432 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
