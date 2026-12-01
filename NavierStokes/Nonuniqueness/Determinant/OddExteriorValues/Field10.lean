/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 10

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_10_0`,
`oddExtValue_10_1` and `oddExtValue_10_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 10, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_10_0 :
    oddExtValue 10 0 =
      4365380943304465049581291339417867367481344 := by
  decide +kernel

/-- The exact exterior-program integer for field 10, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_10_1 :
    oddExtValue 10 1 =
      3732496495568532337161521046900268705775616 := by
  decide +kernel

/-- The exact exterior-program integer for field 10, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_10_2 :
    oddExtValue 10 2 =
      2700140992176047857026176360731585000243200 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
