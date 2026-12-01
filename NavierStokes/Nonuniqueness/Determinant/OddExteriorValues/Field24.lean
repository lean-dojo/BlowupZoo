/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 24

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_24_0`,
`oddExtValue_24_1` and `oddExtValue_24_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 24, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_24_0 :
    oddExtValue 24 0 =
      3031620612700303119423900175892989136863232 := by
  decide +kernel

/-- The exact exterior-program integer for field 24, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_24_1 :
    oddExtValue 24 1 =
      3678321184637941166703239318124413626875904 := by
  decide +kernel

/-- The exact exterior-program integer for field 24, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_24_2 :
    oddExtValue 24 2 =
      2835008989840942126356301101561666714992640 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
