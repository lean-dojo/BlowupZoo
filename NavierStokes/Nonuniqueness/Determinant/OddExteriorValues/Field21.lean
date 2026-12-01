/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 21

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_21_0`,
`oddExtValue_21_1` and `oddExtValue_21_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 21, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_21_0 :
    oddExtValue 21 0 =
      3548257740158446978774202812415663099346944 := by
  decide +kernel

/-- The exact exterior-program integer for field 21, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_21_1 :
    oddExtValue 21 1 =
      3369344824632645643326949721171333978521600 := by
  decide +kernel

/-- The exact exterior-program integer for field 21, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_21_2 :
    oddExtValue 21 2 =
      2890945958196796942019353271958890463100928 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
