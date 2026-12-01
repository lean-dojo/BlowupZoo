/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 18

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_18_0`,
`oddExtValue_18_1` and `oddExtValue_18_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 18, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_18_0 :
    oddExtValue 18 0 =
      3119152530999476193397322756820604869410816 := by
  decide +kernel

/-- The exact exterior-program integer for field 18, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_18_1 :
    oddExtValue 18 1 =
      2858122200146447543053020460539388727918592 := by
  decide +kernel

/-- The exact exterior-program integer for field 18, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_18_2 :
    oddExtValue 18 2 =
      3010496715331097633654240505847261868589056 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
