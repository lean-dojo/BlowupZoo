/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 2

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_2_0`,
`oddExtValue_2_1` and `oddExtValue_2_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 2, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_2_0 :
    oddExtValue 2 0 =
      5535941100966255034147802825432300684574720 := by
  decide +kernel

/-- The exact exterior-program integer for field 2, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_2_1 :
    oddExtValue 2 1 =
      7762495382738516512193420106586417527783424 := by
  decide +kernel

/-- The exact exterior-program integer for field 2, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_2_2 :
    oddExtValue 2 2 =
      2922868764113873437554896907504879222390784 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
