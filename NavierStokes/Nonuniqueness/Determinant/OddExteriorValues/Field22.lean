/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 22

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_22_0`,
`oddExtValue_22_1` and `oddExtValue_22_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 22, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_22_0 :
    oddExtValue 22 0 =
      2669888035453168107742833457043275506515968 := by
  decide +kernel

/-- The exact exterior-program integer for field 22, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_22_1 :
    oddExtValue 22 1 =
      3168675955458609230914031179951121579638784 := by
  decide +kernel

/-- The exact exterior-program integer for field 22, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_22_2 :
    oddExtValue 22 2 =
      2105459056712323127886112125674477225771008 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
