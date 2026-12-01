/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 19

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_19_0`,
`oddExtValue_19_1` and `oddExtValue_19_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 19, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_19_0 :
    oddExtValue 19 0 =
      3914260885429789693710725523124670055841792 := by
  decide +kernel

/-- The exact exterior-program integer for field 19, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_19_1 :
    oddExtValue 19 1 =
      3419411913874967950629577185928443695464448 := by
  decide +kernel

/-- The exact exterior-program integer for field 19, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_19_2 :
    oddExtValue 19 2 =
      2635871348937051284838031488028843738398720 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
