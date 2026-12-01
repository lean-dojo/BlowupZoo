/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 17

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_17_0`,
`oddExtValue_17_1` and `oddExtValue_17_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 17, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_17_0 :
    oddExtValue 17 0 =
      3168147021139387318595138729744366693253120 := by
  decide +kernel

/-- The exact exterior-program integer for field 17, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_17_1 :
    oddExtValue 17 1 =
      3025785192267619596172785940301666740338688 := by
  decide +kernel

/-- The exact exterior-program integer for field 17, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_17_2 :
    oddExtValue 17 2 =
      2646604706357444647390226553117145388023808 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
