/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 13

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_13_0`,
`oddExtValue_13_1` and `oddExtValue_13_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 13, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_13_0 :
    oddExtValue 13 0 =
      2817032530429898143288237321654962806849536 := by
  decide +kernel

/-- The exact exterior-program integer for field 13, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_13_1 :
    oddExtValue 13 1 =
      2888651460188457436828434715366946456469504 := by
  decide +kernel

/-- The exact exterior-program integer for field 13, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_13_2 :
    oddExtValue 13 2 =
      2449130261269094834138192809448690612961280 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
