/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 15

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_15_0`,
`oddExtValue_15_1` and `oddExtValue_15_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 15, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_15_0 :
    oddExtValue 15 0 =
      2965007785093615235071532498028058883391488 := by
  decide +kernel

/-- The exact exterior-program integer for field 15, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_15_1 :
    oddExtValue 15 1 =
      3269894239932293522005629556942828292276224 := by
  decide +kernel

/-- The exact exterior-program integer for field 15, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_15_2 :
    oddExtValue 15 2 =
      2365124597207475392133380443002008160698368 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
