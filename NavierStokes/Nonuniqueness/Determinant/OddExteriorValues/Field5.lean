/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 5

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_5_0`,
`oddExtValue_5_1` and `oddExtValue_5_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 5, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_5_0 :
    oddExtValue 5 0 =
      3923623498278143415020332039714305315700736 := by
  decide +kernel

/-- The exact exterior-program integer for field 5, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_5_1 :
    oddExtValue 5 1 =
      3221488381802086759850516400862435033481216 := by
  decide +kernel

/-- The exact exterior-program integer for field 5, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_5_2 :
    oddExtValue 5 2 =
      3015476471724330241752163454923941399232512 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
