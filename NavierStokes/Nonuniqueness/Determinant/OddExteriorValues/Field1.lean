/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 1

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_1_0`,
`oddExtValue_1_1` and `oddExtValue_1_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 1, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_1_0 :
    oddExtValue 1 0 =
      8982714462121884950003721509735200774946816 := by
  decide +kernel

/-- The exact exterior-program integer for field 1, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_1_1 :
    oddExtValue 1 1 =
      14625027920543527300435850237511193460211712 := by
  decide +kernel

/-- The exact exterior-program integer for field 1, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_1_2 :
    oddExtValue 1 2 =
      3212915757867713249964877506319191308763136 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
