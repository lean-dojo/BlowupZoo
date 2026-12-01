/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 12

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_12_0`,
`oddExtValue_12_1` and `oddExtValue_12_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 12, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_12_0 :
    oddExtValue 12 0 =
      3848775043621946704312492212587858697650176 := by
  decide +kernel

/-- The exact exterior-program integer for field 12, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_12_1 :
    oddExtValue 12 1 =
      3383825566096228767672114854783841940013056 := by
  decide +kernel

/-- The exact exterior-program integer for field 12, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_12_2 :
    oddExtValue 12 2 =
      2544453726022402648412963092738107625177088 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
