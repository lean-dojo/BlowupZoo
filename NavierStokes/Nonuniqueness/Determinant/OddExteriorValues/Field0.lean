/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 0

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_0_0`,
`oddExtValue_0_1` and `oddExtValue_0_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 0, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_0_0 :
    oddExtValue 0 0 =
      13813243001559064979214703160407427143172096 := by
  decide +kernel

/-- The exact exterior-program integer for field 0, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_0_1 :
    oddExtValue 0 1 =
      21316483092861934438910470913376225396785152 := by
  decide +kernel

/-- The exact exterior-program integer for field 0, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_0_2 :
    oddExtValue 0 2 =
      3587099554176809141688755442086383606038528 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
