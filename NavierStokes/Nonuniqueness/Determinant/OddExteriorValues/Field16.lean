/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 16

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_16_0`,
`oddExtValue_16_1` and `oddExtValue_16_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 16, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_16_0 :
    oddExtValue 16 0 =
      3515150352783326739154615242489092232445952 := by
  decide +kernel

/-- The exact exterior-program integer for field 16, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_16_1 :
    oddExtValue 16 1 =
      3227510694998965149063560005606535062880256 := by
  decide +kernel

/-- The exact exterior-program integer for field 16, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_16_2 :
    oddExtValue 16 2 =
      2831250548761991781781339436718596017094656 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
