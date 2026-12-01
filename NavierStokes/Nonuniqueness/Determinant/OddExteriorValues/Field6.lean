/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 6

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_6_0`,
`oddExtValue_6_1` and `oddExtValue_6_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 6, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_6_0 :
    oddExtValue 6 0 =
      4039468800727897916193350244076876648939520 := by
  decide +kernel

/-- The exact exterior-program integer for field 6, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_6_1 :
    oddExtValue 6 1 =
      3603796668550059666823514060499019280678912 := by
  decide +kernel

/-- The exact exterior-program integer for field 6, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_6_2 :
    oddExtValue 6 2 =
      2914215888894556868161128921364899215966208 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
