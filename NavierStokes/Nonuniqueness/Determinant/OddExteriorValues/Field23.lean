/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 23

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_23_0`,
`oddExtValue_23_1` and `oddExtValue_23_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 23, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_23_0 :
    oddExtValue 23 0 =
      3494304745265464279446024791402446409170944 := by
  decide +kernel

/-- The exact exterior-program integer for field 23, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_23_1 :
    oddExtValue 23 1 =
      3521769736424647293516776627918763241504768 := by
  decide +kernel

/-- The exact exterior-program integer for field 23, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_23_2 :
    oddExtValue 23 2 =
      2928601623090874916849473175000979170131968 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
