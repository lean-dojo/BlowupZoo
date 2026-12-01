/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 20

One of the 25 shards of the same form, one field per file. The three checks `oddExtValue_20_0`,
`oddExtValue_20_1` and `oddExtValue_20_2` are computations that the kernel runs (`decide +kernel`).
`oddExtValue_eq_table` in `NavierStokes.Nonuniqueness.Determinant.OddExteriorValues` joins the
shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 20, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_20_0 :
    oddExtValue 20 0 =
      3213931208418812101903145328986074188087296 := by
  decide +kernel

/-- The exact exterior-program integer for field 20, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_20_1 :
    oddExtValue 20 1 =
      2954239571978787907332986396747730153373696 := by
  decide +kernel

/-- The exact exterior-program integer for field 20, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_20_2 :
    oddExtValue 20 2 =
      2582840156272062553792314790870338882240512 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
