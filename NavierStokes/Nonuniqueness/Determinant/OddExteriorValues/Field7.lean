/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 7
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 7, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_7_0 :
    oddExtValue 7 0 =
      4543736535678055639784886877201361864491008 := by
  decide +kernel

/-- The exact exterior-program integer for field 7, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_7_1 :
    oddExtValue 7 1 =
      4134445782714813084050711793510843918057472 := by
  decide +kernel

/-- The exact exterior-program integer for field 7, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_7_2 :
    oddExtValue 7 2 =
      3399155898674287509414177829562555204632576 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
