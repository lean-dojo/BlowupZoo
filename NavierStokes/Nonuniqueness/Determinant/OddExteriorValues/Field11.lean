/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram

/-!
# The odd exterior program of the field 11
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The exact exterior-program integer for field 11, radial component 0, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
sum moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_11_0 :
    oddExtValue 11 0 =
      3325388685067509881881758844504181363441664 := by
  decide +kernel

/-- The exact exterior-program integer for field 11, polar component 1, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 1. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_11_1 :
    oddExtValue 11 1 =
      3672635083996552269696084880109904117366784 := by
  decide +kernel

/-- The exact exterior-program integer for field 11, swirl component 2, contracts
its 301 by 150 table integers against rounded radial difference moments and angular
difference moments with shift 2. The real energy bound additionally needs
the moment-error allowance and scaling. -/
theorem oddExtValue_11_2 :
    oddExtValue 11 2 =
      2773438631365732164908171230570342499221504 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
