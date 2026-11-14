/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 14
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `14`, component `0`, has the
displayed stored value. -/
theorem extValue_14_0 :
    extValue exteriorLiterals 14 0 =
      14305075844714852136091114906700412888 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `14`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_14_0 : coeffAbsSumNat 14 0 = 309996415 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `14`, component `1`, has the
displayed stored value. -/
theorem extValue_14_1 :
    extValue exteriorLiterals 14 1 =
      32761223242392730432467318788676333362 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `14`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_14_1 : coeffAbsSumNat 14 1 = 268737320 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `14`, component `2`, has the
displayed stored value. -/
theorem extValue_14_2 :
    extValue exteriorLiterals 14 2 =
      12434104805343573340794356427443426533 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `14`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_14_2 : coeffAbsSumNat 14 2 = 45699107 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
