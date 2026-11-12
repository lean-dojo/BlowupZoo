/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 7
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `7`, component `0`, has the
displayed stored value. -/
theorem extValue_7_0 :
    extValue exteriorLiterals 7 0 =
      238229389803014612659948713195095523090 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `7`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_7_0 : coeffAbsSumNat 7 0 = 407036699 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `7`, component `1`, has the
displayed stored value. -/
theorem extValue_7_1 :
    extValue exteriorLiterals 7 1 =
      40049286372747139801241519222357194788 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `7`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_7_1 : coeffAbsSumNat 7 1 = 283243704 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `7`, component `2`, has the
displayed stored value. -/
theorem extValue_7_2 :
    extValue exteriorLiterals 7 2 =
      27518394865892421593879481512513554270 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `7`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_7_2 : coeffAbsSumNat 7 2 = 48780751 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
