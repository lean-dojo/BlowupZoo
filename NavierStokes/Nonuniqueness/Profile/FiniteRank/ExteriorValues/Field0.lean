/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 0
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `0`, component `0`, has the
displayed stored value. -/
theorem extValue_0_0 :
    extValue exteriorLiterals 0 0 =
      1645885639945270650084586925271759344751 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `0`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_0_0 : coeffAbsSumNat 0 0 = 1246445250 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `0`, component `1`, has the
displayed stored value. -/
theorem extValue_0_1 :
    extValue exteriorLiterals 0 1 =
      94162507766151175348466061917755697447 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `0`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_0_1 : coeffAbsSumNat 0 1 = 543197313 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `0`, component `2`, has the
displayed stored value. -/
theorem extValue_0_2 :
    extValue exteriorLiterals 0 2 =
      192194677033306237179793527834419850409 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `0`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_0_2 : coeffAbsSumNat 0 2 = 96252746 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
