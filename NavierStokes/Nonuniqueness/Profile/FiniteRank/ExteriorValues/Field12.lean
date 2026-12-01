/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 12

One of the 19 shards of the same form, one field per file. The six checks `extValue_12_0`,
`coeffAbsSumNat_12_0`, `extValue_12_1`, `coeffAbsSumNat_12_1`, `extValue_12_2` and
`coeffAbsSumNat_12_2` are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `12`, component `0`, has the
displayed stored value. -/
theorem extValue_12_0 :
    extValue exteriorLiterals 12 0 =
      65576040585874813972873580398688876850 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `12`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_12_0 : coeffAbsSumNat 12 0 = 358077693 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `12`, component `1`, has the
displayed stored value. -/
theorem extValue_12_1 :
    extValue exteriorLiterals 12 1 =
      30105736061856671351956831706170646796 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `12`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_12_1 : coeffAbsSumNat 12 1 = 255434006 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `12`, component `2`, has the
displayed stored value. -/
theorem extValue_12_2 :
    extValue exteriorLiterals 12 2 =
      16647860236653894498113673250474800761 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `12`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_12_2 : coeffAbsSumNat 12 2 = 43694706 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
