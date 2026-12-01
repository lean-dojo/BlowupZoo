/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 3

One of the 19 shards of the same form, one field per file. The six checks `extValue_3_0`,
`coeffAbsSumNat_3_0`, `extValue_3_1`, `coeffAbsSumNat_3_1`, `extValue_3_2` and `coeffAbsSumNat_3_2`
are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `3`, component `0`, has the
displayed stored value. -/
theorem extValue_3_0 :
    extValue exteriorLiterals 3 0 =
      253802421603726176831060384582111071085 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `3`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_3_0 : coeffAbsSumNat 3 0 = 386983034 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `3`, component `1`, has the
displayed stored value. -/
theorem extValue_3_1 :
    extValue exteriorLiterals 3 1 =
      32232176991243273242101510896351431360 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `3`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_3_1 : coeffAbsSumNat 3 1 = 267833993 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `3`, component `2`, has the
displayed stored value. -/
theorem extValue_3_2 :
    extValue exteriorLiterals 3 2 =
      41854524290015443858583951114016236401 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `3`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_3_2 : coeffAbsSumNat 3 2 = 49822739 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
