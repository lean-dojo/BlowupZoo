/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 11

One of the 19 shards of the same form, one field per file. The six checks `extValue_11_0`,
`coeffAbsSumNat_11_0`, `extValue_11_1`, `coeffAbsSumNat_11_1`, `extValue_11_2` and
`coeffAbsSumNat_11_2` are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `11`, component `0`, has the
displayed stored value. -/
theorem extValue_11_0 :
    extValue exteriorLiterals 11 0 =
      91637871706138425846604019181821925375 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `11`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_11_0 : coeffAbsSumNat 11 0 = 342512070 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `11`, component `1`, has the
displayed stored value. -/
theorem extValue_11_1 :
    extValue exteriorLiterals 11 1 =
      21428507379353399296877533830656333512 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `11`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_11_1 : coeffAbsSumNat 11 1 = 274712129 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `11`, component `2`, has the
displayed stored value. -/
theorem extValue_11_2 :
    extValue exteriorLiterals 11 2 =
      18140846245183976530643525243271944902 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `11`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_11_2 : coeffAbsSumNat 11 2 = 47252296 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
