/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 5

One of the 19 shards of the same form, one field per file. The six checks `extValue_5_0`,
`coeffAbsSumNat_5_0`, `extValue_5_1`, `coeffAbsSumNat_5_1`, `extValue_5_2` and `coeffAbsSumNat_5_2`
are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `5`, component `0`, has the
displayed stored value. -/
theorem extValue_5_0 :
    extValue exteriorLiterals 5 0 =
      149739865855819598376613814224111042797 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `5`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_5_0 : coeffAbsSumNat 5 0 = 366247776 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `5`, component `1`, has the
displayed stored value. -/
theorem extValue_5_1 :
    extValue exteriorLiterals 5 1 =
      23621703081591145121645074282177744693 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `5`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_5_1 : coeffAbsSumNat 5 1 = 299419015 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `5`, component `2`, has the
displayed stored value. -/
theorem extValue_5_2 :
    extValue exteriorLiterals 5 2 =
      21062367623265968887627280161874552477 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `5`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_5_2 : coeffAbsSumNat 5 2 = 47878828 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
