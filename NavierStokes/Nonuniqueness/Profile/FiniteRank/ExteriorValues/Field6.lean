/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 6

One of the 19 shards of the same form, one field per file. The six checks `extValue_6_0`,
`coeffAbsSumNat_6_0`, `extValue_6_1`, `coeffAbsSumNat_6_1`, `extValue_6_2` and `coeffAbsSumNat_6_2`
are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `6`, component `0`, has the
displayed stored value. -/
theorem extValue_6_0 :
    extValue exteriorLiterals 6 0 =
      262333282555780306471173430138697357962 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `6`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_6_0 : coeffAbsSumNat 6 0 = 383978179 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `6`, component `1`, has the
displayed stored value. -/
theorem extValue_6_1 :
    extValue exteriorLiterals 6 1 =
      27916577514512817834739902276240645650 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `6`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_6_1 : coeffAbsSumNat 6 1 = 290325117 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `6`, component `2`, has the
displayed stored value. -/
theorem extValue_6_2 :
    extValue exteriorLiterals 6 2 =
      29973103267688967226325692518948360144 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `6`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_6_2 : coeffAbsSumNat 6 2 = 46907583 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
