/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 10

One of the 19 shards of the same form, one field per file. The six checks `extValue_10_0`,
`coeffAbsSumNat_10_0`, `extValue_10_1`, `coeffAbsSumNat_10_1`, `extValue_10_2` and
`coeffAbsSumNat_10_2` are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `10`, component `0`, has the
displayed stored value. -/
theorem extValue_10_0 :
    extValue exteriorLiterals 10 0 =
      55809410735834797395863261805679710089 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `10`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_10_0 : coeffAbsSumNat 10 0 = 315341302 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `10`, component `1`, has the
displayed stored value. -/
theorem extValue_10_1 :
    extValue exteriorLiterals 10 1 =
      41688927008510224640953384910442362569 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `10`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_10_1 : coeffAbsSumNat 10 1 = 290369795 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `10`, component `2`, has the
displayed stored value. -/
theorem extValue_10_2 :
    extValue exteriorLiterals 10 2 =
      15230432165200242727170741978611801137 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `10`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_10_2 : coeffAbsSumNat 10 2 = 48530970 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
