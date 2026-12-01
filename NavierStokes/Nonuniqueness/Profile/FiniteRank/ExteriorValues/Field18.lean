/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 18

One of the 19 shards of the same form, one field per file. The six checks `extValue_18_0`,
`coeffAbsSumNat_18_0`, `extValue_18_1`, `coeffAbsSumNat_18_1`, `extValue_18_2` and
`coeffAbsSumNat_18_2` are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `18`, component `0`, has the
displayed stored value. -/
theorem extValue_18_0 :
    extValue exteriorLiterals 18 0 =
      79508889341893594451718966742211917584 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `18`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_18_0 : coeffAbsSumNat 18 0 = 317570988 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `18`, component `1`, has the
displayed stored value. -/
theorem extValue_18_1 :
    extValue exteriorLiterals 18 1 =
      14429982906282776212863269936281448323 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `18`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_18_1 : coeffAbsSumNat 18 1 = 240328859 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `18`, component `2`, has the
displayed stored value. -/
theorem extValue_18_2 :
    extValue exteriorLiterals 18 2 =
      16165324402240553444530780247836899578 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `18`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_18_2 : coeffAbsSumNat 18 2 = 42569329 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
