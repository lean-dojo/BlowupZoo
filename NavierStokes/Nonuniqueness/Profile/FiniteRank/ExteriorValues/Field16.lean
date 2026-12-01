/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 16

One of the 19 shards of the same form, one field per file. The six checks `extValue_16_0`,
`coeffAbsSumNat_16_0`, `extValue_16_1`, `coeffAbsSumNat_16_1`, `extValue_16_2` and
`coeffAbsSumNat_16_2` are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `16`, component `0`, has the
displayed stored value. -/
theorem extValue_16_0 :
    extValue exteriorLiterals 16 0 =
      83531036451753782984269464923874488028 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `16`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_16_0 : coeffAbsSumNat 16 0 = 305500571 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `16`, component `1`, has the
displayed stored value. -/
theorem extValue_16_1 :
    extValue exteriorLiterals 16 1 =
      14948587313375214034471231709745148256 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `16`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_16_1 : coeffAbsSumNat 16 1 = 251155214 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `16`, component `2`, has the
displayed stored value. -/
theorem extValue_16_2 :
    extValue exteriorLiterals 16 2 =
      17361445741843674820153637646095185004 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `16`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_16_2 : coeffAbsSumNat 16 2 = 42281638 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
