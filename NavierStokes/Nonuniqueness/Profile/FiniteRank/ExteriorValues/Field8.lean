/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 8

One of the 19 shards of the same form, one field per file. The six checks `extValue_8_0`,
`coeffAbsSumNat_8_0`, `extValue_8_1`, `coeffAbsSumNat_8_1`, `extValue_8_2` and `coeffAbsSumNat_8_2`
are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `8`, component `0`, has the
displayed stored value. -/
theorem extValue_8_0 :
    extValue exteriorLiterals 8 0 =
      120887687641499656788438948149925717711 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `8`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_8_0 : coeffAbsSumNat 8 0 = 414600822 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `8`, component `1`, has the
displayed stored value. -/
theorem extValue_8_1 :
    extValue exteriorLiterals 8 1 =
      19614604987833634598054033672943203474 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `8`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_8_1 : coeffAbsSumNat 8 1 = 274835209 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `8`, component `2`, has the
displayed stored value. -/
theorem extValue_8_2 :
    extValue exteriorLiterals 8 2 =
      18497229864662286898591647748231414560 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `8`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_8_2 : coeffAbsSumNat 8 2 = 47386518 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
