/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 1

One of the 19 shards of the same form, one field per file. The six checks `extValue_1_0`,
`coeffAbsSumNat_1_0`, `extValue_1_1`, `coeffAbsSumNat_1_1`, `extValue_1_2` and `coeffAbsSumNat_1_2`
are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `1`, component `0`, has the
displayed stored value. -/
theorem extValue_1_0 :
    extValue exteriorLiterals 1 0 =
      364929119736307969139629065400305426713 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `1`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_1_0 : coeffAbsSumNat 1 0 = 529857448 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `1`, component `1`, has the
displayed stored value. -/
theorem extValue_1_1 :
    extValue exteriorLiterals 1 1 =
      139756861322672765743812024749609331998 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `1`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_1_1 : coeffAbsSumNat 1 1 = 388657448 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `1`, component `2`, has the
displayed stored value. -/
theorem extValue_1_2 :
    extValue exteriorLiterals 1 2 =
      38904802983870918372915959196694170779 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `1`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_1_2 : coeffAbsSumNat 1 2 = 78132522 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
