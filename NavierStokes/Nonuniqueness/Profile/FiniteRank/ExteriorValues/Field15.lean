/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 15

One of the 19 shards of the same form, one field per file. The six checks `extValue_15_0`,
`coeffAbsSumNat_15_0`, `extValue_15_1`, `coeffAbsSumNat_15_1`, `extValue_15_2` and
`coeffAbsSumNat_15_2` are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `15`, component `0`, has the
displayed stored value. -/
theorem extValue_15_0 :
    extValue exteriorLiterals 15 0 =
      50048451991304689195896567771372298310 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `15`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_15_0 : coeffAbsSumNat 15 0 = 287450988 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `15`, component `1`, has the
displayed stored value. -/
theorem extValue_15_1 :
    extValue exteriorLiterals 15 1 =
      17476392953569516477115977153299525693 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `15`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_15_1 : coeffAbsSumNat 15 1 = 261212397 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `15`, component `2`, has the
displayed stored value. -/
theorem extValue_15_2 :
    extValue exteriorLiterals 15 2 =
      15602549336425835393460549888306979758 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `15`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_15_2 : coeffAbsSumNat 15 2 = 42844839 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
