/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 13

One of the 19 shards of the same form, one field per file. The six checks `extValue_13_0`,
`coeffAbsSumNat_13_0`, `extValue_13_1`, `coeffAbsSumNat_13_1`, `extValue_13_2` and
`coeffAbsSumNat_13_2` are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `13`, component `0`, has the
displayed stored value. -/
theorem extValue_13_0 :
    extValue exteriorLiterals 13 0 =
      33763477662046545201083555881472428591 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `13`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_13_0 : coeffAbsSumNat 13 0 = 238063063 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `13`, component `1`, has the
displayed stored value. -/
theorem extValue_13_1 :
    extValue exteriorLiterals 13 1 =
      13830909476932916956636523798113851941 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `13`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_13_1 : coeffAbsSumNat 13 1 = 208825699 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `13`, component `2`, has the
displayed stored value. -/
theorem extValue_13_2 :
    extValue exteriorLiterals 13 2 =
      18137723274776595084559629147722888936 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `13`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_13_2 : coeffAbsSumNat 13 2 = 43911137 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
