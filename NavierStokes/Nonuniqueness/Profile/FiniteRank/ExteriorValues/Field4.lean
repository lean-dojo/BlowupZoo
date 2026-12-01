/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 4

One of the 19 shards of the same form, one field per file. The six checks `extValue_4_0`,
`coeffAbsSumNat_4_0`, `extValue_4_1`, `coeffAbsSumNat_4_1`, `extValue_4_2` and `coeffAbsSumNat_4_2`
are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `4`, component `0`, has the
displayed stored value. -/
theorem extValue_4_0 :
    extValue exteriorLiterals 4 0 =
      87669076305635238442187900866215715258 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `4`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_4_0 : coeffAbsSumNat 4 0 = 400807098 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `4`, component `1`, has the
displayed stored value. -/
theorem extValue_4_1 :
    extValue exteriorLiterals 4 1 =
      31144171711190514888443750379442752160 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `4`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_4_1 : coeffAbsSumNat 4 1 = 280177225 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `4`, component `2`, has the
displayed stored value. -/
theorem extValue_4_2 :
    extValue exteriorLiterals 4 2 =
      27270485524579744113026244108000141123 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `4`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_4_2 : coeffAbsSumNat 4 2 = 62075315 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
