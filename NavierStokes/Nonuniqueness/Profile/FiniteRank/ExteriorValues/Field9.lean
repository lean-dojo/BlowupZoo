/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 9

One of the 19 shards of the same form, one field per file. The six checks `extValue_9_0`,
`coeffAbsSumNat_9_0`, `extValue_9_1`, `coeffAbsSumNat_9_1`, `extValue_9_2` and `coeffAbsSumNat_9_2`
are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `9`, component `0`, has the
displayed stored value. -/
theorem extValue_9_0 :
    extValue exteriorLiterals 9 0 =
      21029711918407533317997344531370344302 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `9`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_9_0 : coeffAbsSumNat 9 0 = 345211080 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `9`, component `1`, has the
displayed stored value. -/
theorem extValue_9_1 :
    extValue exteriorLiterals 9 1 =
      39179226184866318272975695294570355712 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `9`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_9_1 : coeffAbsSumNat 9 1 = 292310790 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `9`, component `2`, has the
displayed stored value. -/
theorem extValue_9_2 :
    extValue exteriorLiterals 9 2 =
      11892244065262653118482877176221296806 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `9`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_9_2 : coeffAbsSumNat 9 2 = 49379896 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
