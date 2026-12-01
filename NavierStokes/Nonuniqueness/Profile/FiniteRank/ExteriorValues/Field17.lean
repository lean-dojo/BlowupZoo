/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 17

One of the 19 shards of the same form, one field per file. The six checks `extValue_17_0`,
`coeffAbsSumNat_17_0`, `extValue_17_1`, `coeffAbsSumNat_17_1`, `extValue_17_2` and
`coeffAbsSumNat_17_2` are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `17`, component `0`, has the
displayed stored value. -/
theorem extValue_17_0 :
    extValue exteriorLiterals 17 0 =
      16630295301629696911395969352101882429 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `17`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_17_0 : coeffAbsSumNat 17 0 = 200338030 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `17`, component `1`, has the
displayed stored value. -/
theorem extValue_17_1 :
    extValue exteriorLiterals 17 1 =
      12972739563138457554617704441796674239 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `17`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_17_1 : coeffAbsSumNat 17 1 = 180797450 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `17`, component `2`, has the
displayed stored value. -/
theorem extValue_17_2 :
    extValue exteriorLiterals 17 2 =
      13300473356487716115786921704258761244 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `17`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_17_2 : coeffAbsSumNat 17 2 = 35192590 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
