/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The exterior program of the field 2

One of the 19 shards of the same form, one field per file. The six checks `extValue_2_0`,
`coeffAbsSumNat_2_0`, `extValue_2_1`, `coeffAbsSumNat_2_1`, `extValue_2_2` and `coeffAbsSumNat_2_2`
are computations that the kernel runs (`decide +kernel`).
`NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorValues` joins the shards.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The integer exterior quadratic program of intermediate-table field `2`, component `0`, has the
displayed stored value. -/
theorem extValue_2_0 :
    extValue exteriorLiterals 2 0 =
      134687315156353533672264409154673380293 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `2`, component `0`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_2_0 : coeffAbsSumNat 2 0 = 337358674 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `2`, component `1`, has the
displayed stored value. -/
theorem extValue_2_1 :
    extValue exteriorLiterals 2 1 =
      58353798954346633316147339337350047576 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `2`, component `1`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_2_1 : coeffAbsSumNat 2 1 = 309603165 := by
  decide +kernel

/-- The integer exterior quadratic program of intermediate-table field `2`, component `2`, has the
displayed stored value. -/
theorem extValue_2_2 :
    extValue exteriorLiterals 2 2 =
      21130390497736878194471725497372065856 := by
  decide +kernel

/-- The absolute coefficient numerators of intermediate-table field `2`, component `2`, sum to the
displayed natural number over 301 radial and 150 angular indices. -/
theorem coeffAbsSumNat_2_2 : coeffAbsSumNat 2 2 = 49968261 := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank
