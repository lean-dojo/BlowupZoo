/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData

/-!
# The literals of the odd exterior program

The moments `J_n` (`n ≤ 601`) rounded to `2^-56` as the slots `Ĵ_n + 2^64` and `2^64 - Ĵ_n`
of width `66`, one row of `hex_rows%` each; `oddJLiterals` are the literals of the even
program with the first row as `jPos`. Written by
`Computation/Determinant/odd-exterior-energy.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The row of the literal `jPos` of the odd moments. -/
def oddExteriorRowJPos : Binary64WordTree 1 :=
  hex_rows% 66 602 (include_str "Data/odd-exterior-jpos.hex")

/-- The row of the literal `jNeg` of the odd moments. -/
def oddExteriorRowJNeg : Binary64WordTree 1 :=
  hex_rows% 66 602 (include_str "Data/odd-exterior-jneg.hex")

/-- The literals of the even exterior program with the moments `Ĵ_n + 2^64`, `n ≤ 601`, in
the row `jPos`. -/
def oddJLiterals : FiniteRank.ExteriorLiterals :=
  { FiniteRank.exteriorLiterals with jPos := oddExteriorRowJPos.getNat 0 }

/-- The row of the slots `2^64 - Ĵ_n`, `n ≤ 601`. -/
def oddJNeg : ℕ := oddExteriorRowJNeg.getNat 0

end NavierStokes.Nonuniqueness.Determinant
