/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.TableFamily
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredOddFields
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FrozenOddFields

/-!
# The family of the stored odd fields

The 25 stored odd fields of the determinant route (`FiniteRank.storedOddTables`), approximations
computed at the spectral shift `0` and stored at their size, as a `Shifted.TableFamily`: the tables
by a match on natural indices (`tablesN`, `tablesN_eq`), the row bounds checked in
`NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredOddFields` and the grid exponents
(`precision_mem`). Its fields are the stored fields `storedOddField` and its frozen fields are
`FiniteRank.frozenOddFields` (`family_frozenField`), so that the certificate engines of a family
apply to the route.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Zero

open NavierStokes.Nonuniqueness.FiniteRank

set_option linter.missingDocs true

/-- The stored tables by a match on natural indices (the last table past `24`): the kernel reads
every row once per field. -/
def tablesN (a : ℕ) : StoredTables 40 300 150 :=
  match a with
  | 0 => storedOddTables00
  | 1 => storedOddTables01
  | 2 => storedOddTables02
  | 3 => storedOddTables03
  | 4 => storedOddTables04
  | 5 => storedOddTables05
  | 6 => storedOddTables06
  | 7 => storedOddTables07
  | 8 => storedOddTables08
  | 9 => storedOddTables09
  | 10 => storedOddTables10
  | 11 => storedOddTables11
  | 12 => storedOddTables12
  | 13 => storedOddTables13
  | 14 => storedOddTables14
  | 15 => storedOddTables15
  | 16 => storedOddTables16
  | 17 => storedOddTables17
  | 18 => storedOddTables18
  | 19 => storedOddTables19
  | 20 => storedOddTables20
  | 21 => storedOddTables21
  | 22 => storedOddTables22
  | 23 => storedOddTables23
  | _ => storedOddTables24

/-- On indices below 25, the natural-index table selector agrees with the finite-index stored odd
family; its last-table fallback is only used beyond that range. -/
theorem tablesN_eq {a : ℕ} (ha : a < 25) : tablesN a = storedOddTables ⟨a, ha⟩ := by
  interval_cases a <;> rfl

/-- The grid exponents lie in `[34, 37]` (radial), `[32, 37]` (swirl) and `[28, 37]`
(pressure). -/
theorem precision_mem (j : Fin 25) :
    (34 ≤ (storedOddTables j).radialPrecision ∧ (storedOddTables j).radialPrecision ≤ 37) ∧
      (32 ≤ (storedOddTables j).swirlPrecision ∧ (storedOddTables j).swirlPrecision ≤ 37) ∧
      (28 ≤ (storedOddTables j).pressurePrecision ∧
        (storedOddTables j).pressurePrecision ≤ 37) := by
  revert j
  decide

/-- **The family of the stored odd fields.** -/
def family : TableFamily where
  tables := storedOddTables
  tablesN := tablesN
  tablesN_eq := tablesN_eq
  rowBoundCheck := storedOddTables_rowBoundCheck
  radialPrecision_mem j := (precision_mem j).1
  swirlPrecision_mem j := (precision_mem j).2.1
  pressurePrecision_mem j := (precision_mem j).2.2

/-- The frozen fields of the family are the frozen odd fields. -/
theorem family_frozenField : family.frozenField = frozenOddFields := rfl

end NavierStokes.Nonuniqueness.Shifted.Zero
