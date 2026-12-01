/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableCoefSums
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualTable.Rows

/-!
# The sums of the absolute values of the coefficients of the stored table of the residuals

## Motivation

The remainder of the radial rule for the Gram matrix on the ball of the fields `P_a + Q ψ̄_a`
of the certificate of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs a bound
of the sums `∑_{m, l} |c_{k m l}|` of the coefficients of the stored table, for each of the
`18` fields and the three frame components. How large are they?

## The idea

The kernel runs `tableCoefAbsNat` on the packed rows of the stored table, for the `18` fields
of one component in one check, and compares every sum with `362838837166`, which is the floor
of `(33 / 100) · 2 ^ 40`.

## Main results

All for one example, the stored table.

* `inverseTableCoefAbs_le_0`, `inverseTableCoefAbs_le_1`, `inverseTableCoefAbs_le_2`: the three
  kernel checks, one for each frame component.
* `inverseTableCoefAbs_check`: for every component and every field the natural sum is at most
  `362838837166`.

## Relations

`tableCoefAbsNat` (`Exact/InverseResidual/TableCoefSums.lean`), `inverseTableLayout`,
`inverseTableRow` (`Rows.lean`), level 8's `natAll`. Level 8 has `57` checks with the exact
sums of its table (`coeffAbsSumNat_eq_table`, `Profile/FiniteRank/ExteriorValues.lean`). The
bound is used by `Exact/InverseResidual/BallEntries.lean`.

## What stays open

Nothing here. The sums were computed outside Lean from the three files of the table (exact
integers; the largest, for the radial component of the field `0`, is `360040197004`, that is
`0.3275`; the largest of the polar and swirl components are `156904545566` and `27805502668`).
The exact sums are not stored: one bound serves all fields and components. Each check reads
`18 · 301 · 150` slots; its cost in the kernel has not been measured.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Ball (natAll)

/-- The kernel check of the radial component: for every field the sum of the absolute values
of the stored coefficients is at most `362838837166`. -/
theorem inverseTableCoefAbs_le_0 :
    natAll 18 (fun c ↦ Nat.ble (tableCoefAbsNat inverseTableLayout (inverseTableRow 0) c)
      362838837166) = true := by
  cega

/-- The kernel check of the polar component: for every field the sum of the absolute values of
the stored coefficients is at most `362838837166`. -/
theorem inverseTableCoefAbs_le_1 :
    natAll 18 (fun c ↦ Nat.ble (tableCoefAbsNat inverseTableLayout (inverseTableRow 1) c)
      362838837166) = true := by
  cega

/-- The kernel check of the swirl component: for every field the sum of the absolute values of
the stored coefficients is at most `362838837166`. -/
theorem inverseTableCoefAbs_le_2 :
    natAll 18 (fun c ↦ Nat.ble (tableCoefAbsNat inverseTableLayout (inverseTableRow 2) c)
      362838837166) = true := by
  cega

/-- **The sums of the absolute values of the stored coefficients**, for every frame component
and every field, are at most `362838837166` on the grid `2 ^ (-40)`. -/
theorem inverseTableCoefAbs_check (k : Fin 3) :
    natAll 18 (fun c ↦ Nat.ble (tableCoefAbsNat inverseTableLayout (inverseTableRow k) c)
      362838837166) = true := by
  fin_cases k
  exacts [inverseTableCoefAbs_le_0, inverseTableCoefAbs_le_1, inverseTableCoefAbs_le_2]

end NavierStokes.Nonuniqueness.Exact.November
