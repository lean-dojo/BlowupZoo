/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualTable.Rows
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualTable.Wide

/-!
# The wide rows of the stored table of the inverse residuals are its rows

## Motivation

The programs read the table in wide slots and the statements speak of its coefficients in
narrow slots. Are the two literals the same table?

## The idea

One kernel comparison for each frame component: every wide row `m ≤ 300` is the narrow row
spread to the wide slots and biased (`tableSpreadRow`).

## Main results

* `inverseTableWide_check` (one example): the comparison, by the kernel.
* `inverseTableWide_eq` (one example): `inverseTableWideRow k m` is the spread row
  `tableSpreadRow inverseTableLayout (inverseTableRow k m)` for all `k` and all `m < 301`.

## Relations

Level 8's twins are `wideRows_check` and `wideRowsSpec`
(`Profile/FiniteRank/IntermediateWideRows.lean`). The soundness of the table rows at a node
(`Exact/InverseResidual/TableRowSound.lean`) takes `inverseTableWide_eq` as its hypothesis on
the stored rows.

## What stays open

Nothing beyond the check. Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- All `301` stored wide rows of each frame component are the rows of `Rows.lean` spread to
the wide slots. -/
theorem inverseTableWide_check (k : Fin 3) :
    (List.range 301).all (fun m ↦ Nat.beq (inverseTableWideRow k m)
      (tableSpreadRow inverseTableLayout (inverseTableRow k m))) = true := by
  fin_cases k <;> cega

/-- The wide rows of the stored table are its rows spread to the wide slots, for every frame
component and every radial row. -/
theorem inverseTableWide_eq (k : Fin 3) {m : ℕ} (hm : m < 301) :
    inverseTableWideRow k m = tableSpreadRow inverseTableLayout (inverseTableRow k m) :=
  Nat.eq_of_beq_eq_true
    (List.all_eq_true.mp (inverseTableWide_check k) m (List.mem_range.mpr hm))

end NavierStokes.Nonuniqueness.Exact.November
