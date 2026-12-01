/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableRowPrograms
public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The stored table of the inverse residuals

## Motivation

The certificate of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) splits every
residual of the `18` even inverse fields with a field `P_j` given by a table. Which table is
stored?

## The idea

For the frame component `k` the row `m` of `inverseTableRow k` holds the coefficient of
`cos (2mβ) Θ_{k,l}(θ)` of the field `j` in the signed slot `150 j + l` of width `34`, as an
integer on the grid `2 ^ (-40)`; `m ≤ 300`, `l < 150`, `Θ_{0,l} = cos 2lθ`,
`Θ_{1,l} = sin 2lθ`, `Θ_{2,l} = sin (2l+1)θ`. The numbers are a rounded float projection of the
operator part of the residuals on these modes. Any table is valid: no proof uses how it was
made, and a poor table only makes the certified numbers large.

## Main results

Definitions only (one example, the stored table).

* `inverseTableLayout`: the layout `⟨18, 34, 40⟩` (fields, slot width, grid).
* `inverseTableRows0`, `inverseTableRows1`, `inverseTableRows2`, `inverseTableRow k m`: the rows.

## Relations

The layout is a `TableLayout` of `Exact/InverseResidual/TableRowPrograms.lean`. Level 8's twin
is `intermediateTableRow` (`Profile/FiniteRank/IntermediateTableData.lean`), with `19` fields,
slots of `25` bits and the grid `2 ^ (-30)`. `Wide.lean` has the same rows in the wide slots that
the programs read, `WideCheck.lean` the check that the two agree.

## What stays open

Nothing here: a definition proves nothing.
Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The layout of the stored table of the inverse residuals: `18` fields, coefficients in
signed slots of `34` bits, on the grid `2 ^ (-40)`. -/
def inverseTableLayout : TableLayout := ⟨18, 34, 40⟩

/-- The radial coefficients. -/
def inverseTableRows0 : Binary64WordTree 301 :=
  hex_rows% 34 2700 (include_str "Data/inverse-table-c0.hex")

/-- The polar coefficients. -/
def inverseTableRows1 : Binary64WordTree 301 :=
  hex_rows% 34 2700 (include_str "Data/inverse-table-c1.hex")

/-- The swirl coefficients. -/
def inverseTableRows2 : Binary64WordTree 301 :=
  hex_rows% 34 2700 (include_str "Data/inverse-table-c2.hex")

/-- The packed row `m` of the component `k`. -/
def inverseTableRow (k : Fin 3) (m : ℕ) : ℕ :=
  cond (Nat.beq k.val 0) (inverseTableRows0.getNat m) <|
  cond (Nat.beq k.val 1) (inverseTableRows1.getNat m) (inverseTableRows2.getNat m)

end NavierStokes.Nonuniqueness.Exact.November
