/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field0
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field1
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field2
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field3
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field4
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field5
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field6
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field7
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field8
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field9
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field10
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field11
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field12
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field13
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field14
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field15
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field16
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.Field17
import Mathlib.Tactic.FinCases

/-!
# The values of the exterior program of the stored table of the inverse residuals

## Motivation

The part outside the ball of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs,
for each of the `18` stored table fields, a bound of its energy outside the ball of radius `32`.
The exterior program returns one integer for each field and frame component. What are the `54`
integers?

## The idea

The field modules hold the values as literals, each with its kernel check. This module puts them
into one table and states the checks for every field and component at once.

## Main results

* `inverseExtTable`: the `54` literals, by field and component.
* `toNat_tableExtValue_inverseTable` (one example, the stored table): the nonnegative part of
  `tableExtValue exteriorLiterals inverseTableLayout inverseTableRow c k` is `inverseExtTable c k`.
* `tableExtValue_inverseTable_le` (one example, the stored table): the program is at most the
  table.

## Relations

`tableExtValue` (`Exact/InverseResidual/TableExteriorPrograms.lean`), the modules `Field{c}` of
this folder, level 8's `exteriorLiterals`. Level 8's twin is `FiniteRank.extValue_eq_table`
(`Profile/FiniteRank/ExteriorValues.lean`).

## What stays open

Nothing for the table. That `tableExtValue` bounds the energy outside the ball, for every layout
with a positive coefficient width, is `tableExterior_form_le`
(`Exact/InverseResidual/TableExteriorBound.lean`); the bounds of the 18 fields are in
`Bound.lean`, and what they give for (4.77) in `Reduction.lean` and `FinalUniform.lean`.
Written by `Computation/Exact/generate-residual-outside.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (exteriorLiterals)
open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The nonnegative parts of the values of the exterior program of the stored table of the
inverse residuals, by field `c < 18` and frame component `k < 3`. -/
def inverseExtTable : Fin 18 → Fin 3 → ℕ := ![
  ![inverseExtLitC0K0, inverseExtLitC0K1, inverseExtLitC0K2],
  ![inverseExtLitC1K0, inverseExtLitC1K1, inverseExtLitC1K2],
  ![inverseExtLitC2K0, inverseExtLitC2K1, inverseExtLitC2K2],
  ![inverseExtLitC3K0, inverseExtLitC3K1, inverseExtLitC3K2],
  ![inverseExtLitC4K0, inverseExtLitC4K1, inverseExtLitC4K2],
  ![inverseExtLitC5K0, inverseExtLitC5K1, inverseExtLitC5K2],
  ![inverseExtLitC6K0, inverseExtLitC6K1, inverseExtLitC6K2],
  ![inverseExtLitC7K0, inverseExtLitC7K1, inverseExtLitC7K2],
  ![inverseExtLitC8K0, inverseExtLitC8K1, inverseExtLitC8K2],
  ![inverseExtLitC9K0, inverseExtLitC9K1, inverseExtLitC9K2],
  ![inverseExtLitC10K0, inverseExtLitC10K1, inverseExtLitC10K2],
  ![inverseExtLitC11K0, inverseExtLitC11K1, inverseExtLitC11K2],
  ![inverseExtLitC12K0, inverseExtLitC12K1, inverseExtLitC12K2],
  ![inverseExtLitC13K0, inverseExtLitC13K1, inverseExtLitC13K2],
  ![inverseExtLitC14K0, inverseExtLitC14K1, inverseExtLitC14K2],
  ![inverseExtLitC15K0, inverseExtLitC15K1, inverseExtLitC15K2],
  ![inverseExtLitC16K0, inverseExtLitC16K1, inverseExtLitC16K2],
  ![inverseExtLitC17K0, inverseExtLitC17K1, inverseExtLitC17K2]]

/-- **The exterior program of the stored table, all fields and components**: the nonnegative
part of its value is the entry of `inverseExtTable`. The `54` cases are the kernel checks of the
field modules. -/
theorem toNat_tableExtValue_inverseTable (c : Fin 18) (k : Fin 3) :
    Int.toNat (tableExtValue exteriorLiterals inverseTableLayout inverseTableRow c k) =
      inverseExtTable c k := by
  fin_cases c <;> fin_cases k
  exacts [inverseExtC0K0, inverseExtC0K1, inverseExtC0K2, inverseExtC1K0,
    inverseExtC1K1, inverseExtC1K2, inverseExtC2K0, inverseExtC2K1,
    inverseExtC2K2, inverseExtC3K0, inverseExtC3K1, inverseExtC3K2,
    inverseExtC4K0, inverseExtC4K1, inverseExtC4K2, inverseExtC5K0,
    inverseExtC5K1, inverseExtC5K2, inverseExtC6K0, inverseExtC6K1,
    inverseExtC6K2, inverseExtC7K0, inverseExtC7K1, inverseExtC7K2,
    inverseExtC8K0, inverseExtC8K1, inverseExtC8K2, inverseExtC9K0,
    inverseExtC9K1, inverseExtC9K2, inverseExtC10K0, inverseExtC10K1,
    inverseExtC10K2, inverseExtC11K0, inverseExtC11K1, inverseExtC11K2,
    inverseExtC12K0, inverseExtC12K1, inverseExtC12K2, inverseExtC13K0,
    inverseExtC13K1, inverseExtC13K2, inverseExtC14K0, inverseExtC14K1,
    inverseExtC14K2, inverseExtC15K0, inverseExtC15K1, inverseExtC15K2,
    inverseExtC16K0, inverseExtC16K1, inverseExtC16K2, inverseExtC17K0,
    inverseExtC17K1, inverseExtC17K2]

/-- **The exterior program of the stored table is at most its table**, for every field and
component. This is the form in which a bound of the energy outside the ball uses the values. -/
theorem tableExtValue_inverseTable_le (c : Fin 18) (k : Fin 3) :
    tableExtValue exteriorLiterals inverseTableLayout inverseTableRow c k ≤
      (inverseExtTable c k : ℤ) := by
  have h := Int.self_le_toNat
    (tableExtValue exteriorLiterals inverseTableLayout inverseTableRow c k)
  rwa [toNat_tableExtValue_inverseTable c k] at h

end NavierStokes.Nonuniqueness.Exact.November
