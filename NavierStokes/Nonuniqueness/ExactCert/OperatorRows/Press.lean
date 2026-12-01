/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.NovemberOperator
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating the stored rows.
meta import NavierStokes.Nonuniqueness.Exact.InverseResidual.NovemberOperator -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The pressure rows of the even inverse fields

## Motivation

The row program of the operator family of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
needs the stored pressure of the 18 even inverse fields; it takes the opposite sign, which is
the pressure of the operator fields. Where are its rows stored?

## The idea

One literal: the 300 rows `opPressRow m`, each with the 18 fields side by side in 150 signed
slots of 186 bits, the numerators on the grid `2^103` of the stored pressure words. It is
computed by compiled code when this module is elaborated.

## Main results

Definitions only (one example, the November data).

* `opPressLit`: the literal.

## Relations

`opPressRow` (`Exact/InverseResidual/NovemberOperator.lean`) reads the words of
`Data.InverseEven.field j`. The record `operatorKernelOf` reads the literal.

## What stays open

Nothing is proved here; this module only stores the rows. That every stored slot is the
numerator of its word, and that the word lies on the grid, are the kernel checks
`opPress_check00` to `opPress_check17`, collected in `opPress_value` of `PressWords.lean`.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The 300 rows of the stored pressure of the 18 fields, 2700 slots of `186` bits each. -/
def opPressLit : ℕ := nat_literal% (packSlots (186 * 2700) 300 opPressRow)

end NavierStokes.Nonuniqueness.Exact.November
