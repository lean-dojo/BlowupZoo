/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.Press
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.PressureWordRows

/-!
# The stored pressure rows hold the pressure words of the even inverse field `16`

## Motivation

The literal `opPressLit` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are the slots of the field `16` in its 300 rows the numbers of
the authors' file?

## The idea

The kernel decodes each of the 45000 words of the pressure array of the file and compares it
with its slot: the word is finite, it lies on the grid `2^103`, and the slot `2400 + l` of
the row `m` is its numerator (`pressWordsCheck`).

## Main results

One example (field `16` of the November data).

* `opPress_check16`: the check passes.

## Relations

`pressWordsCheck` (`Exact/InverseResidual/PressureWordRows.lean`), `opPressLit` (`Press.lean`),
`Data.InverseEven.field` (`Exact/Data/InverseEven.lean`). `PressWords.lean` collects the 18
fields.

## What stays open

Nothing in this module.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The slots `2400` to `2549` of the 300 stored pressure rows hold the exact
numerators on the grid `2^103` of the pressure words of the field `16`: a kernel check. -/
theorem opPress_check16 :
    pressWordsCheck 186 103 300 150 2400 (Data.InverseEven.field 16)
      (fun m ↦ slotLookup (186 * 2700) 0 9 opPressLit m) = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
