/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField
public import Upstream.SymLean.Numerics.StoredRowChecks

/-!
# The stored angular rows `0` to `149` of the family `11` of the fields

## Motivation

The literal `opLamF11` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `0` to `149` the rows of the program?

## The idea

The rows `opLamFieldRow 11 l` of this family have at most three entries. The kernel computes
them and compares each with the stored row, read by `slotLookup`, in one declaration.

## Main results

One example (the November data).

* `opLamF11_block00`: the comparison of the rows `0` to `149` passes.
* `opLamF11_rows00`: every stored row from `0` to `149` is the row of the program.

## Relations

`opLamF11` (`LamField.lean`); `opLamFieldRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The comparison of the stored rows `0` to `149` of the family `11` of the fields
with the rows of the program passes: a kernel check. -/
theorem opLamF11_block00 :
    natAll 150 (fun i ↦ Nat.beq (slotLookup (224 * 601) 0 8 opLamF11 (0 + i))
      (opLamFieldRow 11 (0 + i))) = true := by
  cega

/-- The stored rows `0` to `149` of the family `11` of the fields are the rows of the
program. -/
theorem opLamF11_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 opLamF11 l = opLamFieldRow 11 l :=
  slotLookup_eq_of_natAll opLamF11_block00 h0 (by omega)

end NavierStokes.Nonuniqueness.Exact.November
