/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile5
public import Upstream.SymLean.Numerics.StoredRowChecks

/-!
# The stored angular rows `250` to `299` of the family `5` of the profile

## Motivation

The literal `opLamP5` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `250` to `299` the rows of the program?

## The idea

The rows `opLamProfileRow 5 l` of this family have at most three entries. The kernel computes
them and compares each with the stored row, read by `slotLookup`, in one declaration.

## Main results

One example (the November data).

* `opLamP5_block05`: the comparison of the rows `250` to `299` passes.
* `opLamP5_rows05`: every stored row from `250` to `299` is the row of the program.

## Relations

`opLamP5` (`LamProfile5.lean`); `opLamProfileRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The comparison of the stored rows `250` to `299` of the family `5` of the profile
with the rows of the program passes: a kernel check. -/
theorem opLamP5_block05 :
    natAll 50 (fun i ↦ Nat.beq (slotLookup (224 * 1401) 0 9 opLamP5 (250 + i))
      (opLamProfileRow 5 (250 + i))) = true := by
  cega

/-- The stored rows `250` to `299` of the family `5` of the profile are the rows of the
program. -/
theorem opLamP5_rows05 {l : ℕ} (h0 : 250 ≤ l) (h1 : l < 300) :
    slotLookup (224 * 1401) 0 9 opLamP5 l = opLamProfileRow 5 l :=
  slotLookup_eq_of_natAll opLamP5_block05 h0 (by omega)

end NavierStokes.Nonuniqueness.Exact.November
