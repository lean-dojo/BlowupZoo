/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.RowKernel
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.StoredRowSizes

/-!
# The sizes of the stored angular rows

## Motivation

The distance of a series of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
from its exact value, in the sum of absolute values, is the distance of its scalars times the
sum of the absolute values of a stored angular row. How large are these sums, and how large is
an entry?

## The idea

The kernel tests every stored row of the thirteen families of the fields and of the seven of
the profile with `storedSizeCheck`: every entry fits `100` bits, and the sum of the absolute
values of the entries is at most the cap of its family. The caps are the next power of two
above the largest sum of a family, read off the stored rows by the interpreter; a cap that
were too small would fail the check.

## Main results

One example (the November data).

* `opLamFCap`, `opLamPCap`: the caps, on the grid `2^-80`.
* `opLamF_sizes`, `opLamP_sizes`: the two kernel checks.
* `opLamF_size`, `opLamP_size`: every entry of a stored row is at most `2^99` in absolute
  value and the sum of the absolute values is at most the cap, for every family and column.

## Relations

`storedSizeCheck`, `storedSizeCheck_spec` (`Exact/InverseResidual/StoredRowSizes.lean`); the
literals `opLamF`, `opLamP` (`LamField.lean`, `RowKernel.lean`).

## What stays open

Nothing in this module.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The cap of the sums of absolute values of the stored rows of the family `κ` of the fields,
on the grid `2^-80`. -/
def opLamFCap (κ : ℕ) : ℕ :=
  Nat.pow 2 (List.getD [81, 88, 97, 77, 78, 86, 81, 89, 89, 98, 81, 81, 89] κ 0)

/-- The cap of the sums of absolute values of the stored rows of the family `f` of the profile,
on the grid `2^-80`. -/
def opLamPCap (f : ℕ) : ℕ := Nat.pow 2 (List.getD [81, 89, 78, 79, 81, 90, 90] f 0)

/-- Every stored angular row of the fields passes the size test: a kernel check. -/
theorem opLamF_sizes :
    natAll 13 (fun κ ↦ natAll 150 fun l ↦ storedSizeCheck 224 601 100 (opLamFCap κ)
      (slotLookup (224 * 601) 0 8 (opLamF κ) l)) = true := by
  cega

/-- Every stored angular row of the profile passes the size test: a kernel check. -/
theorem opLamP_sizes :
    natAll 7 (fun f ↦ natAll 350 fun l ↦ storedSizeCheck 224 1401 100 (opLamPCap f)
      (slotLookup (224 * 1401) 0 9 (opLamP f) l)) = true := by
  cega

/-- **The size of a stored angular row of the fields**, for the 13 families and the 150
columns: every entry is at most `2^99` in absolute value, and the sum of the absolute values
is at most the cap of the family. -/
theorem opLamF_size {κ l : ℕ} (hκ : κ < 13) (hl : l < 150) :
    (∀ q < 601, |signedSlot 224 q (slotLookup (224 * 601) 0 8 (opLamF κ) l)| ≤ 2 ^ 99) ∧
      ∑ q ∈ Finset.range 601, |signedSlot 224 q (slotLookup (224 * 601) 0 8 (opLamF κ) l)| ≤
        (opLamFCap κ : ℤ) :=
  storedSizeCheck_spec (by rw [slotLookup_eq]; exact slot_lt _ _ _) (by norm_num)
    (by norm_num) (by norm_num) (natAll_spec (natAll_spec opLamF_sizes hκ) hl)

/-- **The size of a stored angular row of the profile**, for the 7 families and the 350
columns: every entry is at most `2^99` in absolute value, and the sum of the absolute values
is at most the cap of the family. -/
theorem opLamP_size {f l : ℕ} (hf : f < 7) (hl : l < 350) :
    (∀ q < 1401, |signedSlot 224 q (slotLookup (224 * 1401) 0 9 (opLamP f) l)| ≤ 2 ^ 99) ∧
      ∑ q ∈ Finset.range 1401,
          |signedSlot 224 q (slotLookup (224 * 1401) 0 9 (opLamP f) l)| ≤
        (opLamPCap f : ℤ) :=
  storedSizeCheck_spec (by rw [slotLookup_eq]; exact slot_lt _ _ _) (by norm_num)
    (by norm_num) (by norm_num) (natAll_spec (natAll_spec opLamP_sizes hf) hl)

end NavierStokes.Nonuniqueness.Exact.November
