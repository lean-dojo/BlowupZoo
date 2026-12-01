/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `0` to `49` of the family `0` of the fields

## Motivation

The literal `opLamF0` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `0` to `49` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 0 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF0_row000` to `opLamF0_row049`: one stored row each is the
  row of the program.
* `opLamF0_rows00`: the same for every row from `0` to `49`.

## Relations

`opLamF0` (`LamField.lean`); `opLamFieldRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `0` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row000 :
    slotLookup (224 * 601) 0 8 opLamF0 0 = opLamFieldRow 0 0 := by
  cega

/-- The stored row `1` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row001 :
    slotLookup (224 * 601) 0 8 opLamF0 1 = opLamFieldRow 0 1 := by
  cega

/-- The stored row `2` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row002 :
    slotLookup (224 * 601) 0 8 opLamF0 2 = opLamFieldRow 0 2 := by
  cega

/-- The stored row `3` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row003 :
    slotLookup (224 * 601) 0 8 opLamF0 3 = opLamFieldRow 0 3 := by
  cega

/-- The stored row `4` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row004 :
    slotLookup (224 * 601) 0 8 opLamF0 4 = opLamFieldRow 0 4 := by
  cega

/-- The stored row `5` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row005 :
    slotLookup (224 * 601) 0 8 opLamF0 5 = opLamFieldRow 0 5 := by
  cega

/-- The stored row `6` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row006 :
    slotLookup (224 * 601) 0 8 opLamF0 6 = opLamFieldRow 0 6 := by
  cega

/-- The stored row `7` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row007 :
    slotLookup (224 * 601) 0 8 opLamF0 7 = opLamFieldRow 0 7 := by
  cega

/-- The stored row `8` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row008 :
    slotLookup (224 * 601) 0 8 opLamF0 8 = opLamFieldRow 0 8 := by
  cega

/-- The stored row `9` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row009 :
    slotLookup (224 * 601) 0 8 opLamF0 9 = opLamFieldRow 0 9 := by
  cega

/-- The stored row `10` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row010 :
    slotLookup (224 * 601) 0 8 opLamF0 10 = opLamFieldRow 0 10 := by
  cega

/-- The stored row `11` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row011 :
    slotLookup (224 * 601) 0 8 opLamF0 11 = opLamFieldRow 0 11 := by
  cega

/-- The stored row `12` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row012 :
    slotLookup (224 * 601) 0 8 opLamF0 12 = opLamFieldRow 0 12 := by
  cega

/-- The stored row `13` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row013 :
    slotLookup (224 * 601) 0 8 opLamF0 13 = opLamFieldRow 0 13 := by
  cega

/-- The stored row `14` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row014 :
    slotLookup (224 * 601) 0 8 opLamF0 14 = opLamFieldRow 0 14 := by
  cega

/-- The stored row `15` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row015 :
    slotLookup (224 * 601) 0 8 opLamF0 15 = opLamFieldRow 0 15 := by
  cega

/-- The stored row `16` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row016 :
    slotLookup (224 * 601) 0 8 opLamF0 16 = opLamFieldRow 0 16 := by
  cega

/-- The stored row `17` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row017 :
    slotLookup (224 * 601) 0 8 opLamF0 17 = opLamFieldRow 0 17 := by
  cega

/-- The stored row `18` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row018 :
    slotLookup (224 * 601) 0 8 opLamF0 18 = opLamFieldRow 0 18 := by
  cega

/-- The stored row `19` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row019 :
    slotLookup (224 * 601) 0 8 opLamF0 19 = opLamFieldRow 0 19 := by
  cega

/-- The stored row `20` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row020 :
    slotLookup (224 * 601) 0 8 opLamF0 20 = opLamFieldRow 0 20 := by
  cega

/-- The stored row `21` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row021 :
    slotLookup (224 * 601) 0 8 opLamF0 21 = opLamFieldRow 0 21 := by
  cega

/-- The stored row `22` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row022 :
    slotLookup (224 * 601) 0 8 opLamF0 22 = opLamFieldRow 0 22 := by
  cega

/-- The stored row `23` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row023 :
    slotLookup (224 * 601) 0 8 opLamF0 23 = opLamFieldRow 0 23 := by
  cega

/-- The stored row `24` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row024 :
    slotLookup (224 * 601) 0 8 opLamF0 24 = opLamFieldRow 0 24 := by
  cega

/-- The stored row `25` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row025 :
    slotLookup (224 * 601) 0 8 opLamF0 25 = opLamFieldRow 0 25 := by
  cega

/-- The stored row `26` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row026 :
    slotLookup (224 * 601) 0 8 opLamF0 26 = opLamFieldRow 0 26 := by
  cega

/-- The stored row `27` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row027 :
    slotLookup (224 * 601) 0 8 opLamF0 27 = opLamFieldRow 0 27 := by
  cega

/-- The stored row `28` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row028 :
    slotLookup (224 * 601) 0 8 opLamF0 28 = opLamFieldRow 0 28 := by
  cega

/-- The stored row `29` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row029 :
    slotLookup (224 * 601) 0 8 opLamF0 29 = opLamFieldRow 0 29 := by
  cega

/-- The stored row `30` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row030 :
    slotLookup (224 * 601) 0 8 opLamF0 30 = opLamFieldRow 0 30 := by
  cega

/-- The stored row `31` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row031 :
    slotLookup (224 * 601) 0 8 opLamF0 31 = opLamFieldRow 0 31 := by
  cega

/-- The stored row `32` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row032 :
    slotLookup (224 * 601) 0 8 opLamF0 32 = opLamFieldRow 0 32 := by
  cega

/-- The stored row `33` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row033 :
    slotLookup (224 * 601) 0 8 opLamF0 33 = opLamFieldRow 0 33 := by
  cega

/-- The stored row `34` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row034 :
    slotLookup (224 * 601) 0 8 opLamF0 34 = opLamFieldRow 0 34 := by
  cega

/-- The stored row `35` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row035 :
    slotLookup (224 * 601) 0 8 opLamF0 35 = opLamFieldRow 0 35 := by
  cega

/-- The stored row `36` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row036 :
    slotLookup (224 * 601) 0 8 opLamF0 36 = opLamFieldRow 0 36 := by
  cega

/-- The stored row `37` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row037 :
    slotLookup (224 * 601) 0 8 opLamF0 37 = opLamFieldRow 0 37 := by
  cega

/-- The stored row `38` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row038 :
    slotLookup (224 * 601) 0 8 opLamF0 38 = opLamFieldRow 0 38 := by
  cega

/-- The stored row `39` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row039 :
    slotLookup (224 * 601) 0 8 opLamF0 39 = opLamFieldRow 0 39 := by
  cega

/-- The stored row `40` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row040 :
    slotLookup (224 * 601) 0 8 opLamF0 40 = opLamFieldRow 0 40 := by
  cega

/-- The stored row `41` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row041 :
    slotLookup (224 * 601) 0 8 opLamF0 41 = opLamFieldRow 0 41 := by
  cega

/-- The stored row `42` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row042 :
    slotLookup (224 * 601) 0 8 opLamF0 42 = opLamFieldRow 0 42 := by
  cega

/-- The stored row `43` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row043 :
    slotLookup (224 * 601) 0 8 opLamF0 43 = opLamFieldRow 0 43 := by
  cega

/-- The stored row `44` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row044 :
    slotLookup (224 * 601) 0 8 opLamF0 44 = opLamFieldRow 0 44 := by
  cega

/-- The stored row `45` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row045 :
    slotLookup (224 * 601) 0 8 opLamF0 45 = opLamFieldRow 0 45 := by
  cega

/-- The stored row `46` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row046 :
    slotLookup (224 * 601) 0 8 opLamF0 46 = opLamFieldRow 0 46 := by
  cega

/-- The stored row `47` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row047 :
    slotLookup (224 * 601) 0 8 opLamF0 47 = opLamFieldRow 0 47 := by
  cega

/-- The stored row `48` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row048 :
    slotLookup (224 * 601) 0 8 opLamF0 48 = opLamFieldRow 0 48 := by
  cega

/-- The stored row `49` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row049 :
    slotLookup (224 * 601) 0 8 opLamF0 49 = opLamFieldRow 0 49 := by
  cega

/-- The stored rows `0` to `49` of the family `0` of the fields are the rows of the
program. -/
theorem opLamF0_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 opLamF0 l = opLamFieldRow 0 l := by
  interval_cases l
  exacts [opLamF0_row000, opLamF0_row001, opLamF0_row002, opLamF0_row003, opLamF0_row004,
    opLamF0_row005, opLamF0_row006, opLamF0_row007, opLamF0_row008, opLamF0_row009,
    opLamF0_row010, opLamF0_row011, opLamF0_row012, opLamF0_row013, opLamF0_row014,
    opLamF0_row015, opLamF0_row016, opLamF0_row017, opLamF0_row018, opLamF0_row019,
    opLamF0_row020, opLamF0_row021, opLamF0_row022, opLamF0_row023, opLamF0_row024,
    opLamF0_row025, opLamF0_row026, opLamF0_row027, opLamF0_row028, opLamF0_row029,
    opLamF0_row030, opLamF0_row031, opLamF0_row032, opLamF0_row033, opLamF0_row034,
    opLamF0_row035, opLamF0_row036, opLamF0_row037, opLamF0_row038, opLamF0_row039,
    opLamF0_row040, opLamF0_row041, opLamF0_row042, opLamF0_row043, opLamF0_row044,
    opLamF0_row045, opLamF0_row046, opLamF0_row047, opLamF0_row048, opLamF0_row049]

end NavierStokes.Nonuniqueness.Exact.November
