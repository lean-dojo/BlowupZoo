/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `0` to `49` of the family `3` of the fields

## Motivation

The literal `opLamF3` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `0` to `49` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 3 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF3_row000` to `opLamF3_row049`: one stored row each is the
  row of the program.
* `opLamF3_rows00`: the same for every row from `0` to `49`.

## Relations

`opLamF3` (`LamField.lean`); `opLamFieldRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `0` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row000 :
    slotLookup (224 * 601) 0 8 opLamF3 0 = opLamFieldRow 3 0 := by
  cega

/-- The stored row `1` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row001 :
    slotLookup (224 * 601) 0 8 opLamF3 1 = opLamFieldRow 3 1 := by
  cega

/-- The stored row `2` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row002 :
    slotLookup (224 * 601) 0 8 opLamF3 2 = opLamFieldRow 3 2 := by
  cega

/-- The stored row `3` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row003 :
    slotLookup (224 * 601) 0 8 opLamF3 3 = opLamFieldRow 3 3 := by
  cega

/-- The stored row `4` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row004 :
    slotLookup (224 * 601) 0 8 opLamF3 4 = opLamFieldRow 3 4 := by
  cega

/-- The stored row `5` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row005 :
    slotLookup (224 * 601) 0 8 opLamF3 5 = opLamFieldRow 3 5 := by
  cega

/-- The stored row `6` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row006 :
    slotLookup (224 * 601) 0 8 opLamF3 6 = opLamFieldRow 3 6 := by
  cega

/-- The stored row `7` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row007 :
    slotLookup (224 * 601) 0 8 opLamF3 7 = opLamFieldRow 3 7 := by
  cega

/-- The stored row `8` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row008 :
    slotLookup (224 * 601) 0 8 opLamF3 8 = opLamFieldRow 3 8 := by
  cega

/-- The stored row `9` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row009 :
    slotLookup (224 * 601) 0 8 opLamF3 9 = opLamFieldRow 3 9 := by
  cega

/-- The stored row `10` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row010 :
    slotLookup (224 * 601) 0 8 opLamF3 10 = opLamFieldRow 3 10 := by
  cega

/-- The stored row `11` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row011 :
    slotLookup (224 * 601) 0 8 opLamF3 11 = opLamFieldRow 3 11 := by
  cega

/-- The stored row `12` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row012 :
    slotLookup (224 * 601) 0 8 opLamF3 12 = opLamFieldRow 3 12 := by
  cega

/-- The stored row `13` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row013 :
    slotLookup (224 * 601) 0 8 opLamF3 13 = opLamFieldRow 3 13 := by
  cega

/-- The stored row `14` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row014 :
    slotLookup (224 * 601) 0 8 opLamF3 14 = opLamFieldRow 3 14 := by
  cega

/-- The stored row `15` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row015 :
    slotLookup (224 * 601) 0 8 opLamF3 15 = opLamFieldRow 3 15 := by
  cega

/-- The stored row `16` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row016 :
    slotLookup (224 * 601) 0 8 opLamF3 16 = opLamFieldRow 3 16 := by
  cega

/-- The stored row `17` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row017 :
    slotLookup (224 * 601) 0 8 opLamF3 17 = opLamFieldRow 3 17 := by
  cega

/-- The stored row `18` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row018 :
    slotLookup (224 * 601) 0 8 opLamF3 18 = opLamFieldRow 3 18 := by
  cega

/-- The stored row `19` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row019 :
    slotLookup (224 * 601) 0 8 opLamF3 19 = opLamFieldRow 3 19 := by
  cega

/-- The stored row `20` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row020 :
    slotLookup (224 * 601) 0 8 opLamF3 20 = opLamFieldRow 3 20 := by
  cega

/-- The stored row `21` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row021 :
    slotLookup (224 * 601) 0 8 opLamF3 21 = opLamFieldRow 3 21 := by
  cega

/-- The stored row `22` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row022 :
    slotLookup (224 * 601) 0 8 opLamF3 22 = opLamFieldRow 3 22 := by
  cega

/-- The stored row `23` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row023 :
    slotLookup (224 * 601) 0 8 opLamF3 23 = opLamFieldRow 3 23 := by
  cega

/-- The stored row `24` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row024 :
    slotLookup (224 * 601) 0 8 opLamF3 24 = opLamFieldRow 3 24 := by
  cega

/-- The stored row `25` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row025 :
    slotLookup (224 * 601) 0 8 opLamF3 25 = opLamFieldRow 3 25 := by
  cega

/-- The stored row `26` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row026 :
    slotLookup (224 * 601) 0 8 opLamF3 26 = opLamFieldRow 3 26 := by
  cega

/-- The stored row `27` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row027 :
    slotLookup (224 * 601) 0 8 opLamF3 27 = opLamFieldRow 3 27 := by
  cega

/-- The stored row `28` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row028 :
    slotLookup (224 * 601) 0 8 opLamF3 28 = opLamFieldRow 3 28 := by
  cega

/-- The stored row `29` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row029 :
    slotLookup (224 * 601) 0 8 opLamF3 29 = opLamFieldRow 3 29 := by
  cega

/-- The stored row `30` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row030 :
    slotLookup (224 * 601) 0 8 opLamF3 30 = opLamFieldRow 3 30 := by
  cega

/-- The stored row `31` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row031 :
    slotLookup (224 * 601) 0 8 opLamF3 31 = opLamFieldRow 3 31 := by
  cega

/-- The stored row `32` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row032 :
    slotLookup (224 * 601) 0 8 opLamF3 32 = opLamFieldRow 3 32 := by
  cega

/-- The stored row `33` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row033 :
    slotLookup (224 * 601) 0 8 opLamF3 33 = opLamFieldRow 3 33 := by
  cega

/-- The stored row `34` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row034 :
    slotLookup (224 * 601) 0 8 opLamF3 34 = opLamFieldRow 3 34 := by
  cega

/-- The stored row `35` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row035 :
    slotLookup (224 * 601) 0 8 opLamF3 35 = opLamFieldRow 3 35 := by
  cega

/-- The stored row `36` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row036 :
    slotLookup (224 * 601) 0 8 opLamF3 36 = opLamFieldRow 3 36 := by
  cega

/-- The stored row `37` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row037 :
    slotLookup (224 * 601) 0 8 opLamF3 37 = opLamFieldRow 3 37 := by
  cega

/-- The stored row `38` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row038 :
    slotLookup (224 * 601) 0 8 opLamF3 38 = opLamFieldRow 3 38 := by
  cega

/-- The stored row `39` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row039 :
    slotLookup (224 * 601) 0 8 opLamF3 39 = opLamFieldRow 3 39 := by
  cega

/-- The stored row `40` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row040 :
    slotLookup (224 * 601) 0 8 opLamF3 40 = opLamFieldRow 3 40 := by
  cega

/-- The stored row `41` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row041 :
    slotLookup (224 * 601) 0 8 opLamF3 41 = opLamFieldRow 3 41 := by
  cega

/-- The stored row `42` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row042 :
    slotLookup (224 * 601) 0 8 opLamF3 42 = opLamFieldRow 3 42 := by
  cega

/-- The stored row `43` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row043 :
    slotLookup (224 * 601) 0 8 opLamF3 43 = opLamFieldRow 3 43 := by
  cega

/-- The stored row `44` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row044 :
    slotLookup (224 * 601) 0 8 opLamF3 44 = opLamFieldRow 3 44 := by
  cega

/-- The stored row `45` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row045 :
    slotLookup (224 * 601) 0 8 opLamF3 45 = opLamFieldRow 3 45 := by
  cega

/-- The stored row `46` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row046 :
    slotLookup (224 * 601) 0 8 opLamF3 46 = opLamFieldRow 3 46 := by
  cega

/-- The stored row `47` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row047 :
    slotLookup (224 * 601) 0 8 opLamF3 47 = opLamFieldRow 3 47 := by
  cega

/-- The stored row `48` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row048 :
    slotLookup (224 * 601) 0 8 opLamF3 48 = opLamFieldRow 3 48 := by
  cega

/-- The stored row `49` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row049 :
    slotLookup (224 * 601) 0 8 opLamF3 49 = opLamFieldRow 3 49 := by
  cega

/-- The stored rows `0` to `49` of the family `3` of the fields are the rows of the
program. -/
theorem opLamF3_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 opLamF3 l = opLamFieldRow 3 l := by
  interval_cases l
  exacts [opLamF3_row000, opLamF3_row001, opLamF3_row002, opLamF3_row003, opLamF3_row004,
    opLamF3_row005, opLamF3_row006, opLamF3_row007, opLamF3_row008, opLamF3_row009,
    opLamF3_row010, opLamF3_row011, opLamF3_row012, opLamF3_row013, opLamF3_row014,
    opLamF3_row015, opLamF3_row016, opLamF3_row017, opLamF3_row018, opLamF3_row019,
    opLamF3_row020, opLamF3_row021, opLamF3_row022, opLamF3_row023, opLamF3_row024,
    opLamF3_row025, opLamF3_row026, opLamF3_row027, opLamF3_row028, opLamF3_row029,
    opLamF3_row030, opLamF3_row031, opLamF3_row032, opLamF3_row033, opLamF3_row034,
    opLamF3_row035, opLamF3_row036, opLamF3_row037, opLamF3_row038, opLamF3_row039,
    opLamF3_row040, opLamF3_row041, opLamF3_row042, opLamF3_row043, opLamF3_row044,
    opLamF3_row045, opLamF3_row046, opLamF3_row047, opLamF3_row048, opLamF3_row049]

end NavierStokes.Nonuniqueness.Exact.November
