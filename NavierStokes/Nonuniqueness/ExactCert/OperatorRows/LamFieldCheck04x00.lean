/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `0` to `49` of the family `4` of the fields

## Motivation

The literal `opLamF4` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `0` to `49` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 4 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF4_row000` to `opLamF4_row049`: one stored row each is the
  row of the program.
* `opLamF4_rows00`: the same for every row from `0` to `49`.

## Relations

`opLamF4` (`LamField.lean`); `opLamFieldRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `0` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row000 :
    slotLookup (224 * 601) 0 8 opLamF4 0 = opLamFieldRow 4 0 := by
  cega

/-- The stored row `1` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row001 :
    slotLookup (224 * 601) 0 8 opLamF4 1 = opLamFieldRow 4 1 := by
  cega

/-- The stored row `2` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row002 :
    slotLookup (224 * 601) 0 8 opLamF4 2 = opLamFieldRow 4 2 := by
  cega

/-- The stored row `3` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row003 :
    slotLookup (224 * 601) 0 8 opLamF4 3 = opLamFieldRow 4 3 := by
  cega

/-- The stored row `4` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row004 :
    slotLookup (224 * 601) 0 8 opLamF4 4 = opLamFieldRow 4 4 := by
  cega

/-- The stored row `5` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row005 :
    slotLookup (224 * 601) 0 8 opLamF4 5 = opLamFieldRow 4 5 := by
  cega

/-- The stored row `6` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row006 :
    slotLookup (224 * 601) 0 8 opLamF4 6 = opLamFieldRow 4 6 := by
  cega

/-- The stored row `7` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row007 :
    slotLookup (224 * 601) 0 8 opLamF4 7 = opLamFieldRow 4 7 := by
  cega

/-- The stored row `8` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row008 :
    slotLookup (224 * 601) 0 8 opLamF4 8 = opLamFieldRow 4 8 := by
  cega

/-- The stored row `9` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row009 :
    slotLookup (224 * 601) 0 8 opLamF4 9 = opLamFieldRow 4 9 := by
  cega

/-- The stored row `10` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row010 :
    slotLookup (224 * 601) 0 8 opLamF4 10 = opLamFieldRow 4 10 := by
  cega

/-- The stored row `11` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row011 :
    slotLookup (224 * 601) 0 8 opLamF4 11 = opLamFieldRow 4 11 := by
  cega

/-- The stored row `12` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row012 :
    slotLookup (224 * 601) 0 8 opLamF4 12 = opLamFieldRow 4 12 := by
  cega

/-- The stored row `13` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row013 :
    slotLookup (224 * 601) 0 8 opLamF4 13 = opLamFieldRow 4 13 := by
  cega

/-- The stored row `14` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row014 :
    slotLookup (224 * 601) 0 8 opLamF4 14 = opLamFieldRow 4 14 := by
  cega

/-- The stored row `15` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row015 :
    slotLookup (224 * 601) 0 8 opLamF4 15 = opLamFieldRow 4 15 := by
  cega

/-- The stored row `16` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row016 :
    slotLookup (224 * 601) 0 8 opLamF4 16 = opLamFieldRow 4 16 := by
  cega

/-- The stored row `17` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row017 :
    slotLookup (224 * 601) 0 8 opLamF4 17 = opLamFieldRow 4 17 := by
  cega

/-- The stored row `18` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row018 :
    slotLookup (224 * 601) 0 8 opLamF4 18 = opLamFieldRow 4 18 := by
  cega

/-- The stored row `19` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row019 :
    slotLookup (224 * 601) 0 8 opLamF4 19 = opLamFieldRow 4 19 := by
  cega

/-- The stored row `20` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row020 :
    slotLookup (224 * 601) 0 8 opLamF4 20 = opLamFieldRow 4 20 := by
  cega

/-- The stored row `21` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row021 :
    slotLookup (224 * 601) 0 8 opLamF4 21 = opLamFieldRow 4 21 := by
  cega

/-- The stored row `22` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row022 :
    slotLookup (224 * 601) 0 8 opLamF4 22 = opLamFieldRow 4 22 := by
  cega

/-- The stored row `23` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row023 :
    slotLookup (224 * 601) 0 8 opLamF4 23 = opLamFieldRow 4 23 := by
  cega

/-- The stored row `24` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row024 :
    slotLookup (224 * 601) 0 8 opLamF4 24 = opLamFieldRow 4 24 := by
  cega

/-- The stored row `25` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row025 :
    slotLookup (224 * 601) 0 8 opLamF4 25 = opLamFieldRow 4 25 := by
  cega

/-- The stored row `26` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row026 :
    slotLookup (224 * 601) 0 8 opLamF4 26 = opLamFieldRow 4 26 := by
  cega

/-- The stored row `27` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row027 :
    slotLookup (224 * 601) 0 8 opLamF4 27 = opLamFieldRow 4 27 := by
  cega

/-- The stored row `28` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row028 :
    slotLookup (224 * 601) 0 8 opLamF4 28 = opLamFieldRow 4 28 := by
  cega

/-- The stored row `29` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row029 :
    slotLookup (224 * 601) 0 8 opLamF4 29 = opLamFieldRow 4 29 := by
  cega

/-- The stored row `30` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row030 :
    slotLookup (224 * 601) 0 8 opLamF4 30 = opLamFieldRow 4 30 := by
  cega

/-- The stored row `31` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row031 :
    slotLookup (224 * 601) 0 8 opLamF4 31 = opLamFieldRow 4 31 := by
  cega

/-- The stored row `32` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row032 :
    slotLookup (224 * 601) 0 8 opLamF4 32 = opLamFieldRow 4 32 := by
  cega

/-- The stored row `33` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row033 :
    slotLookup (224 * 601) 0 8 opLamF4 33 = opLamFieldRow 4 33 := by
  cega

/-- The stored row `34` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row034 :
    slotLookup (224 * 601) 0 8 opLamF4 34 = opLamFieldRow 4 34 := by
  cega

/-- The stored row `35` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row035 :
    slotLookup (224 * 601) 0 8 opLamF4 35 = opLamFieldRow 4 35 := by
  cega

/-- The stored row `36` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row036 :
    slotLookup (224 * 601) 0 8 opLamF4 36 = opLamFieldRow 4 36 := by
  cega

/-- The stored row `37` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row037 :
    slotLookup (224 * 601) 0 8 opLamF4 37 = opLamFieldRow 4 37 := by
  cega

/-- The stored row `38` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row038 :
    slotLookup (224 * 601) 0 8 opLamF4 38 = opLamFieldRow 4 38 := by
  cega

/-- The stored row `39` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row039 :
    slotLookup (224 * 601) 0 8 opLamF4 39 = opLamFieldRow 4 39 := by
  cega

/-- The stored row `40` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row040 :
    slotLookup (224 * 601) 0 8 opLamF4 40 = opLamFieldRow 4 40 := by
  cega

/-- The stored row `41` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row041 :
    slotLookup (224 * 601) 0 8 opLamF4 41 = opLamFieldRow 4 41 := by
  cega

/-- The stored row `42` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row042 :
    slotLookup (224 * 601) 0 8 opLamF4 42 = opLamFieldRow 4 42 := by
  cega

/-- The stored row `43` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row043 :
    slotLookup (224 * 601) 0 8 opLamF4 43 = opLamFieldRow 4 43 := by
  cega

/-- The stored row `44` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row044 :
    slotLookup (224 * 601) 0 8 opLamF4 44 = opLamFieldRow 4 44 := by
  cega

/-- The stored row `45` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row045 :
    slotLookup (224 * 601) 0 8 opLamF4 45 = opLamFieldRow 4 45 := by
  cega

/-- The stored row `46` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row046 :
    slotLookup (224 * 601) 0 8 opLamF4 46 = opLamFieldRow 4 46 := by
  cega

/-- The stored row `47` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row047 :
    slotLookup (224 * 601) 0 8 opLamF4 47 = opLamFieldRow 4 47 := by
  cega

/-- The stored row `48` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row048 :
    slotLookup (224 * 601) 0 8 opLamF4 48 = opLamFieldRow 4 48 := by
  cega

/-- The stored row `49` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row049 :
    slotLookup (224 * 601) 0 8 opLamF4 49 = opLamFieldRow 4 49 := by
  cega

/-- The stored rows `0` to `49` of the family `4` of the fields are the rows of the
program. -/
theorem opLamF4_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 opLamF4 l = opLamFieldRow 4 l := by
  interval_cases l
  exacts [opLamF4_row000, opLamF4_row001, opLamF4_row002, opLamF4_row003, opLamF4_row004,
    opLamF4_row005, opLamF4_row006, opLamF4_row007, opLamF4_row008, opLamF4_row009,
    opLamF4_row010, opLamF4_row011, opLamF4_row012, opLamF4_row013, opLamF4_row014,
    opLamF4_row015, opLamF4_row016, opLamF4_row017, opLamF4_row018, opLamF4_row019,
    opLamF4_row020, opLamF4_row021, opLamF4_row022, opLamF4_row023, opLamF4_row024,
    opLamF4_row025, opLamF4_row026, opLamF4_row027, opLamF4_row028, opLamF4_row029,
    opLamF4_row030, opLamF4_row031, opLamF4_row032, opLamF4_row033, opLamF4_row034,
    opLamF4_row035, opLamF4_row036, opLamF4_row037, opLamF4_row038, opLamF4_row039,
    opLamF4_row040, opLamF4_row041, opLamF4_row042, opLamF4_row043, opLamF4_row044,
    opLamF4_row045, opLamF4_row046, opLamF4_row047, opLamF4_row048, opLamF4_row049]

end NavierStokes.Nonuniqueness.Exact.November
