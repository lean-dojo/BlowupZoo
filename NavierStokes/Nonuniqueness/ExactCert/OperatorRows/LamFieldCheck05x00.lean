/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `0` to `49` of the family `5` of the fields

## Motivation

The literal `opLamF5` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `0` to `49` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 5 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF5_row000` to `opLamF5_row049`: one stored row each is the
  row of the program.
* `opLamF5_rows00`: the same for every row from `0` to `49`.

## Relations

`opLamF5` (`LamField.lean`); `opLamFieldRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `0` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row000 :
    slotLookup (224 * 601) 0 8 opLamF5 0 = opLamFieldRow 5 0 := by
  cega

/-- The stored row `1` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row001 :
    slotLookup (224 * 601) 0 8 opLamF5 1 = opLamFieldRow 5 1 := by
  cega

/-- The stored row `2` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row002 :
    slotLookup (224 * 601) 0 8 opLamF5 2 = opLamFieldRow 5 2 := by
  cega

/-- The stored row `3` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row003 :
    slotLookup (224 * 601) 0 8 opLamF5 3 = opLamFieldRow 5 3 := by
  cega

/-- The stored row `4` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row004 :
    slotLookup (224 * 601) 0 8 opLamF5 4 = opLamFieldRow 5 4 := by
  cega

/-- The stored row `5` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row005 :
    slotLookup (224 * 601) 0 8 opLamF5 5 = opLamFieldRow 5 5 := by
  cega

/-- The stored row `6` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row006 :
    slotLookup (224 * 601) 0 8 opLamF5 6 = opLamFieldRow 5 6 := by
  cega

/-- The stored row `7` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row007 :
    slotLookup (224 * 601) 0 8 opLamF5 7 = opLamFieldRow 5 7 := by
  cega

/-- The stored row `8` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row008 :
    slotLookup (224 * 601) 0 8 opLamF5 8 = opLamFieldRow 5 8 := by
  cega

/-- The stored row `9` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row009 :
    slotLookup (224 * 601) 0 8 opLamF5 9 = opLamFieldRow 5 9 := by
  cega

/-- The stored row `10` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row010 :
    slotLookup (224 * 601) 0 8 opLamF5 10 = opLamFieldRow 5 10 := by
  cega

/-- The stored row `11` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row011 :
    slotLookup (224 * 601) 0 8 opLamF5 11 = opLamFieldRow 5 11 := by
  cega

/-- The stored row `12` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row012 :
    slotLookup (224 * 601) 0 8 opLamF5 12 = opLamFieldRow 5 12 := by
  cega

/-- The stored row `13` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row013 :
    slotLookup (224 * 601) 0 8 opLamF5 13 = opLamFieldRow 5 13 := by
  cega

/-- The stored row `14` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row014 :
    slotLookup (224 * 601) 0 8 opLamF5 14 = opLamFieldRow 5 14 := by
  cega

/-- The stored row `15` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row015 :
    slotLookup (224 * 601) 0 8 opLamF5 15 = opLamFieldRow 5 15 := by
  cega

/-- The stored row `16` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row016 :
    slotLookup (224 * 601) 0 8 opLamF5 16 = opLamFieldRow 5 16 := by
  cega

/-- The stored row `17` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row017 :
    slotLookup (224 * 601) 0 8 opLamF5 17 = opLamFieldRow 5 17 := by
  cega

/-- The stored row `18` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row018 :
    slotLookup (224 * 601) 0 8 opLamF5 18 = opLamFieldRow 5 18 := by
  cega

/-- The stored row `19` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row019 :
    slotLookup (224 * 601) 0 8 opLamF5 19 = opLamFieldRow 5 19 := by
  cega

/-- The stored row `20` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row020 :
    slotLookup (224 * 601) 0 8 opLamF5 20 = opLamFieldRow 5 20 := by
  cega

/-- The stored row `21` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row021 :
    slotLookup (224 * 601) 0 8 opLamF5 21 = opLamFieldRow 5 21 := by
  cega

/-- The stored row `22` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row022 :
    slotLookup (224 * 601) 0 8 opLamF5 22 = opLamFieldRow 5 22 := by
  cega

/-- The stored row `23` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row023 :
    slotLookup (224 * 601) 0 8 opLamF5 23 = opLamFieldRow 5 23 := by
  cega

/-- The stored row `24` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row024 :
    slotLookup (224 * 601) 0 8 opLamF5 24 = opLamFieldRow 5 24 := by
  cega

/-- The stored row `25` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row025 :
    slotLookup (224 * 601) 0 8 opLamF5 25 = opLamFieldRow 5 25 := by
  cega

/-- The stored row `26` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row026 :
    slotLookup (224 * 601) 0 8 opLamF5 26 = opLamFieldRow 5 26 := by
  cega

/-- The stored row `27` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row027 :
    slotLookup (224 * 601) 0 8 opLamF5 27 = opLamFieldRow 5 27 := by
  cega

/-- The stored row `28` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row028 :
    slotLookup (224 * 601) 0 8 opLamF5 28 = opLamFieldRow 5 28 := by
  cega

/-- The stored row `29` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row029 :
    slotLookup (224 * 601) 0 8 opLamF5 29 = opLamFieldRow 5 29 := by
  cega

/-- The stored row `30` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row030 :
    slotLookup (224 * 601) 0 8 opLamF5 30 = opLamFieldRow 5 30 := by
  cega

/-- The stored row `31` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row031 :
    slotLookup (224 * 601) 0 8 opLamF5 31 = opLamFieldRow 5 31 := by
  cega

/-- The stored row `32` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row032 :
    slotLookup (224 * 601) 0 8 opLamF5 32 = opLamFieldRow 5 32 := by
  cega

/-- The stored row `33` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row033 :
    slotLookup (224 * 601) 0 8 opLamF5 33 = opLamFieldRow 5 33 := by
  cega

/-- The stored row `34` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row034 :
    slotLookup (224 * 601) 0 8 opLamF5 34 = opLamFieldRow 5 34 := by
  cega

/-- The stored row `35` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row035 :
    slotLookup (224 * 601) 0 8 opLamF5 35 = opLamFieldRow 5 35 := by
  cega

/-- The stored row `36` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row036 :
    slotLookup (224 * 601) 0 8 opLamF5 36 = opLamFieldRow 5 36 := by
  cega

/-- The stored row `37` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row037 :
    slotLookup (224 * 601) 0 8 opLamF5 37 = opLamFieldRow 5 37 := by
  cega

/-- The stored row `38` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row038 :
    slotLookup (224 * 601) 0 8 opLamF5 38 = opLamFieldRow 5 38 := by
  cega

/-- The stored row `39` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row039 :
    slotLookup (224 * 601) 0 8 opLamF5 39 = opLamFieldRow 5 39 := by
  cega

/-- The stored row `40` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row040 :
    slotLookup (224 * 601) 0 8 opLamF5 40 = opLamFieldRow 5 40 := by
  cega

/-- The stored row `41` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row041 :
    slotLookup (224 * 601) 0 8 opLamF5 41 = opLamFieldRow 5 41 := by
  cega

/-- The stored row `42` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row042 :
    slotLookup (224 * 601) 0 8 opLamF5 42 = opLamFieldRow 5 42 := by
  cega

/-- The stored row `43` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row043 :
    slotLookup (224 * 601) 0 8 opLamF5 43 = opLamFieldRow 5 43 := by
  cega

/-- The stored row `44` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row044 :
    slotLookup (224 * 601) 0 8 opLamF5 44 = opLamFieldRow 5 44 := by
  cega

/-- The stored row `45` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row045 :
    slotLookup (224 * 601) 0 8 opLamF5 45 = opLamFieldRow 5 45 := by
  cega

/-- The stored row `46` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row046 :
    slotLookup (224 * 601) 0 8 opLamF5 46 = opLamFieldRow 5 46 := by
  cega

/-- The stored row `47` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row047 :
    slotLookup (224 * 601) 0 8 opLamF5 47 = opLamFieldRow 5 47 := by
  cega

/-- The stored row `48` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row048 :
    slotLookup (224 * 601) 0 8 opLamF5 48 = opLamFieldRow 5 48 := by
  cega

/-- The stored row `49` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row049 :
    slotLookup (224 * 601) 0 8 opLamF5 49 = opLamFieldRow 5 49 := by
  cega

/-- The stored rows `0` to `49` of the family `5` of the fields are the rows of the
program. -/
theorem opLamF5_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 opLamF5 l = opLamFieldRow 5 l := by
  interval_cases l
  exacts [opLamF5_row000, opLamF5_row001, opLamF5_row002, opLamF5_row003, opLamF5_row004,
    opLamF5_row005, opLamF5_row006, opLamF5_row007, opLamF5_row008, opLamF5_row009,
    opLamF5_row010, opLamF5_row011, opLamF5_row012, opLamF5_row013, opLamF5_row014,
    opLamF5_row015, opLamF5_row016, opLamF5_row017, opLamF5_row018, opLamF5_row019,
    opLamF5_row020, opLamF5_row021, opLamF5_row022, opLamF5_row023, opLamF5_row024,
    opLamF5_row025, opLamF5_row026, opLamF5_row027, opLamF5_row028, opLamF5_row029,
    opLamF5_row030, opLamF5_row031, opLamF5_row032, opLamF5_row033, opLamF5_row034,
    opLamF5_row035, opLamF5_row036, opLamF5_row037, opLamF5_row038, opLamF5_row039,
    opLamF5_row040, opLamF5_row041, opLamF5_row042, opLamF5_row043, opLamF5_row044,
    opLamF5_row045, opLamF5_row046, opLamF5_row047, opLamF5_row048, opLamF5_row049]

end NavierStokes.Nonuniqueness.Exact.November
