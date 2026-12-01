/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `0` to `49` of the family `1` of the fields

## Motivation

The literal `opLamF1` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `0` to `49` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 1 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF1_row000` to `opLamF1_row049`: one stored row each is the
  row of the program.
* `opLamF1_rows00`: the same for every row from `0` to `49`.

## Relations

`opLamF1` (`LamField.lean`); `opLamFieldRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `0` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row000 :
    slotLookup (224 * 601) 0 8 opLamF1 0 = opLamFieldRow 1 0 := by
  cega

/-- The stored row `1` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row001 :
    slotLookup (224 * 601) 0 8 opLamF1 1 = opLamFieldRow 1 1 := by
  cega

/-- The stored row `2` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row002 :
    slotLookup (224 * 601) 0 8 opLamF1 2 = opLamFieldRow 1 2 := by
  cega

/-- The stored row `3` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row003 :
    slotLookup (224 * 601) 0 8 opLamF1 3 = opLamFieldRow 1 3 := by
  cega

/-- The stored row `4` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row004 :
    slotLookup (224 * 601) 0 8 opLamF1 4 = opLamFieldRow 1 4 := by
  cega

/-- The stored row `5` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row005 :
    slotLookup (224 * 601) 0 8 opLamF1 5 = opLamFieldRow 1 5 := by
  cega

/-- The stored row `6` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row006 :
    slotLookup (224 * 601) 0 8 opLamF1 6 = opLamFieldRow 1 6 := by
  cega

/-- The stored row `7` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row007 :
    slotLookup (224 * 601) 0 8 opLamF1 7 = opLamFieldRow 1 7 := by
  cega

/-- The stored row `8` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row008 :
    slotLookup (224 * 601) 0 8 opLamF1 8 = opLamFieldRow 1 8 := by
  cega

/-- The stored row `9` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row009 :
    slotLookup (224 * 601) 0 8 opLamF1 9 = opLamFieldRow 1 9 := by
  cega

/-- The stored row `10` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row010 :
    slotLookup (224 * 601) 0 8 opLamF1 10 = opLamFieldRow 1 10 := by
  cega

/-- The stored row `11` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row011 :
    slotLookup (224 * 601) 0 8 opLamF1 11 = opLamFieldRow 1 11 := by
  cega

/-- The stored row `12` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row012 :
    slotLookup (224 * 601) 0 8 opLamF1 12 = opLamFieldRow 1 12 := by
  cega

/-- The stored row `13` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row013 :
    slotLookup (224 * 601) 0 8 opLamF1 13 = opLamFieldRow 1 13 := by
  cega

/-- The stored row `14` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row014 :
    slotLookup (224 * 601) 0 8 opLamF1 14 = opLamFieldRow 1 14 := by
  cega

/-- The stored row `15` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row015 :
    slotLookup (224 * 601) 0 8 opLamF1 15 = opLamFieldRow 1 15 := by
  cega

/-- The stored row `16` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row016 :
    slotLookup (224 * 601) 0 8 opLamF1 16 = opLamFieldRow 1 16 := by
  cega

/-- The stored row `17` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row017 :
    slotLookup (224 * 601) 0 8 opLamF1 17 = opLamFieldRow 1 17 := by
  cega

/-- The stored row `18` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row018 :
    slotLookup (224 * 601) 0 8 opLamF1 18 = opLamFieldRow 1 18 := by
  cega

/-- The stored row `19` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row019 :
    slotLookup (224 * 601) 0 8 opLamF1 19 = opLamFieldRow 1 19 := by
  cega

/-- The stored row `20` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row020 :
    slotLookup (224 * 601) 0 8 opLamF1 20 = opLamFieldRow 1 20 := by
  cega

/-- The stored row `21` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row021 :
    slotLookup (224 * 601) 0 8 opLamF1 21 = opLamFieldRow 1 21 := by
  cega

/-- The stored row `22` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row022 :
    slotLookup (224 * 601) 0 8 opLamF1 22 = opLamFieldRow 1 22 := by
  cega

/-- The stored row `23` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row023 :
    slotLookup (224 * 601) 0 8 opLamF1 23 = opLamFieldRow 1 23 := by
  cega

/-- The stored row `24` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row024 :
    slotLookup (224 * 601) 0 8 opLamF1 24 = opLamFieldRow 1 24 := by
  cega

/-- The stored row `25` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row025 :
    slotLookup (224 * 601) 0 8 opLamF1 25 = opLamFieldRow 1 25 := by
  cega

/-- The stored row `26` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row026 :
    slotLookup (224 * 601) 0 8 opLamF1 26 = opLamFieldRow 1 26 := by
  cega

/-- The stored row `27` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row027 :
    slotLookup (224 * 601) 0 8 opLamF1 27 = opLamFieldRow 1 27 := by
  cega

/-- The stored row `28` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row028 :
    slotLookup (224 * 601) 0 8 opLamF1 28 = opLamFieldRow 1 28 := by
  cega

/-- The stored row `29` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row029 :
    slotLookup (224 * 601) 0 8 opLamF1 29 = opLamFieldRow 1 29 := by
  cega

/-- The stored row `30` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row030 :
    slotLookup (224 * 601) 0 8 opLamF1 30 = opLamFieldRow 1 30 := by
  cega

/-- The stored row `31` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row031 :
    slotLookup (224 * 601) 0 8 opLamF1 31 = opLamFieldRow 1 31 := by
  cega

/-- The stored row `32` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row032 :
    slotLookup (224 * 601) 0 8 opLamF1 32 = opLamFieldRow 1 32 := by
  cega

/-- The stored row `33` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row033 :
    slotLookup (224 * 601) 0 8 opLamF1 33 = opLamFieldRow 1 33 := by
  cega

/-- The stored row `34` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row034 :
    slotLookup (224 * 601) 0 8 opLamF1 34 = opLamFieldRow 1 34 := by
  cega

/-- The stored row `35` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row035 :
    slotLookup (224 * 601) 0 8 opLamF1 35 = opLamFieldRow 1 35 := by
  cega

/-- The stored row `36` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row036 :
    slotLookup (224 * 601) 0 8 opLamF1 36 = opLamFieldRow 1 36 := by
  cega

/-- The stored row `37` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row037 :
    slotLookup (224 * 601) 0 8 opLamF1 37 = opLamFieldRow 1 37 := by
  cega

/-- The stored row `38` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row038 :
    slotLookup (224 * 601) 0 8 opLamF1 38 = opLamFieldRow 1 38 := by
  cega

/-- The stored row `39` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row039 :
    slotLookup (224 * 601) 0 8 opLamF1 39 = opLamFieldRow 1 39 := by
  cega

/-- The stored row `40` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row040 :
    slotLookup (224 * 601) 0 8 opLamF1 40 = opLamFieldRow 1 40 := by
  cega

/-- The stored row `41` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row041 :
    slotLookup (224 * 601) 0 8 opLamF1 41 = opLamFieldRow 1 41 := by
  cega

/-- The stored row `42` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row042 :
    slotLookup (224 * 601) 0 8 opLamF1 42 = opLamFieldRow 1 42 := by
  cega

/-- The stored row `43` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row043 :
    slotLookup (224 * 601) 0 8 opLamF1 43 = opLamFieldRow 1 43 := by
  cega

/-- The stored row `44` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row044 :
    slotLookup (224 * 601) 0 8 opLamF1 44 = opLamFieldRow 1 44 := by
  cega

/-- The stored row `45` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row045 :
    slotLookup (224 * 601) 0 8 opLamF1 45 = opLamFieldRow 1 45 := by
  cega

/-- The stored row `46` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row046 :
    slotLookup (224 * 601) 0 8 opLamF1 46 = opLamFieldRow 1 46 := by
  cega

/-- The stored row `47` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row047 :
    slotLookup (224 * 601) 0 8 opLamF1 47 = opLamFieldRow 1 47 := by
  cega

/-- The stored row `48` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row048 :
    slotLookup (224 * 601) 0 8 opLamF1 48 = opLamFieldRow 1 48 := by
  cega

/-- The stored row `49` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row049 :
    slotLookup (224 * 601) 0 8 opLamF1 49 = opLamFieldRow 1 49 := by
  cega

/-- The stored rows `0` to `49` of the family `1` of the fields are the rows of the
program. -/
theorem opLamF1_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 opLamF1 l = opLamFieldRow 1 l := by
  interval_cases l
  exacts [opLamF1_row000, opLamF1_row001, opLamF1_row002, opLamF1_row003, opLamF1_row004,
    opLamF1_row005, opLamF1_row006, opLamF1_row007, opLamF1_row008, opLamF1_row009,
    opLamF1_row010, opLamF1_row011, opLamF1_row012, opLamF1_row013, opLamF1_row014,
    opLamF1_row015, opLamF1_row016, opLamF1_row017, opLamF1_row018, opLamF1_row019,
    opLamF1_row020, opLamF1_row021, opLamF1_row022, opLamF1_row023, opLamF1_row024,
    opLamF1_row025, opLamF1_row026, opLamF1_row027, opLamF1_row028, opLamF1_row029,
    opLamF1_row030, opLamF1_row031, opLamF1_row032, opLamF1_row033, opLamF1_row034,
    opLamF1_row035, opLamF1_row036, opLamF1_row037, opLamF1_row038, opLamF1_row039,
    opLamF1_row040, opLamF1_row041, opLamF1_row042, opLamF1_row043, opLamF1_row044,
    opLamF1_row045, opLamF1_row046, opLamF1_row047, opLamF1_row048, opLamF1_row049]

end NavierStokes.Nonuniqueness.Exact.November
