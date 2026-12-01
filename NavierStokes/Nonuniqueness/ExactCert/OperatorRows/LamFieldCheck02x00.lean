/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `0` to `49` of the family `2` of the fields

## Motivation

The literal `opLamF2` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `0` to `49` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 2 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF2_row000` to `opLamF2_row049`: one stored row each is the
  row of the program.
* `opLamF2_rows00`: the same for every row from `0` to `49`.

## Relations

`opLamF2` (`LamField.lean`); `opLamFieldRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `0` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row000 :
    slotLookup (224 * 601) 0 8 opLamF2 0 = opLamFieldRow 2 0 := by
  cega

/-- The stored row `1` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row001 :
    slotLookup (224 * 601) 0 8 opLamF2 1 = opLamFieldRow 2 1 := by
  cega

/-- The stored row `2` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row002 :
    slotLookup (224 * 601) 0 8 opLamF2 2 = opLamFieldRow 2 2 := by
  cega

/-- The stored row `3` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row003 :
    slotLookup (224 * 601) 0 8 opLamF2 3 = opLamFieldRow 2 3 := by
  cega

/-- The stored row `4` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row004 :
    slotLookup (224 * 601) 0 8 opLamF2 4 = opLamFieldRow 2 4 := by
  cega

/-- The stored row `5` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row005 :
    slotLookup (224 * 601) 0 8 opLamF2 5 = opLamFieldRow 2 5 := by
  cega

/-- The stored row `6` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row006 :
    slotLookup (224 * 601) 0 8 opLamF2 6 = opLamFieldRow 2 6 := by
  cega

/-- The stored row `7` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row007 :
    slotLookup (224 * 601) 0 8 opLamF2 7 = opLamFieldRow 2 7 := by
  cega

/-- The stored row `8` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row008 :
    slotLookup (224 * 601) 0 8 opLamF2 8 = opLamFieldRow 2 8 := by
  cega

/-- The stored row `9` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row009 :
    slotLookup (224 * 601) 0 8 opLamF2 9 = opLamFieldRow 2 9 := by
  cega

/-- The stored row `10` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row010 :
    slotLookup (224 * 601) 0 8 opLamF2 10 = opLamFieldRow 2 10 := by
  cega

/-- The stored row `11` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row011 :
    slotLookup (224 * 601) 0 8 opLamF2 11 = opLamFieldRow 2 11 := by
  cega

/-- The stored row `12` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row012 :
    slotLookup (224 * 601) 0 8 opLamF2 12 = opLamFieldRow 2 12 := by
  cega

/-- The stored row `13` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row013 :
    slotLookup (224 * 601) 0 8 opLamF2 13 = opLamFieldRow 2 13 := by
  cega

/-- The stored row `14` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row014 :
    slotLookup (224 * 601) 0 8 opLamF2 14 = opLamFieldRow 2 14 := by
  cega

/-- The stored row `15` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row015 :
    slotLookup (224 * 601) 0 8 opLamF2 15 = opLamFieldRow 2 15 := by
  cega

/-- The stored row `16` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row016 :
    slotLookup (224 * 601) 0 8 opLamF2 16 = opLamFieldRow 2 16 := by
  cega

/-- The stored row `17` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row017 :
    slotLookup (224 * 601) 0 8 opLamF2 17 = opLamFieldRow 2 17 := by
  cega

/-- The stored row `18` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row018 :
    slotLookup (224 * 601) 0 8 opLamF2 18 = opLamFieldRow 2 18 := by
  cega

/-- The stored row `19` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row019 :
    slotLookup (224 * 601) 0 8 opLamF2 19 = opLamFieldRow 2 19 := by
  cega

/-- The stored row `20` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row020 :
    slotLookup (224 * 601) 0 8 opLamF2 20 = opLamFieldRow 2 20 := by
  cega

/-- The stored row `21` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row021 :
    slotLookup (224 * 601) 0 8 opLamF2 21 = opLamFieldRow 2 21 := by
  cega

/-- The stored row `22` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row022 :
    slotLookup (224 * 601) 0 8 opLamF2 22 = opLamFieldRow 2 22 := by
  cega

/-- The stored row `23` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row023 :
    slotLookup (224 * 601) 0 8 opLamF2 23 = opLamFieldRow 2 23 := by
  cega

/-- The stored row `24` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row024 :
    slotLookup (224 * 601) 0 8 opLamF2 24 = opLamFieldRow 2 24 := by
  cega

/-- The stored row `25` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row025 :
    slotLookup (224 * 601) 0 8 opLamF2 25 = opLamFieldRow 2 25 := by
  cega

/-- The stored row `26` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row026 :
    slotLookup (224 * 601) 0 8 opLamF2 26 = opLamFieldRow 2 26 := by
  cega

/-- The stored row `27` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row027 :
    slotLookup (224 * 601) 0 8 opLamF2 27 = opLamFieldRow 2 27 := by
  cega

/-- The stored row `28` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row028 :
    slotLookup (224 * 601) 0 8 opLamF2 28 = opLamFieldRow 2 28 := by
  cega

/-- The stored row `29` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row029 :
    slotLookup (224 * 601) 0 8 opLamF2 29 = opLamFieldRow 2 29 := by
  cega

/-- The stored row `30` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row030 :
    slotLookup (224 * 601) 0 8 opLamF2 30 = opLamFieldRow 2 30 := by
  cega

/-- The stored row `31` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row031 :
    slotLookup (224 * 601) 0 8 opLamF2 31 = opLamFieldRow 2 31 := by
  cega

/-- The stored row `32` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row032 :
    slotLookup (224 * 601) 0 8 opLamF2 32 = opLamFieldRow 2 32 := by
  cega

/-- The stored row `33` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row033 :
    slotLookup (224 * 601) 0 8 opLamF2 33 = opLamFieldRow 2 33 := by
  cega

/-- The stored row `34` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row034 :
    slotLookup (224 * 601) 0 8 opLamF2 34 = opLamFieldRow 2 34 := by
  cega

/-- The stored row `35` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row035 :
    slotLookup (224 * 601) 0 8 opLamF2 35 = opLamFieldRow 2 35 := by
  cega

/-- The stored row `36` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row036 :
    slotLookup (224 * 601) 0 8 opLamF2 36 = opLamFieldRow 2 36 := by
  cega

/-- The stored row `37` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row037 :
    slotLookup (224 * 601) 0 8 opLamF2 37 = opLamFieldRow 2 37 := by
  cega

/-- The stored row `38` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row038 :
    slotLookup (224 * 601) 0 8 opLamF2 38 = opLamFieldRow 2 38 := by
  cega

/-- The stored row `39` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row039 :
    slotLookup (224 * 601) 0 8 opLamF2 39 = opLamFieldRow 2 39 := by
  cega

/-- The stored row `40` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row040 :
    slotLookup (224 * 601) 0 8 opLamF2 40 = opLamFieldRow 2 40 := by
  cega

/-- The stored row `41` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row041 :
    slotLookup (224 * 601) 0 8 opLamF2 41 = opLamFieldRow 2 41 := by
  cega

/-- The stored row `42` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row042 :
    slotLookup (224 * 601) 0 8 opLamF2 42 = opLamFieldRow 2 42 := by
  cega

/-- The stored row `43` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row043 :
    slotLookup (224 * 601) 0 8 opLamF2 43 = opLamFieldRow 2 43 := by
  cega

/-- The stored row `44` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row044 :
    slotLookup (224 * 601) 0 8 opLamF2 44 = opLamFieldRow 2 44 := by
  cega

/-- The stored row `45` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row045 :
    slotLookup (224 * 601) 0 8 opLamF2 45 = opLamFieldRow 2 45 := by
  cega

/-- The stored row `46` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row046 :
    slotLookup (224 * 601) 0 8 opLamF2 46 = opLamFieldRow 2 46 := by
  cega

/-- The stored row `47` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row047 :
    slotLookup (224 * 601) 0 8 opLamF2 47 = opLamFieldRow 2 47 := by
  cega

/-- The stored row `48` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row048 :
    slotLookup (224 * 601) 0 8 opLamF2 48 = opLamFieldRow 2 48 := by
  cega

/-- The stored row `49` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row049 :
    slotLookup (224 * 601) 0 8 opLamF2 49 = opLamFieldRow 2 49 := by
  cega

/-- The stored rows `0` to `49` of the family `2` of the fields are the rows of the
program. -/
theorem opLamF2_rows00 {l : ℕ} (h0 : 0 ≤ l) (h1 : l < 50) :
    slotLookup (224 * 601) 0 8 opLamF2 l = opLamFieldRow 2 l := by
  interval_cases l
  exacts [opLamF2_row000, opLamF2_row001, opLamF2_row002, opLamF2_row003, opLamF2_row004,
    opLamF2_row005, opLamF2_row006, opLamF2_row007, opLamF2_row008, opLamF2_row009,
    opLamF2_row010, opLamF2_row011, opLamF2_row012, opLamF2_row013, opLamF2_row014,
    opLamF2_row015, opLamF2_row016, opLamF2_row017, opLamF2_row018, opLamF2_row019,
    opLamF2_row020, opLamF2_row021, opLamF2_row022, opLamF2_row023, opLamF2_row024,
    opLamF2_row025, opLamF2_row026, opLamF2_row027, opLamF2_row028, opLamF2_row029,
    opLamF2_row030, opLamF2_row031, opLamF2_row032, opLamF2_row033, opLamF2_row034,
    opLamF2_row035, opLamF2_row036, opLamF2_row037, opLamF2_row038, opLamF2_row039,
    opLamF2_row040, opLamF2_row041, opLamF2_row042, opLamF2_row043, opLamF2_row044,
    opLamF2_row045, opLamF2_row046, opLamF2_row047, opLamF2_row048, opLamF2_row049]

end NavierStokes.Nonuniqueness.Exact.November
