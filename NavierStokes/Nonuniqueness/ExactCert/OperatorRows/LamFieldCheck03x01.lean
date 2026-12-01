/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `50` to `99` of the family `3` of the fields

## Motivation

The literal `opLamF3` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `50` to `99` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 3 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF3_row050` to `opLamF3_row099`: one stored row each is the
  row of the program.
* `opLamF3_rows01`: the same for every row from `50` to `99`.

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

/-- The stored row `50` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row050 :
    slotLookup (224 * 601) 0 8 opLamF3 50 = opLamFieldRow 3 50 := by
  cega

/-- The stored row `51` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row051 :
    slotLookup (224 * 601) 0 8 opLamF3 51 = opLamFieldRow 3 51 := by
  cega

/-- The stored row `52` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row052 :
    slotLookup (224 * 601) 0 8 opLamF3 52 = opLamFieldRow 3 52 := by
  cega

/-- The stored row `53` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row053 :
    slotLookup (224 * 601) 0 8 opLamF3 53 = opLamFieldRow 3 53 := by
  cega

/-- The stored row `54` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row054 :
    slotLookup (224 * 601) 0 8 opLamF3 54 = opLamFieldRow 3 54 := by
  cega

/-- The stored row `55` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row055 :
    slotLookup (224 * 601) 0 8 opLamF3 55 = opLamFieldRow 3 55 := by
  cega

/-- The stored row `56` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row056 :
    slotLookup (224 * 601) 0 8 opLamF3 56 = opLamFieldRow 3 56 := by
  cega

/-- The stored row `57` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row057 :
    slotLookup (224 * 601) 0 8 opLamF3 57 = opLamFieldRow 3 57 := by
  cega

/-- The stored row `58` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row058 :
    slotLookup (224 * 601) 0 8 opLamF3 58 = opLamFieldRow 3 58 := by
  cega

/-- The stored row `59` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row059 :
    slotLookup (224 * 601) 0 8 opLamF3 59 = opLamFieldRow 3 59 := by
  cega

/-- The stored row `60` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row060 :
    slotLookup (224 * 601) 0 8 opLamF3 60 = opLamFieldRow 3 60 := by
  cega

/-- The stored row `61` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row061 :
    slotLookup (224 * 601) 0 8 opLamF3 61 = opLamFieldRow 3 61 := by
  cega

/-- The stored row `62` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row062 :
    slotLookup (224 * 601) 0 8 opLamF3 62 = opLamFieldRow 3 62 := by
  cega

/-- The stored row `63` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row063 :
    slotLookup (224 * 601) 0 8 opLamF3 63 = opLamFieldRow 3 63 := by
  cega

/-- The stored row `64` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row064 :
    slotLookup (224 * 601) 0 8 opLamF3 64 = opLamFieldRow 3 64 := by
  cega

/-- The stored row `65` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row065 :
    slotLookup (224 * 601) 0 8 opLamF3 65 = opLamFieldRow 3 65 := by
  cega

/-- The stored row `66` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row066 :
    slotLookup (224 * 601) 0 8 opLamF3 66 = opLamFieldRow 3 66 := by
  cega

/-- The stored row `67` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row067 :
    slotLookup (224 * 601) 0 8 opLamF3 67 = opLamFieldRow 3 67 := by
  cega

/-- The stored row `68` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row068 :
    slotLookup (224 * 601) 0 8 opLamF3 68 = opLamFieldRow 3 68 := by
  cega

/-- The stored row `69` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row069 :
    slotLookup (224 * 601) 0 8 opLamF3 69 = opLamFieldRow 3 69 := by
  cega

/-- The stored row `70` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row070 :
    slotLookup (224 * 601) 0 8 opLamF3 70 = opLamFieldRow 3 70 := by
  cega

/-- The stored row `71` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row071 :
    slotLookup (224 * 601) 0 8 opLamF3 71 = opLamFieldRow 3 71 := by
  cega

/-- The stored row `72` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row072 :
    slotLookup (224 * 601) 0 8 opLamF3 72 = opLamFieldRow 3 72 := by
  cega

/-- The stored row `73` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row073 :
    slotLookup (224 * 601) 0 8 opLamF3 73 = opLamFieldRow 3 73 := by
  cega

/-- The stored row `74` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row074 :
    slotLookup (224 * 601) 0 8 opLamF3 74 = opLamFieldRow 3 74 := by
  cega

/-- The stored row `75` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row075 :
    slotLookup (224 * 601) 0 8 opLamF3 75 = opLamFieldRow 3 75 := by
  cega

/-- The stored row `76` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row076 :
    slotLookup (224 * 601) 0 8 opLamF3 76 = opLamFieldRow 3 76 := by
  cega

/-- The stored row `77` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row077 :
    slotLookup (224 * 601) 0 8 opLamF3 77 = opLamFieldRow 3 77 := by
  cega

/-- The stored row `78` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row078 :
    slotLookup (224 * 601) 0 8 opLamF3 78 = opLamFieldRow 3 78 := by
  cega

/-- The stored row `79` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row079 :
    slotLookup (224 * 601) 0 8 opLamF3 79 = opLamFieldRow 3 79 := by
  cega

/-- The stored row `80` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row080 :
    slotLookup (224 * 601) 0 8 opLamF3 80 = opLamFieldRow 3 80 := by
  cega

/-- The stored row `81` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row081 :
    slotLookup (224 * 601) 0 8 opLamF3 81 = opLamFieldRow 3 81 := by
  cega

/-- The stored row `82` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row082 :
    slotLookup (224 * 601) 0 8 opLamF3 82 = opLamFieldRow 3 82 := by
  cega

/-- The stored row `83` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row083 :
    slotLookup (224 * 601) 0 8 opLamF3 83 = opLamFieldRow 3 83 := by
  cega

/-- The stored row `84` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row084 :
    slotLookup (224 * 601) 0 8 opLamF3 84 = opLamFieldRow 3 84 := by
  cega

/-- The stored row `85` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row085 :
    slotLookup (224 * 601) 0 8 opLamF3 85 = opLamFieldRow 3 85 := by
  cega

/-- The stored row `86` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row086 :
    slotLookup (224 * 601) 0 8 opLamF3 86 = opLamFieldRow 3 86 := by
  cega

/-- The stored row `87` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row087 :
    slotLookup (224 * 601) 0 8 opLamF3 87 = opLamFieldRow 3 87 := by
  cega

/-- The stored row `88` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row088 :
    slotLookup (224 * 601) 0 8 opLamF3 88 = opLamFieldRow 3 88 := by
  cega

/-- The stored row `89` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row089 :
    slotLookup (224 * 601) 0 8 opLamF3 89 = opLamFieldRow 3 89 := by
  cega

/-- The stored row `90` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row090 :
    slotLookup (224 * 601) 0 8 opLamF3 90 = opLamFieldRow 3 90 := by
  cega

/-- The stored row `91` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row091 :
    slotLookup (224 * 601) 0 8 opLamF3 91 = opLamFieldRow 3 91 := by
  cega

/-- The stored row `92` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row092 :
    slotLookup (224 * 601) 0 8 opLamF3 92 = opLamFieldRow 3 92 := by
  cega

/-- The stored row `93` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row093 :
    slotLookup (224 * 601) 0 8 opLamF3 93 = opLamFieldRow 3 93 := by
  cega

/-- The stored row `94` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row094 :
    slotLookup (224 * 601) 0 8 opLamF3 94 = opLamFieldRow 3 94 := by
  cega

/-- The stored row `95` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row095 :
    slotLookup (224 * 601) 0 8 opLamF3 95 = opLamFieldRow 3 95 := by
  cega

/-- The stored row `96` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row096 :
    slotLookup (224 * 601) 0 8 opLamF3 96 = opLamFieldRow 3 96 := by
  cega

/-- The stored row `97` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row097 :
    slotLookup (224 * 601) 0 8 opLamF3 97 = opLamFieldRow 3 97 := by
  cega

/-- The stored row `98` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row098 :
    slotLookup (224 * 601) 0 8 opLamF3 98 = opLamFieldRow 3 98 := by
  cega

/-- The stored row `99` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row099 :
    slotLookup (224 * 601) 0 8 opLamF3 99 = opLamFieldRow 3 99 := by
  cega

/-- The stored rows `50` to `99` of the family `3` of the fields are the rows of the
program. -/
theorem opLamF3_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 opLamF3 l = opLamFieldRow 3 l := by
  interval_cases l
  exacts [opLamF3_row050, opLamF3_row051, opLamF3_row052, opLamF3_row053, opLamF3_row054,
    opLamF3_row055, opLamF3_row056, opLamF3_row057, opLamF3_row058, opLamF3_row059,
    opLamF3_row060, opLamF3_row061, opLamF3_row062, opLamF3_row063, opLamF3_row064,
    opLamF3_row065, opLamF3_row066, opLamF3_row067, opLamF3_row068, opLamF3_row069,
    opLamF3_row070, opLamF3_row071, opLamF3_row072, opLamF3_row073, opLamF3_row074,
    opLamF3_row075, opLamF3_row076, opLamF3_row077, opLamF3_row078, opLamF3_row079,
    opLamF3_row080, opLamF3_row081, opLamF3_row082, opLamF3_row083, opLamF3_row084,
    opLamF3_row085, opLamF3_row086, opLamF3_row087, opLamF3_row088, opLamF3_row089,
    opLamF3_row090, opLamF3_row091, opLamF3_row092, opLamF3_row093, opLamF3_row094,
    opLamF3_row095, opLamF3_row096, opLamF3_row097, opLamF3_row098, opLamF3_row099]

end NavierStokes.Nonuniqueness.Exact.November
