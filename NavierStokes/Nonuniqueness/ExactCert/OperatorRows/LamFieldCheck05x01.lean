/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `50` to `99` of the family `5` of the fields

## Motivation

The literal `opLamF5` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `50` to `99` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 5 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF5_row050` to `opLamF5_row099`: one stored row each is the
  row of the program.
* `opLamF5_rows01`: the same for every row from `50` to `99`.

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

/-- The stored row `50` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row050 :
    slotLookup (224 * 601) 0 8 opLamF5 50 = opLamFieldRow 5 50 := by
  cega

/-- The stored row `51` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row051 :
    slotLookup (224 * 601) 0 8 opLamF5 51 = opLamFieldRow 5 51 := by
  cega

/-- The stored row `52` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row052 :
    slotLookup (224 * 601) 0 8 opLamF5 52 = opLamFieldRow 5 52 := by
  cega

/-- The stored row `53` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row053 :
    slotLookup (224 * 601) 0 8 opLamF5 53 = opLamFieldRow 5 53 := by
  cega

/-- The stored row `54` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row054 :
    slotLookup (224 * 601) 0 8 opLamF5 54 = opLamFieldRow 5 54 := by
  cega

/-- The stored row `55` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row055 :
    slotLookup (224 * 601) 0 8 opLamF5 55 = opLamFieldRow 5 55 := by
  cega

/-- The stored row `56` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row056 :
    slotLookup (224 * 601) 0 8 opLamF5 56 = opLamFieldRow 5 56 := by
  cega

/-- The stored row `57` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row057 :
    slotLookup (224 * 601) 0 8 opLamF5 57 = opLamFieldRow 5 57 := by
  cega

/-- The stored row `58` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row058 :
    slotLookup (224 * 601) 0 8 opLamF5 58 = opLamFieldRow 5 58 := by
  cega

/-- The stored row `59` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row059 :
    slotLookup (224 * 601) 0 8 opLamF5 59 = opLamFieldRow 5 59 := by
  cega

/-- The stored row `60` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row060 :
    slotLookup (224 * 601) 0 8 opLamF5 60 = opLamFieldRow 5 60 := by
  cega

/-- The stored row `61` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row061 :
    slotLookup (224 * 601) 0 8 opLamF5 61 = opLamFieldRow 5 61 := by
  cega

/-- The stored row `62` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row062 :
    slotLookup (224 * 601) 0 8 opLamF5 62 = opLamFieldRow 5 62 := by
  cega

/-- The stored row `63` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row063 :
    slotLookup (224 * 601) 0 8 opLamF5 63 = opLamFieldRow 5 63 := by
  cega

/-- The stored row `64` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row064 :
    slotLookup (224 * 601) 0 8 opLamF5 64 = opLamFieldRow 5 64 := by
  cega

/-- The stored row `65` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row065 :
    slotLookup (224 * 601) 0 8 opLamF5 65 = opLamFieldRow 5 65 := by
  cega

/-- The stored row `66` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row066 :
    slotLookup (224 * 601) 0 8 opLamF5 66 = opLamFieldRow 5 66 := by
  cega

/-- The stored row `67` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row067 :
    slotLookup (224 * 601) 0 8 opLamF5 67 = opLamFieldRow 5 67 := by
  cega

/-- The stored row `68` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row068 :
    slotLookup (224 * 601) 0 8 opLamF5 68 = opLamFieldRow 5 68 := by
  cega

/-- The stored row `69` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row069 :
    slotLookup (224 * 601) 0 8 opLamF5 69 = opLamFieldRow 5 69 := by
  cega

/-- The stored row `70` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row070 :
    slotLookup (224 * 601) 0 8 opLamF5 70 = opLamFieldRow 5 70 := by
  cega

/-- The stored row `71` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row071 :
    slotLookup (224 * 601) 0 8 opLamF5 71 = opLamFieldRow 5 71 := by
  cega

/-- The stored row `72` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row072 :
    slotLookup (224 * 601) 0 8 opLamF5 72 = opLamFieldRow 5 72 := by
  cega

/-- The stored row `73` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row073 :
    slotLookup (224 * 601) 0 8 opLamF5 73 = opLamFieldRow 5 73 := by
  cega

/-- The stored row `74` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row074 :
    slotLookup (224 * 601) 0 8 opLamF5 74 = opLamFieldRow 5 74 := by
  cega

/-- The stored row `75` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row075 :
    slotLookup (224 * 601) 0 8 opLamF5 75 = opLamFieldRow 5 75 := by
  cega

/-- The stored row `76` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row076 :
    slotLookup (224 * 601) 0 8 opLamF5 76 = opLamFieldRow 5 76 := by
  cega

/-- The stored row `77` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row077 :
    slotLookup (224 * 601) 0 8 opLamF5 77 = opLamFieldRow 5 77 := by
  cega

/-- The stored row `78` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row078 :
    slotLookup (224 * 601) 0 8 opLamF5 78 = opLamFieldRow 5 78 := by
  cega

/-- The stored row `79` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row079 :
    slotLookup (224 * 601) 0 8 opLamF5 79 = opLamFieldRow 5 79 := by
  cega

/-- The stored row `80` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row080 :
    slotLookup (224 * 601) 0 8 opLamF5 80 = opLamFieldRow 5 80 := by
  cega

/-- The stored row `81` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row081 :
    slotLookup (224 * 601) 0 8 opLamF5 81 = opLamFieldRow 5 81 := by
  cega

/-- The stored row `82` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row082 :
    slotLookup (224 * 601) 0 8 opLamF5 82 = opLamFieldRow 5 82 := by
  cega

/-- The stored row `83` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row083 :
    slotLookup (224 * 601) 0 8 opLamF5 83 = opLamFieldRow 5 83 := by
  cega

/-- The stored row `84` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row084 :
    slotLookup (224 * 601) 0 8 opLamF5 84 = opLamFieldRow 5 84 := by
  cega

/-- The stored row `85` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row085 :
    slotLookup (224 * 601) 0 8 opLamF5 85 = opLamFieldRow 5 85 := by
  cega

/-- The stored row `86` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row086 :
    slotLookup (224 * 601) 0 8 opLamF5 86 = opLamFieldRow 5 86 := by
  cega

/-- The stored row `87` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row087 :
    slotLookup (224 * 601) 0 8 opLamF5 87 = opLamFieldRow 5 87 := by
  cega

/-- The stored row `88` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row088 :
    slotLookup (224 * 601) 0 8 opLamF5 88 = opLamFieldRow 5 88 := by
  cega

/-- The stored row `89` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row089 :
    slotLookup (224 * 601) 0 8 opLamF5 89 = opLamFieldRow 5 89 := by
  cega

/-- The stored row `90` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row090 :
    slotLookup (224 * 601) 0 8 opLamF5 90 = opLamFieldRow 5 90 := by
  cega

/-- The stored row `91` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row091 :
    slotLookup (224 * 601) 0 8 opLamF5 91 = opLamFieldRow 5 91 := by
  cega

/-- The stored row `92` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row092 :
    slotLookup (224 * 601) 0 8 opLamF5 92 = opLamFieldRow 5 92 := by
  cega

/-- The stored row `93` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row093 :
    slotLookup (224 * 601) 0 8 opLamF5 93 = opLamFieldRow 5 93 := by
  cega

/-- The stored row `94` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row094 :
    slotLookup (224 * 601) 0 8 opLamF5 94 = opLamFieldRow 5 94 := by
  cega

/-- The stored row `95` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row095 :
    slotLookup (224 * 601) 0 8 opLamF5 95 = opLamFieldRow 5 95 := by
  cega

/-- The stored row `96` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row096 :
    slotLookup (224 * 601) 0 8 opLamF5 96 = opLamFieldRow 5 96 := by
  cega

/-- The stored row `97` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row097 :
    slotLookup (224 * 601) 0 8 opLamF5 97 = opLamFieldRow 5 97 := by
  cega

/-- The stored row `98` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row098 :
    slotLookup (224 * 601) 0 8 opLamF5 98 = opLamFieldRow 5 98 := by
  cega

/-- The stored row `99` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row099 :
    slotLookup (224 * 601) 0 8 opLamF5 99 = opLamFieldRow 5 99 := by
  cega

/-- The stored rows `50` to `99` of the family `5` of the fields are the rows of the
program. -/
theorem opLamF5_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 opLamF5 l = opLamFieldRow 5 l := by
  interval_cases l
  exacts [opLamF5_row050, opLamF5_row051, opLamF5_row052, opLamF5_row053, opLamF5_row054,
    opLamF5_row055, opLamF5_row056, opLamF5_row057, opLamF5_row058, opLamF5_row059,
    opLamF5_row060, opLamF5_row061, opLamF5_row062, opLamF5_row063, opLamF5_row064,
    opLamF5_row065, opLamF5_row066, opLamF5_row067, opLamF5_row068, opLamF5_row069,
    opLamF5_row070, opLamF5_row071, opLamF5_row072, opLamF5_row073, opLamF5_row074,
    opLamF5_row075, opLamF5_row076, opLamF5_row077, opLamF5_row078, opLamF5_row079,
    opLamF5_row080, opLamF5_row081, opLamF5_row082, opLamF5_row083, opLamF5_row084,
    opLamF5_row085, opLamF5_row086, opLamF5_row087, opLamF5_row088, opLamF5_row089,
    opLamF5_row090, opLamF5_row091, opLamF5_row092, opLamF5_row093, opLamF5_row094,
    opLamF5_row095, opLamF5_row096, opLamF5_row097, opLamF5_row098, opLamF5_row099]

end NavierStokes.Nonuniqueness.Exact.November
