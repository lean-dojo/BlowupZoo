/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `50` to `99` of the family `4` of the fields

## Motivation

The literal `opLamF4` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `50` to `99` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 4 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF4_row050` to `opLamF4_row099`: one stored row each is the
  row of the program.
* `opLamF4_rows01`: the same for every row from `50` to `99`.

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

/-- The stored row `50` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row050 :
    slotLookup (224 * 601) 0 8 opLamF4 50 = opLamFieldRow 4 50 := by
  cega

/-- The stored row `51` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row051 :
    slotLookup (224 * 601) 0 8 opLamF4 51 = opLamFieldRow 4 51 := by
  cega

/-- The stored row `52` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row052 :
    slotLookup (224 * 601) 0 8 opLamF4 52 = opLamFieldRow 4 52 := by
  cega

/-- The stored row `53` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row053 :
    slotLookup (224 * 601) 0 8 opLamF4 53 = opLamFieldRow 4 53 := by
  cega

/-- The stored row `54` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row054 :
    slotLookup (224 * 601) 0 8 opLamF4 54 = opLamFieldRow 4 54 := by
  cega

/-- The stored row `55` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row055 :
    slotLookup (224 * 601) 0 8 opLamF4 55 = opLamFieldRow 4 55 := by
  cega

/-- The stored row `56` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row056 :
    slotLookup (224 * 601) 0 8 opLamF4 56 = opLamFieldRow 4 56 := by
  cega

/-- The stored row `57` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row057 :
    slotLookup (224 * 601) 0 8 opLamF4 57 = opLamFieldRow 4 57 := by
  cega

/-- The stored row `58` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row058 :
    slotLookup (224 * 601) 0 8 opLamF4 58 = opLamFieldRow 4 58 := by
  cega

/-- The stored row `59` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row059 :
    slotLookup (224 * 601) 0 8 opLamF4 59 = opLamFieldRow 4 59 := by
  cega

/-- The stored row `60` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row060 :
    slotLookup (224 * 601) 0 8 opLamF4 60 = opLamFieldRow 4 60 := by
  cega

/-- The stored row `61` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row061 :
    slotLookup (224 * 601) 0 8 opLamF4 61 = opLamFieldRow 4 61 := by
  cega

/-- The stored row `62` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row062 :
    slotLookup (224 * 601) 0 8 opLamF4 62 = opLamFieldRow 4 62 := by
  cega

/-- The stored row `63` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row063 :
    slotLookup (224 * 601) 0 8 opLamF4 63 = opLamFieldRow 4 63 := by
  cega

/-- The stored row `64` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row064 :
    slotLookup (224 * 601) 0 8 opLamF4 64 = opLamFieldRow 4 64 := by
  cega

/-- The stored row `65` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row065 :
    slotLookup (224 * 601) 0 8 opLamF4 65 = opLamFieldRow 4 65 := by
  cega

/-- The stored row `66` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row066 :
    slotLookup (224 * 601) 0 8 opLamF4 66 = opLamFieldRow 4 66 := by
  cega

/-- The stored row `67` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row067 :
    slotLookup (224 * 601) 0 8 opLamF4 67 = opLamFieldRow 4 67 := by
  cega

/-- The stored row `68` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row068 :
    slotLookup (224 * 601) 0 8 opLamF4 68 = opLamFieldRow 4 68 := by
  cega

/-- The stored row `69` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row069 :
    slotLookup (224 * 601) 0 8 opLamF4 69 = opLamFieldRow 4 69 := by
  cega

/-- The stored row `70` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row070 :
    slotLookup (224 * 601) 0 8 opLamF4 70 = opLamFieldRow 4 70 := by
  cega

/-- The stored row `71` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row071 :
    slotLookup (224 * 601) 0 8 opLamF4 71 = opLamFieldRow 4 71 := by
  cega

/-- The stored row `72` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row072 :
    slotLookup (224 * 601) 0 8 opLamF4 72 = opLamFieldRow 4 72 := by
  cega

/-- The stored row `73` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row073 :
    slotLookup (224 * 601) 0 8 opLamF4 73 = opLamFieldRow 4 73 := by
  cega

/-- The stored row `74` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row074 :
    slotLookup (224 * 601) 0 8 opLamF4 74 = opLamFieldRow 4 74 := by
  cega

/-- The stored row `75` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row075 :
    slotLookup (224 * 601) 0 8 opLamF4 75 = opLamFieldRow 4 75 := by
  cega

/-- The stored row `76` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row076 :
    slotLookup (224 * 601) 0 8 opLamF4 76 = opLamFieldRow 4 76 := by
  cega

/-- The stored row `77` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row077 :
    slotLookup (224 * 601) 0 8 opLamF4 77 = opLamFieldRow 4 77 := by
  cega

/-- The stored row `78` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row078 :
    slotLookup (224 * 601) 0 8 opLamF4 78 = opLamFieldRow 4 78 := by
  cega

/-- The stored row `79` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row079 :
    slotLookup (224 * 601) 0 8 opLamF4 79 = opLamFieldRow 4 79 := by
  cega

/-- The stored row `80` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row080 :
    slotLookup (224 * 601) 0 8 opLamF4 80 = opLamFieldRow 4 80 := by
  cega

/-- The stored row `81` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row081 :
    slotLookup (224 * 601) 0 8 opLamF4 81 = opLamFieldRow 4 81 := by
  cega

/-- The stored row `82` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row082 :
    slotLookup (224 * 601) 0 8 opLamF4 82 = opLamFieldRow 4 82 := by
  cega

/-- The stored row `83` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row083 :
    slotLookup (224 * 601) 0 8 opLamF4 83 = opLamFieldRow 4 83 := by
  cega

/-- The stored row `84` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row084 :
    slotLookup (224 * 601) 0 8 opLamF4 84 = opLamFieldRow 4 84 := by
  cega

/-- The stored row `85` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row085 :
    slotLookup (224 * 601) 0 8 opLamF4 85 = opLamFieldRow 4 85 := by
  cega

/-- The stored row `86` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row086 :
    slotLookup (224 * 601) 0 8 opLamF4 86 = opLamFieldRow 4 86 := by
  cega

/-- The stored row `87` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row087 :
    slotLookup (224 * 601) 0 8 opLamF4 87 = opLamFieldRow 4 87 := by
  cega

/-- The stored row `88` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row088 :
    slotLookup (224 * 601) 0 8 opLamF4 88 = opLamFieldRow 4 88 := by
  cega

/-- The stored row `89` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row089 :
    slotLookup (224 * 601) 0 8 opLamF4 89 = opLamFieldRow 4 89 := by
  cega

/-- The stored row `90` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row090 :
    slotLookup (224 * 601) 0 8 opLamF4 90 = opLamFieldRow 4 90 := by
  cega

/-- The stored row `91` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row091 :
    slotLookup (224 * 601) 0 8 opLamF4 91 = opLamFieldRow 4 91 := by
  cega

/-- The stored row `92` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row092 :
    slotLookup (224 * 601) 0 8 opLamF4 92 = opLamFieldRow 4 92 := by
  cega

/-- The stored row `93` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row093 :
    slotLookup (224 * 601) 0 8 opLamF4 93 = opLamFieldRow 4 93 := by
  cega

/-- The stored row `94` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row094 :
    slotLookup (224 * 601) 0 8 opLamF4 94 = opLamFieldRow 4 94 := by
  cega

/-- The stored row `95` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row095 :
    slotLookup (224 * 601) 0 8 opLamF4 95 = opLamFieldRow 4 95 := by
  cega

/-- The stored row `96` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row096 :
    slotLookup (224 * 601) 0 8 opLamF4 96 = opLamFieldRow 4 96 := by
  cega

/-- The stored row `97` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row097 :
    slotLookup (224 * 601) 0 8 opLamF4 97 = opLamFieldRow 4 97 := by
  cega

/-- The stored row `98` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row098 :
    slotLookup (224 * 601) 0 8 opLamF4 98 = opLamFieldRow 4 98 := by
  cega

/-- The stored row `99` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row099 :
    slotLookup (224 * 601) 0 8 opLamF4 99 = opLamFieldRow 4 99 := by
  cega

/-- The stored rows `50` to `99` of the family `4` of the fields are the rows of the
program. -/
theorem opLamF4_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 opLamF4 l = opLamFieldRow 4 l := by
  interval_cases l
  exacts [opLamF4_row050, opLamF4_row051, opLamF4_row052, opLamF4_row053, opLamF4_row054,
    opLamF4_row055, opLamF4_row056, opLamF4_row057, opLamF4_row058, opLamF4_row059,
    opLamF4_row060, opLamF4_row061, opLamF4_row062, opLamF4_row063, opLamF4_row064,
    opLamF4_row065, opLamF4_row066, opLamF4_row067, opLamF4_row068, opLamF4_row069,
    opLamF4_row070, opLamF4_row071, opLamF4_row072, opLamF4_row073, opLamF4_row074,
    opLamF4_row075, opLamF4_row076, opLamF4_row077, opLamF4_row078, opLamF4_row079,
    opLamF4_row080, opLamF4_row081, opLamF4_row082, opLamF4_row083, opLamF4_row084,
    opLamF4_row085, opLamF4_row086, opLamF4_row087, opLamF4_row088, opLamF4_row089,
    opLamF4_row090, opLamF4_row091, opLamF4_row092, opLamF4_row093, opLamF4_row094,
    opLamF4_row095, opLamF4_row096, opLamF4_row097, opLamF4_row098, opLamF4_row099]

end NavierStokes.Nonuniqueness.Exact.November
