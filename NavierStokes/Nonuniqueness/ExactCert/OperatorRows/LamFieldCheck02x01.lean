/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `50` to `99` of the family `2` of the fields

## Motivation

The literal `opLamF2` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `50` to `99` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 2 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF2_row050` to `opLamF2_row099`: one stored row each is the
  row of the program.
* `opLamF2_rows01`: the same for every row from `50` to `99`.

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

/-- The stored row `50` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row050 :
    slotLookup (224 * 601) 0 8 opLamF2 50 = opLamFieldRow 2 50 := by
  cega

/-- The stored row `51` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row051 :
    slotLookup (224 * 601) 0 8 opLamF2 51 = opLamFieldRow 2 51 := by
  cega

/-- The stored row `52` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row052 :
    slotLookup (224 * 601) 0 8 opLamF2 52 = opLamFieldRow 2 52 := by
  cega

/-- The stored row `53` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row053 :
    slotLookup (224 * 601) 0 8 opLamF2 53 = opLamFieldRow 2 53 := by
  cega

/-- The stored row `54` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row054 :
    slotLookup (224 * 601) 0 8 opLamF2 54 = opLamFieldRow 2 54 := by
  cega

/-- The stored row `55` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row055 :
    slotLookup (224 * 601) 0 8 opLamF2 55 = opLamFieldRow 2 55 := by
  cega

/-- The stored row `56` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row056 :
    slotLookup (224 * 601) 0 8 opLamF2 56 = opLamFieldRow 2 56 := by
  cega

/-- The stored row `57` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row057 :
    slotLookup (224 * 601) 0 8 opLamF2 57 = opLamFieldRow 2 57 := by
  cega

/-- The stored row `58` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row058 :
    slotLookup (224 * 601) 0 8 opLamF2 58 = opLamFieldRow 2 58 := by
  cega

/-- The stored row `59` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row059 :
    slotLookup (224 * 601) 0 8 opLamF2 59 = opLamFieldRow 2 59 := by
  cega

/-- The stored row `60` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row060 :
    slotLookup (224 * 601) 0 8 opLamF2 60 = opLamFieldRow 2 60 := by
  cega

/-- The stored row `61` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row061 :
    slotLookup (224 * 601) 0 8 opLamF2 61 = opLamFieldRow 2 61 := by
  cega

/-- The stored row `62` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row062 :
    slotLookup (224 * 601) 0 8 opLamF2 62 = opLamFieldRow 2 62 := by
  cega

/-- The stored row `63` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row063 :
    slotLookup (224 * 601) 0 8 opLamF2 63 = opLamFieldRow 2 63 := by
  cega

/-- The stored row `64` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row064 :
    slotLookup (224 * 601) 0 8 opLamF2 64 = opLamFieldRow 2 64 := by
  cega

/-- The stored row `65` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row065 :
    slotLookup (224 * 601) 0 8 opLamF2 65 = opLamFieldRow 2 65 := by
  cega

/-- The stored row `66` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row066 :
    slotLookup (224 * 601) 0 8 opLamF2 66 = opLamFieldRow 2 66 := by
  cega

/-- The stored row `67` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row067 :
    slotLookup (224 * 601) 0 8 opLamF2 67 = opLamFieldRow 2 67 := by
  cega

/-- The stored row `68` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row068 :
    slotLookup (224 * 601) 0 8 opLamF2 68 = opLamFieldRow 2 68 := by
  cega

/-- The stored row `69` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row069 :
    slotLookup (224 * 601) 0 8 opLamF2 69 = opLamFieldRow 2 69 := by
  cega

/-- The stored row `70` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row070 :
    slotLookup (224 * 601) 0 8 opLamF2 70 = opLamFieldRow 2 70 := by
  cega

/-- The stored row `71` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row071 :
    slotLookup (224 * 601) 0 8 opLamF2 71 = opLamFieldRow 2 71 := by
  cega

/-- The stored row `72` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row072 :
    slotLookup (224 * 601) 0 8 opLamF2 72 = opLamFieldRow 2 72 := by
  cega

/-- The stored row `73` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row073 :
    slotLookup (224 * 601) 0 8 opLamF2 73 = opLamFieldRow 2 73 := by
  cega

/-- The stored row `74` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row074 :
    slotLookup (224 * 601) 0 8 opLamF2 74 = opLamFieldRow 2 74 := by
  cega

/-- The stored row `75` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row075 :
    slotLookup (224 * 601) 0 8 opLamF2 75 = opLamFieldRow 2 75 := by
  cega

/-- The stored row `76` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row076 :
    slotLookup (224 * 601) 0 8 opLamF2 76 = opLamFieldRow 2 76 := by
  cega

/-- The stored row `77` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row077 :
    slotLookup (224 * 601) 0 8 opLamF2 77 = opLamFieldRow 2 77 := by
  cega

/-- The stored row `78` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row078 :
    slotLookup (224 * 601) 0 8 opLamF2 78 = opLamFieldRow 2 78 := by
  cega

/-- The stored row `79` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row079 :
    slotLookup (224 * 601) 0 8 opLamF2 79 = opLamFieldRow 2 79 := by
  cega

/-- The stored row `80` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row080 :
    slotLookup (224 * 601) 0 8 opLamF2 80 = opLamFieldRow 2 80 := by
  cega

/-- The stored row `81` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row081 :
    slotLookup (224 * 601) 0 8 opLamF2 81 = opLamFieldRow 2 81 := by
  cega

/-- The stored row `82` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row082 :
    slotLookup (224 * 601) 0 8 opLamF2 82 = opLamFieldRow 2 82 := by
  cega

/-- The stored row `83` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row083 :
    slotLookup (224 * 601) 0 8 opLamF2 83 = opLamFieldRow 2 83 := by
  cega

/-- The stored row `84` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row084 :
    slotLookup (224 * 601) 0 8 opLamF2 84 = opLamFieldRow 2 84 := by
  cega

/-- The stored row `85` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row085 :
    slotLookup (224 * 601) 0 8 opLamF2 85 = opLamFieldRow 2 85 := by
  cega

/-- The stored row `86` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row086 :
    slotLookup (224 * 601) 0 8 opLamF2 86 = opLamFieldRow 2 86 := by
  cega

/-- The stored row `87` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row087 :
    slotLookup (224 * 601) 0 8 opLamF2 87 = opLamFieldRow 2 87 := by
  cega

/-- The stored row `88` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row088 :
    slotLookup (224 * 601) 0 8 opLamF2 88 = opLamFieldRow 2 88 := by
  cega

/-- The stored row `89` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row089 :
    slotLookup (224 * 601) 0 8 opLamF2 89 = opLamFieldRow 2 89 := by
  cega

/-- The stored row `90` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row090 :
    slotLookup (224 * 601) 0 8 opLamF2 90 = opLamFieldRow 2 90 := by
  cega

/-- The stored row `91` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row091 :
    slotLookup (224 * 601) 0 8 opLamF2 91 = opLamFieldRow 2 91 := by
  cega

/-- The stored row `92` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row092 :
    slotLookup (224 * 601) 0 8 opLamF2 92 = opLamFieldRow 2 92 := by
  cega

/-- The stored row `93` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row093 :
    slotLookup (224 * 601) 0 8 opLamF2 93 = opLamFieldRow 2 93 := by
  cega

/-- The stored row `94` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row094 :
    slotLookup (224 * 601) 0 8 opLamF2 94 = opLamFieldRow 2 94 := by
  cega

/-- The stored row `95` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row095 :
    slotLookup (224 * 601) 0 8 opLamF2 95 = opLamFieldRow 2 95 := by
  cega

/-- The stored row `96` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row096 :
    slotLookup (224 * 601) 0 8 opLamF2 96 = opLamFieldRow 2 96 := by
  cega

/-- The stored row `97` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row097 :
    slotLookup (224 * 601) 0 8 opLamF2 97 = opLamFieldRow 2 97 := by
  cega

/-- The stored row `98` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row098 :
    slotLookup (224 * 601) 0 8 opLamF2 98 = opLamFieldRow 2 98 := by
  cega

/-- The stored row `99` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row099 :
    slotLookup (224 * 601) 0 8 opLamF2 99 = opLamFieldRow 2 99 := by
  cega

/-- The stored rows `50` to `99` of the family `2` of the fields are the rows of the
program. -/
theorem opLamF2_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 opLamF2 l = opLamFieldRow 2 l := by
  interval_cases l
  exacts [opLamF2_row050, opLamF2_row051, opLamF2_row052, opLamF2_row053, opLamF2_row054,
    opLamF2_row055, opLamF2_row056, opLamF2_row057, opLamF2_row058, opLamF2_row059,
    opLamF2_row060, opLamF2_row061, opLamF2_row062, opLamF2_row063, opLamF2_row064,
    opLamF2_row065, opLamF2_row066, opLamF2_row067, opLamF2_row068, opLamF2_row069,
    opLamF2_row070, opLamF2_row071, opLamF2_row072, opLamF2_row073, opLamF2_row074,
    opLamF2_row075, opLamF2_row076, opLamF2_row077, opLamF2_row078, opLamF2_row079,
    opLamF2_row080, opLamF2_row081, opLamF2_row082, opLamF2_row083, opLamF2_row084,
    opLamF2_row085, opLamF2_row086, opLamF2_row087, opLamF2_row088, opLamF2_row089,
    opLamF2_row090, opLamF2_row091, opLamF2_row092, opLamF2_row093, opLamF2_row094,
    opLamF2_row095, opLamF2_row096, opLamF2_row097, opLamF2_row098, opLamF2_row099]

end NavierStokes.Nonuniqueness.Exact.November
