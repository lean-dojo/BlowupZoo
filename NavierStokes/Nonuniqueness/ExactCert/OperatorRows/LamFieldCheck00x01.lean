/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `50` to `99` of the family `0` of the fields

## Motivation

The literal `opLamF0` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `50` to `99` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 0 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF0_row050` to `opLamF0_row099`: one stored row each is the
  row of the program.
* `opLamF0_rows01`: the same for every row from `50` to `99`.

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

/-- The stored row `50` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row050 :
    slotLookup (224 * 601) 0 8 opLamF0 50 = opLamFieldRow 0 50 := by
  cega

/-- The stored row `51` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row051 :
    slotLookup (224 * 601) 0 8 opLamF0 51 = opLamFieldRow 0 51 := by
  cega

/-- The stored row `52` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row052 :
    slotLookup (224 * 601) 0 8 opLamF0 52 = opLamFieldRow 0 52 := by
  cega

/-- The stored row `53` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row053 :
    slotLookup (224 * 601) 0 8 opLamF0 53 = opLamFieldRow 0 53 := by
  cega

/-- The stored row `54` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row054 :
    slotLookup (224 * 601) 0 8 opLamF0 54 = opLamFieldRow 0 54 := by
  cega

/-- The stored row `55` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row055 :
    slotLookup (224 * 601) 0 8 opLamF0 55 = opLamFieldRow 0 55 := by
  cega

/-- The stored row `56` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row056 :
    slotLookup (224 * 601) 0 8 opLamF0 56 = opLamFieldRow 0 56 := by
  cega

/-- The stored row `57` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row057 :
    slotLookup (224 * 601) 0 8 opLamF0 57 = opLamFieldRow 0 57 := by
  cega

/-- The stored row `58` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row058 :
    slotLookup (224 * 601) 0 8 opLamF0 58 = opLamFieldRow 0 58 := by
  cega

/-- The stored row `59` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row059 :
    slotLookup (224 * 601) 0 8 opLamF0 59 = opLamFieldRow 0 59 := by
  cega

/-- The stored row `60` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row060 :
    slotLookup (224 * 601) 0 8 opLamF0 60 = opLamFieldRow 0 60 := by
  cega

/-- The stored row `61` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row061 :
    slotLookup (224 * 601) 0 8 opLamF0 61 = opLamFieldRow 0 61 := by
  cega

/-- The stored row `62` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row062 :
    slotLookup (224 * 601) 0 8 opLamF0 62 = opLamFieldRow 0 62 := by
  cega

/-- The stored row `63` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row063 :
    slotLookup (224 * 601) 0 8 opLamF0 63 = opLamFieldRow 0 63 := by
  cega

/-- The stored row `64` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row064 :
    slotLookup (224 * 601) 0 8 opLamF0 64 = opLamFieldRow 0 64 := by
  cega

/-- The stored row `65` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row065 :
    slotLookup (224 * 601) 0 8 opLamF0 65 = opLamFieldRow 0 65 := by
  cega

/-- The stored row `66` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row066 :
    slotLookup (224 * 601) 0 8 opLamF0 66 = opLamFieldRow 0 66 := by
  cega

/-- The stored row `67` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row067 :
    slotLookup (224 * 601) 0 8 opLamF0 67 = opLamFieldRow 0 67 := by
  cega

/-- The stored row `68` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row068 :
    slotLookup (224 * 601) 0 8 opLamF0 68 = opLamFieldRow 0 68 := by
  cega

/-- The stored row `69` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row069 :
    slotLookup (224 * 601) 0 8 opLamF0 69 = opLamFieldRow 0 69 := by
  cega

/-- The stored row `70` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row070 :
    slotLookup (224 * 601) 0 8 opLamF0 70 = opLamFieldRow 0 70 := by
  cega

/-- The stored row `71` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row071 :
    slotLookup (224 * 601) 0 8 opLamF0 71 = opLamFieldRow 0 71 := by
  cega

/-- The stored row `72` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row072 :
    slotLookup (224 * 601) 0 8 opLamF0 72 = opLamFieldRow 0 72 := by
  cega

/-- The stored row `73` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row073 :
    slotLookup (224 * 601) 0 8 opLamF0 73 = opLamFieldRow 0 73 := by
  cega

/-- The stored row `74` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row074 :
    slotLookup (224 * 601) 0 8 opLamF0 74 = opLamFieldRow 0 74 := by
  cega

/-- The stored row `75` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row075 :
    slotLookup (224 * 601) 0 8 opLamF0 75 = opLamFieldRow 0 75 := by
  cega

/-- The stored row `76` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row076 :
    slotLookup (224 * 601) 0 8 opLamF0 76 = opLamFieldRow 0 76 := by
  cega

/-- The stored row `77` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row077 :
    slotLookup (224 * 601) 0 8 opLamF0 77 = opLamFieldRow 0 77 := by
  cega

/-- The stored row `78` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row078 :
    slotLookup (224 * 601) 0 8 opLamF0 78 = opLamFieldRow 0 78 := by
  cega

/-- The stored row `79` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row079 :
    slotLookup (224 * 601) 0 8 opLamF0 79 = opLamFieldRow 0 79 := by
  cega

/-- The stored row `80` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row080 :
    slotLookup (224 * 601) 0 8 opLamF0 80 = opLamFieldRow 0 80 := by
  cega

/-- The stored row `81` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row081 :
    slotLookup (224 * 601) 0 8 opLamF0 81 = opLamFieldRow 0 81 := by
  cega

/-- The stored row `82` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row082 :
    slotLookup (224 * 601) 0 8 opLamF0 82 = opLamFieldRow 0 82 := by
  cega

/-- The stored row `83` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row083 :
    slotLookup (224 * 601) 0 8 opLamF0 83 = opLamFieldRow 0 83 := by
  cega

/-- The stored row `84` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row084 :
    slotLookup (224 * 601) 0 8 opLamF0 84 = opLamFieldRow 0 84 := by
  cega

/-- The stored row `85` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row085 :
    slotLookup (224 * 601) 0 8 opLamF0 85 = opLamFieldRow 0 85 := by
  cega

/-- The stored row `86` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row086 :
    slotLookup (224 * 601) 0 8 opLamF0 86 = opLamFieldRow 0 86 := by
  cega

/-- The stored row `87` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row087 :
    slotLookup (224 * 601) 0 8 opLamF0 87 = opLamFieldRow 0 87 := by
  cega

/-- The stored row `88` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row088 :
    slotLookup (224 * 601) 0 8 opLamF0 88 = opLamFieldRow 0 88 := by
  cega

/-- The stored row `89` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row089 :
    slotLookup (224 * 601) 0 8 opLamF0 89 = opLamFieldRow 0 89 := by
  cega

/-- The stored row `90` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row090 :
    slotLookup (224 * 601) 0 8 opLamF0 90 = opLamFieldRow 0 90 := by
  cega

/-- The stored row `91` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row091 :
    slotLookup (224 * 601) 0 8 opLamF0 91 = opLamFieldRow 0 91 := by
  cega

/-- The stored row `92` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row092 :
    slotLookup (224 * 601) 0 8 opLamF0 92 = opLamFieldRow 0 92 := by
  cega

/-- The stored row `93` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row093 :
    slotLookup (224 * 601) 0 8 opLamF0 93 = opLamFieldRow 0 93 := by
  cega

/-- The stored row `94` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row094 :
    slotLookup (224 * 601) 0 8 opLamF0 94 = opLamFieldRow 0 94 := by
  cega

/-- The stored row `95` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row095 :
    slotLookup (224 * 601) 0 8 opLamF0 95 = opLamFieldRow 0 95 := by
  cega

/-- The stored row `96` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row096 :
    slotLookup (224 * 601) 0 8 opLamF0 96 = opLamFieldRow 0 96 := by
  cega

/-- The stored row `97` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row097 :
    slotLookup (224 * 601) 0 8 opLamF0 97 = opLamFieldRow 0 97 := by
  cega

/-- The stored row `98` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row098 :
    slotLookup (224 * 601) 0 8 opLamF0 98 = opLamFieldRow 0 98 := by
  cega

/-- The stored row `99` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row099 :
    slotLookup (224 * 601) 0 8 opLamF0 99 = opLamFieldRow 0 99 := by
  cega

/-- The stored rows `50` to `99` of the family `0` of the fields are the rows of the
program. -/
theorem opLamF0_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 opLamF0 l = opLamFieldRow 0 l := by
  interval_cases l
  exacts [opLamF0_row050, opLamF0_row051, opLamF0_row052, opLamF0_row053, opLamF0_row054,
    opLamF0_row055, opLamF0_row056, opLamF0_row057, opLamF0_row058, opLamF0_row059,
    opLamF0_row060, opLamF0_row061, opLamF0_row062, opLamF0_row063, opLamF0_row064,
    opLamF0_row065, opLamF0_row066, opLamF0_row067, opLamF0_row068, opLamF0_row069,
    opLamF0_row070, opLamF0_row071, opLamF0_row072, opLamF0_row073, opLamF0_row074,
    opLamF0_row075, opLamF0_row076, opLamF0_row077, opLamF0_row078, opLamF0_row079,
    opLamF0_row080, opLamF0_row081, opLamF0_row082, opLamF0_row083, opLamF0_row084,
    opLamF0_row085, opLamF0_row086, opLamF0_row087, opLamF0_row088, opLamF0_row089,
    opLamF0_row090, opLamF0_row091, opLamF0_row092, opLamF0_row093, opLamF0_row094,
    opLamF0_row095, opLamF0_row096, opLamF0_row097, opLamF0_row098, opLamF0_row099]

end NavierStokes.Nonuniqueness.Exact.November
