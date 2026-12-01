/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `50` to `99` of the family `1` of the fields

## Motivation

The literal `opLamF1` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `50` to `99` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 1 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF1_row050` to `opLamF1_row099`: one stored row each is the
  row of the program.
* `opLamF1_rows01`: the same for every row from `50` to `99`.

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

/-- The stored row `50` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row050 :
    slotLookup (224 * 601) 0 8 opLamF1 50 = opLamFieldRow 1 50 := by
  cega

/-- The stored row `51` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row051 :
    slotLookup (224 * 601) 0 8 opLamF1 51 = opLamFieldRow 1 51 := by
  cega

/-- The stored row `52` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row052 :
    slotLookup (224 * 601) 0 8 opLamF1 52 = opLamFieldRow 1 52 := by
  cega

/-- The stored row `53` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row053 :
    slotLookup (224 * 601) 0 8 opLamF1 53 = opLamFieldRow 1 53 := by
  cega

/-- The stored row `54` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row054 :
    slotLookup (224 * 601) 0 8 opLamF1 54 = opLamFieldRow 1 54 := by
  cega

/-- The stored row `55` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row055 :
    slotLookup (224 * 601) 0 8 opLamF1 55 = opLamFieldRow 1 55 := by
  cega

/-- The stored row `56` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row056 :
    slotLookup (224 * 601) 0 8 opLamF1 56 = opLamFieldRow 1 56 := by
  cega

/-- The stored row `57` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row057 :
    slotLookup (224 * 601) 0 8 opLamF1 57 = opLamFieldRow 1 57 := by
  cega

/-- The stored row `58` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row058 :
    slotLookup (224 * 601) 0 8 opLamF1 58 = opLamFieldRow 1 58 := by
  cega

/-- The stored row `59` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row059 :
    slotLookup (224 * 601) 0 8 opLamF1 59 = opLamFieldRow 1 59 := by
  cega

/-- The stored row `60` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row060 :
    slotLookup (224 * 601) 0 8 opLamF1 60 = opLamFieldRow 1 60 := by
  cega

/-- The stored row `61` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row061 :
    slotLookup (224 * 601) 0 8 opLamF1 61 = opLamFieldRow 1 61 := by
  cega

/-- The stored row `62` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row062 :
    slotLookup (224 * 601) 0 8 opLamF1 62 = opLamFieldRow 1 62 := by
  cega

/-- The stored row `63` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row063 :
    slotLookup (224 * 601) 0 8 opLamF1 63 = opLamFieldRow 1 63 := by
  cega

/-- The stored row `64` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row064 :
    slotLookup (224 * 601) 0 8 opLamF1 64 = opLamFieldRow 1 64 := by
  cega

/-- The stored row `65` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row065 :
    slotLookup (224 * 601) 0 8 opLamF1 65 = opLamFieldRow 1 65 := by
  cega

/-- The stored row `66` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row066 :
    slotLookup (224 * 601) 0 8 opLamF1 66 = opLamFieldRow 1 66 := by
  cega

/-- The stored row `67` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row067 :
    slotLookup (224 * 601) 0 8 opLamF1 67 = opLamFieldRow 1 67 := by
  cega

/-- The stored row `68` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row068 :
    slotLookup (224 * 601) 0 8 opLamF1 68 = opLamFieldRow 1 68 := by
  cega

/-- The stored row `69` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row069 :
    slotLookup (224 * 601) 0 8 opLamF1 69 = opLamFieldRow 1 69 := by
  cega

/-- The stored row `70` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row070 :
    slotLookup (224 * 601) 0 8 opLamF1 70 = opLamFieldRow 1 70 := by
  cega

/-- The stored row `71` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row071 :
    slotLookup (224 * 601) 0 8 opLamF1 71 = opLamFieldRow 1 71 := by
  cega

/-- The stored row `72` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row072 :
    slotLookup (224 * 601) 0 8 opLamF1 72 = opLamFieldRow 1 72 := by
  cega

/-- The stored row `73` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row073 :
    slotLookup (224 * 601) 0 8 opLamF1 73 = opLamFieldRow 1 73 := by
  cega

/-- The stored row `74` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row074 :
    slotLookup (224 * 601) 0 8 opLamF1 74 = opLamFieldRow 1 74 := by
  cega

/-- The stored row `75` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row075 :
    slotLookup (224 * 601) 0 8 opLamF1 75 = opLamFieldRow 1 75 := by
  cega

/-- The stored row `76` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row076 :
    slotLookup (224 * 601) 0 8 opLamF1 76 = opLamFieldRow 1 76 := by
  cega

/-- The stored row `77` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row077 :
    slotLookup (224 * 601) 0 8 opLamF1 77 = opLamFieldRow 1 77 := by
  cega

/-- The stored row `78` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row078 :
    slotLookup (224 * 601) 0 8 opLamF1 78 = opLamFieldRow 1 78 := by
  cega

/-- The stored row `79` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row079 :
    slotLookup (224 * 601) 0 8 opLamF1 79 = opLamFieldRow 1 79 := by
  cega

/-- The stored row `80` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row080 :
    slotLookup (224 * 601) 0 8 opLamF1 80 = opLamFieldRow 1 80 := by
  cega

/-- The stored row `81` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row081 :
    slotLookup (224 * 601) 0 8 opLamF1 81 = opLamFieldRow 1 81 := by
  cega

/-- The stored row `82` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row082 :
    slotLookup (224 * 601) 0 8 opLamF1 82 = opLamFieldRow 1 82 := by
  cega

/-- The stored row `83` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row083 :
    slotLookup (224 * 601) 0 8 opLamF1 83 = opLamFieldRow 1 83 := by
  cega

/-- The stored row `84` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row084 :
    slotLookup (224 * 601) 0 8 opLamF1 84 = opLamFieldRow 1 84 := by
  cega

/-- The stored row `85` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row085 :
    slotLookup (224 * 601) 0 8 opLamF1 85 = opLamFieldRow 1 85 := by
  cega

/-- The stored row `86` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row086 :
    slotLookup (224 * 601) 0 8 opLamF1 86 = opLamFieldRow 1 86 := by
  cega

/-- The stored row `87` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row087 :
    slotLookup (224 * 601) 0 8 opLamF1 87 = opLamFieldRow 1 87 := by
  cega

/-- The stored row `88` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row088 :
    slotLookup (224 * 601) 0 8 opLamF1 88 = opLamFieldRow 1 88 := by
  cega

/-- The stored row `89` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row089 :
    slotLookup (224 * 601) 0 8 opLamF1 89 = opLamFieldRow 1 89 := by
  cega

/-- The stored row `90` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row090 :
    slotLookup (224 * 601) 0 8 opLamF1 90 = opLamFieldRow 1 90 := by
  cega

/-- The stored row `91` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row091 :
    slotLookup (224 * 601) 0 8 opLamF1 91 = opLamFieldRow 1 91 := by
  cega

/-- The stored row `92` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row092 :
    slotLookup (224 * 601) 0 8 opLamF1 92 = opLamFieldRow 1 92 := by
  cega

/-- The stored row `93` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row093 :
    slotLookup (224 * 601) 0 8 opLamF1 93 = opLamFieldRow 1 93 := by
  cega

/-- The stored row `94` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row094 :
    slotLookup (224 * 601) 0 8 opLamF1 94 = opLamFieldRow 1 94 := by
  cega

/-- The stored row `95` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row095 :
    slotLookup (224 * 601) 0 8 opLamF1 95 = opLamFieldRow 1 95 := by
  cega

/-- The stored row `96` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row096 :
    slotLookup (224 * 601) 0 8 opLamF1 96 = opLamFieldRow 1 96 := by
  cega

/-- The stored row `97` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row097 :
    slotLookup (224 * 601) 0 8 opLamF1 97 = opLamFieldRow 1 97 := by
  cega

/-- The stored row `98` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row098 :
    slotLookup (224 * 601) 0 8 opLamF1 98 = opLamFieldRow 1 98 := by
  cega

/-- The stored row `99` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row099 :
    slotLookup (224 * 601) 0 8 opLamF1 99 = opLamFieldRow 1 99 := by
  cega

/-- The stored rows `50` to `99` of the family `1` of the fields are the rows of the
program. -/
theorem opLamF1_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 opLamF1 l = opLamFieldRow 1 l := by
  interval_cases l
  exacts [opLamF1_row050, opLamF1_row051, opLamF1_row052, opLamF1_row053, opLamF1_row054,
    opLamF1_row055, opLamF1_row056, opLamF1_row057, opLamF1_row058, opLamF1_row059,
    opLamF1_row060, opLamF1_row061, opLamF1_row062, opLamF1_row063, opLamF1_row064,
    opLamF1_row065, opLamF1_row066, opLamF1_row067, opLamF1_row068, opLamF1_row069,
    opLamF1_row070, opLamF1_row071, opLamF1_row072, opLamF1_row073, opLamF1_row074,
    opLamF1_row075, opLamF1_row076, opLamF1_row077, opLamF1_row078, opLamF1_row079,
    opLamF1_row080, opLamF1_row081, opLamF1_row082, opLamF1_row083, opLamF1_row084,
    opLamF1_row085, opLamF1_row086, opLamF1_row087, opLamF1_row088, opLamF1_row089,
    opLamF1_row090, opLamF1_row091, opLamF1_row092, opLamF1_row093, opLamF1_row094,
    opLamF1_row095, opLamF1_row096, opLamF1_row097, opLamF1_row098, opLamF1_row099]

end NavierStokes.Nonuniqueness.Exact.November
