/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularRows
import Mathlib.Tactic.IntervalCases
import CAS.Numerics.Tactic

/-!
# The stored angular rows `50` to `99` of the family `7` of the odd fields

## Motivation

The literal `oddLam7` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `50` to `99` the rows `oddAngRow 224 7 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam7_row050` to `oddLam7_row099` (one example each): one stored row is the row of the
  program.
* `oddLam7_rows01`: the same for every row `l` with `50 ≤ l < 100`.

## Relations

`oddAngRow` (`Exact/OddPrograms/AngularRowPrograms.lean`); the literals of `AngularRows.lean`.
Collected in `AngularRowsCheck.lean`. The twin of the even family is `November.opLamF_row`
(`ExactCert/OperatorRows/LamRows.lean`).

## What stays open

Nothing beyond the checks.

Written by `Computation/Exact/generate-odd-program-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics

/-- The stored row `50` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row050 :
    slotLookup (224 * 601) 0 8 oddLam7 50 = oddAngRow 224 7 50 := by
  cega

/-- The stored row `51` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row051 :
    slotLookup (224 * 601) 0 8 oddLam7 51 = oddAngRow 224 7 51 := by
  cega

/-- The stored row `52` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row052 :
    slotLookup (224 * 601) 0 8 oddLam7 52 = oddAngRow 224 7 52 := by
  cega

/-- The stored row `53` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row053 :
    slotLookup (224 * 601) 0 8 oddLam7 53 = oddAngRow 224 7 53 := by
  cega

/-- The stored row `54` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row054 :
    slotLookup (224 * 601) 0 8 oddLam7 54 = oddAngRow 224 7 54 := by
  cega

/-- The stored row `55` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row055 :
    slotLookup (224 * 601) 0 8 oddLam7 55 = oddAngRow 224 7 55 := by
  cega

/-- The stored row `56` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row056 :
    slotLookup (224 * 601) 0 8 oddLam7 56 = oddAngRow 224 7 56 := by
  cega

/-- The stored row `57` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row057 :
    slotLookup (224 * 601) 0 8 oddLam7 57 = oddAngRow 224 7 57 := by
  cega

/-- The stored row `58` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row058 :
    slotLookup (224 * 601) 0 8 oddLam7 58 = oddAngRow 224 7 58 := by
  cega

/-- The stored row `59` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row059 :
    slotLookup (224 * 601) 0 8 oddLam7 59 = oddAngRow 224 7 59 := by
  cega

/-- The stored row `60` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row060 :
    slotLookup (224 * 601) 0 8 oddLam7 60 = oddAngRow 224 7 60 := by
  cega

/-- The stored row `61` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row061 :
    slotLookup (224 * 601) 0 8 oddLam7 61 = oddAngRow 224 7 61 := by
  cega

/-- The stored row `62` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row062 :
    slotLookup (224 * 601) 0 8 oddLam7 62 = oddAngRow 224 7 62 := by
  cega

/-- The stored row `63` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row063 :
    slotLookup (224 * 601) 0 8 oddLam7 63 = oddAngRow 224 7 63 := by
  cega

/-- The stored row `64` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row064 :
    slotLookup (224 * 601) 0 8 oddLam7 64 = oddAngRow 224 7 64 := by
  cega

/-- The stored row `65` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row065 :
    slotLookup (224 * 601) 0 8 oddLam7 65 = oddAngRow 224 7 65 := by
  cega

/-- The stored row `66` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row066 :
    slotLookup (224 * 601) 0 8 oddLam7 66 = oddAngRow 224 7 66 := by
  cega

/-- The stored row `67` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row067 :
    slotLookup (224 * 601) 0 8 oddLam7 67 = oddAngRow 224 7 67 := by
  cega

/-- The stored row `68` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row068 :
    slotLookup (224 * 601) 0 8 oddLam7 68 = oddAngRow 224 7 68 := by
  cega

/-- The stored row `69` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row069 :
    slotLookup (224 * 601) 0 8 oddLam7 69 = oddAngRow 224 7 69 := by
  cega

/-- The stored row `70` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row070 :
    slotLookup (224 * 601) 0 8 oddLam7 70 = oddAngRow 224 7 70 := by
  cega

/-- The stored row `71` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row071 :
    slotLookup (224 * 601) 0 8 oddLam7 71 = oddAngRow 224 7 71 := by
  cega

/-- The stored row `72` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row072 :
    slotLookup (224 * 601) 0 8 oddLam7 72 = oddAngRow 224 7 72 := by
  cega

/-- The stored row `73` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row073 :
    slotLookup (224 * 601) 0 8 oddLam7 73 = oddAngRow 224 7 73 := by
  cega

/-- The stored row `74` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row074 :
    slotLookup (224 * 601) 0 8 oddLam7 74 = oddAngRow 224 7 74 := by
  cega

/-- The stored row `75` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row075 :
    slotLookup (224 * 601) 0 8 oddLam7 75 = oddAngRow 224 7 75 := by
  cega

/-- The stored row `76` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row076 :
    slotLookup (224 * 601) 0 8 oddLam7 76 = oddAngRow 224 7 76 := by
  cega

/-- The stored row `77` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row077 :
    slotLookup (224 * 601) 0 8 oddLam7 77 = oddAngRow 224 7 77 := by
  cega

/-- The stored row `78` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row078 :
    slotLookup (224 * 601) 0 8 oddLam7 78 = oddAngRow 224 7 78 := by
  cega

/-- The stored row `79` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row079 :
    slotLookup (224 * 601) 0 8 oddLam7 79 = oddAngRow 224 7 79 := by
  cega

/-- The stored row `80` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row080 :
    slotLookup (224 * 601) 0 8 oddLam7 80 = oddAngRow 224 7 80 := by
  cega

/-- The stored row `81` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row081 :
    slotLookup (224 * 601) 0 8 oddLam7 81 = oddAngRow 224 7 81 := by
  cega

/-- The stored row `82` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row082 :
    slotLookup (224 * 601) 0 8 oddLam7 82 = oddAngRow 224 7 82 := by
  cega

/-- The stored row `83` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row083 :
    slotLookup (224 * 601) 0 8 oddLam7 83 = oddAngRow 224 7 83 := by
  cega

/-- The stored row `84` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row084 :
    slotLookup (224 * 601) 0 8 oddLam7 84 = oddAngRow 224 7 84 := by
  cega

/-- The stored row `85` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row085 :
    slotLookup (224 * 601) 0 8 oddLam7 85 = oddAngRow 224 7 85 := by
  cega

/-- The stored row `86` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row086 :
    slotLookup (224 * 601) 0 8 oddLam7 86 = oddAngRow 224 7 86 := by
  cega

/-- The stored row `87` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row087 :
    slotLookup (224 * 601) 0 8 oddLam7 87 = oddAngRow 224 7 87 := by
  cega

/-- The stored row `88` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row088 :
    slotLookup (224 * 601) 0 8 oddLam7 88 = oddAngRow 224 7 88 := by
  cega

/-- The stored row `89` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row089 :
    slotLookup (224 * 601) 0 8 oddLam7 89 = oddAngRow 224 7 89 := by
  cega

/-- The stored row `90` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row090 :
    slotLookup (224 * 601) 0 8 oddLam7 90 = oddAngRow 224 7 90 := by
  cega

/-- The stored row `91` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row091 :
    slotLookup (224 * 601) 0 8 oddLam7 91 = oddAngRow 224 7 91 := by
  cega

/-- The stored row `92` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row092 :
    slotLookup (224 * 601) 0 8 oddLam7 92 = oddAngRow 224 7 92 := by
  cega

/-- The stored row `93` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row093 :
    slotLookup (224 * 601) 0 8 oddLam7 93 = oddAngRow 224 7 93 := by
  cega

/-- The stored row `94` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row094 :
    slotLookup (224 * 601) 0 8 oddLam7 94 = oddAngRow 224 7 94 := by
  cega

/-- The stored row `95` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row095 :
    slotLookup (224 * 601) 0 8 oddLam7 95 = oddAngRow 224 7 95 := by
  cega

/-- The stored row `96` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row096 :
    slotLookup (224 * 601) 0 8 oddLam7 96 = oddAngRow 224 7 96 := by
  cega

/-- The stored row `97` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row097 :
    slotLookup (224 * 601) 0 8 oddLam7 97 = oddAngRow 224 7 97 := by
  cega

/-- The stored row `98` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row098 :
    slotLookup (224 * 601) 0 8 oddLam7 98 = oddAngRow 224 7 98 := by
  cega

/-- The stored row `99` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row099 :
    slotLookup (224 * 601) 0 8 oddLam7 99 = oddAngRow 224 7 99 := by
  cega

/-- The stored rows `50` to `99` of the family `7` of the odd fields are the rows of the program. -/
theorem oddLam7_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 oddLam7 l = oddAngRow 224 7 l := by
  interval_cases l
  exacts [oddLam7_row050, oddLam7_row051, oddLam7_row052, oddLam7_row053, oddLam7_row054,
    oddLam7_row055, oddLam7_row056, oddLam7_row057, oddLam7_row058, oddLam7_row059,
    oddLam7_row060, oddLam7_row061, oddLam7_row062, oddLam7_row063, oddLam7_row064,
    oddLam7_row065, oddLam7_row066, oddLam7_row067, oddLam7_row068, oddLam7_row069,
    oddLam7_row070, oddLam7_row071, oddLam7_row072, oddLam7_row073, oddLam7_row074,
    oddLam7_row075, oddLam7_row076, oddLam7_row077, oddLam7_row078, oddLam7_row079,
    oddLam7_row080, oddLam7_row081, oddLam7_row082, oddLam7_row083, oddLam7_row084,
    oddLam7_row085, oddLam7_row086, oddLam7_row087, oddLam7_row088, oddLam7_row089,
    oddLam7_row090, oddLam7_row091, oddLam7_row092, oddLam7_row093, oddLam7_row094,
    oddLam7_row095, oddLam7_row096, oddLam7_row097, oddLam7_row098, oddLam7_row099]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
