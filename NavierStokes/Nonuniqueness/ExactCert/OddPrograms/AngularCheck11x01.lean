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
# The stored angular rows `50` to `99` of the family `11` of the odd fields

## Motivation

The literal `oddLam11` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `50` to `99` the rows `oddAngRow 224 11 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam11_row050` to `oddLam11_row099` (one example each): one stored row is the row of the
  program.
* `oddLam11_rows01`: the same for every row `l` with `50 ≤ l < 100`.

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

/-- The stored row `50` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row050 :
    slotLookup (224 * 601) 0 8 oddLam11 50 = oddAngRow 224 11 50 := by
  cega

/-- The stored row `51` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row051 :
    slotLookup (224 * 601) 0 8 oddLam11 51 = oddAngRow 224 11 51 := by
  cega

/-- The stored row `52` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row052 :
    slotLookup (224 * 601) 0 8 oddLam11 52 = oddAngRow 224 11 52 := by
  cega

/-- The stored row `53` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row053 :
    slotLookup (224 * 601) 0 8 oddLam11 53 = oddAngRow 224 11 53 := by
  cega

/-- The stored row `54` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row054 :
    slotLookup (224 * 601) 0 8 oddLam11 54 = oddAngRow 224 11 54 := by
  cega

/-- The stored row `55` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row055 :
    slotLookup (224 * 601) 0 8 oddLam11 55 = oddAngRow 224 11 55 := by
  cega

/-- The stored row `56` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row056 :
    slotLookup (224 * 601) 0 8 oddLam11 56 = oddAngRow 224 11 56 := by
  cega

/-- The stored row `57` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row057 :
    slotLookup (224 * 601) 0 8 oddLam11 57 = oddAngRow 224 11 57 := by
  cega

/-- The stored row `58` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row058 :
    slotLookup (224 * 601) 0 8 oddLam11 58 = oddAngRow 224 11 58 := by
  cega

/-- The stored row `59` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row059 :
    slotLookup (224 * 601) 0 8 oddLam11 59 = oddAngRow 224 11 59 := by
  cega

/-- The stored row `60` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row060 :
    slotLookup (224 * 601) 0 8 oddLam11 60 = oddAngRow 224 11 60 := by
  cega

/-- The stored row `61` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row061 :
    slotLookup (224 * 601) 0 8 oddLam11 61 = oddAngRow 224 11 61 := by
  cega

/-- The stored row `62` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row062 :
    slotLookup (224 * 601) 0 8 oddLam11 62 = oddAngRow 224 11 62 := by
  cega

/-- The stored row `63` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row063 :
    slotLookup (224 * 601) 0 8 oddLam11 63 = oddAngRow 224 11 63 := by
  cega

/-- The stored row `64` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row064 :
    slotLookup (224 * 601) 0 8 oddLam11 64 = oddAngRow 224 11 64 := by
  cega

/-- The stored row `65` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row065 :
    slotLookup (224 * 601) 0 8 oddLam11 65 = oddAngRow 224 11 65 := by
  cega

/-- The stored row `66` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row066 :
    slotLookup (224 * 601) 0 8 oddLam11 66 = oddAngRow 224 11 66 := by
  cega

/-- The stored row `67` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row067 :
    slotLookup (224 * 601) 0 8 oddLam11 67 = oddAngRow 224 11 67 := by
  cega

/-- The stored row `68` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row068 :
    slotLookup (224 * 601) 0 8 oddLam11 68 = oddAngRow 224 11 68 := by
  cega

/-- The stored row `69` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row069 :
    slotLookup (224 * 601) 0 8 oddLam11 69 = oddAngRow 224 11 69 := by
  cega

/-- The stored row `70` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row070 :
    slotLookup (224 * 601) 0 8 oddLam11 70 = oddAngRow 224 11 70 := by
  cega

/-- The stored row `71` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row071 :
    slotLookup (224 * 601) 0 8 oddLam11 71 = oddAngRow 224 11 71 := by
  cega

/-- The stored row `72` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row072 :
    slotLookup (224 * 601) 0 8 oddLam11 72 = oddAngRow 224 11 72 := by
  cega

/-- The stored row `73` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row073 :
    slotLookup (224 * 601) 0 8 oddLam11 73 = oddAngRow 224 11 73 := by
  cega

/-- The stored row `74` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row074 :
    slotLookup (224 * 601) 0 8 oddLam11 74 = oddAngRow 224 11 74 := by
  cega

/-- The stored row `75` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row075 :
    slotLookup (224 * 601) 0 8 oddLam11 75 = oddAngRow 224 11 75 := by
  cega

/-- The stored row `76` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row076 :
    slotLookup (224 * 601) 0 8 oddLam11 76 = oddAngRow 224 11 76 := by
  cega

/-- The stored row `77` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row077 :
    slotLookup (224 * 601) 0 8 oddLam11 77 = oddAngRow 224 11 77 := by
  cega

/-- The stored row `78` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row078 :
    slotLookup (224 * 601) 0 8 oddLam11 78 = oddAngRow 224 11 78 := by
  cega

/-- The stored row `79` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row079 :
    slotLookup (224 * 601) 0 8 oddLam11 79 = oddAngRow 224 11 79 := by
  cega

/-- The stored row `80` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row080 :
    slotLookup (224 * 601) 0 8 oddLam11 80 = oddAngRow 224 11 80 := by
  cega

/-- The stored row `81` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row081 :
    slotLookup (224 * 601) 0 8 oddLam11 81 = oddAngRow 224 11 81 := by
  cega

/-- The stored row `82` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row082 :
    slotLookup (224 * 601) 0 8 oddLam11 82 = oddAngRow 224 11 82 := by
  cega

/-- The stored row `83` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row083 :
    slotLookup (224 * 601) 0 8 oddLam11 83 = oddAngRow 224 11 83 := by
  cega

/-- The stored row `84` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row084 :
    slotLookup (224 * 601) 0 8 oddLam11 84 = oddAngRow 224 11 84 := by
  cega

/-- The stored row `85` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row085 :
    slotLookup (224 * 601) 0 8 oddLam11 85 = oddAngRow 224 11 85 := by
  cega

/-- The stored row `86` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row086 :
    slotLookup (224 * 601) 0 8 oddLam11 86 = oddAngRow 224 11 86 := by
  cega

/-- The stored row `87` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row087 :
    slotLookup (224 * 601) 0 8 oddLam11 87 = oddAngRow 224 11 87 := by
  cega

/-- The stored row `88` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row088 :
    slotLookup (224 * 601) 0 8 oddLam11 88 = oddAngRow 224 11 88 := by
  cega

/-- The stored row `89` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row089 :
    slotLookup (224 * 601) 0 8 oddLam11 89 = oddAngRow 224 11 89 := by
  cega

/-- The stored row `90` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row090 :
    slotLookup (224 * 601) 0 8 oddLam11 90 = oddAngRow 224 11 90 := by
  cega

/-- The stored row `91` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row091 :
    slotLookup (224 * 601) 0 8 oddLam11 91 = oddAngRow 224 11 91 := by
  cega

/-- The stored row `92` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row092 :
    slotLookup (224 * 601) 0 8 oddLam11 92 = oddAngRow 224 11 92 := by
  cega

/-- The stored row `93` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row093 :
    slotLookup (224 * 601) 0 8 oddLam11 93 = oddAngRow 224 11 93 := by
  cega

/-- The stored row `94` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row094 :
    slotLookup (224 * 601) 0 8 oddLam11 94 = oddAngRow 224 11 94 := by
  cega

/-- The stored row `95` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row095 :
    slotLookup (224 * 601) 0 8 oddLam11 95 = oddAngRow 224 11 95 := by
  cega

/-- The stored row `96` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row096 :
    slotLookup (224 * 601) 0 8 oddLam11 96 = oddAngRow 224 11 96 := by
  cega

/-- The stored row `97` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row097 :
    slotLookup (224 * 601) 0 8 oddLam11 97 = oddAngRow 224 11 97 := by
  cega

/-- The stored row `98` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row098 :
    slotLookup (224 * 601) 0 8 oddLam11 98 = oddAngRow 224 11 98 := by
  cega

/-- The stored row `99` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row099 :
    slotLookup (224 * 601) 0 8 oddLam11 99 = oddAngRow 224 11 99 := by
  cega

/-- The stored rows `50` to `99` of the family `11` of the odd fields are the rows of the
program. -/
theorem oddLam11_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 oddLam11 l = oddAngRow 224 11 l := by
  interval_cases l
  exacts [oddLam11_row050, oddLam11_row051, oddLam11_row052, oddLam11_row053, oddLam11_row054,
    oddLam11_row055, oddLam11_row056, oddLam11_row057, oddLam11_row058, oddLam11_row059,
    oddLam11_row060, oddLam11_row061, oddLam11_row062, oddLam11_row063, oddLam11_row064,
    oddLam11_row065, oddLam11_row066, oddLam11_row067, oddLam11_row068, oddLam11_row069,
    oddLam11_row070, oddLam11_row071, oddLam11_row072, oddLam11_row073, oddLam11_row074,
    oddLam11_row075, oddLam11_row076, oddLam11_row077, oddLam11_row078, oddLam11_row079,
    oddLam11_row080, oddLam11_row081, oddLam11_row082, oddLam11_row083, oddLam11_row084,
    oddLam11_row085, oddLam11_row086, oddLam11_row087, oddLam11_row088, oddLam11_row089,
    oddLam11_row090, oddLam11_row091, oddLam11_row092, oddLam11_row093, oddLam11_row094,
    oddLam11_row095, oddLam11_row096, oddLam11_row097, oddLam11_row098, oddLam11_row099]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
