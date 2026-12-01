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
# The stored angular rows `50` to `99` of the family `9` of the odd fields

## Motivation

The literal `oddLam9` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `50` to `99` the rows `oddAngRow 224 9 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam9_row050` to `oddLam9_row099` (one example each): one stored row is the row of the
  program.
* `oddLam9_rows01`: the same for every row `l` with `50 ≤ l < 100`.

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

/-- The stored row `50` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row050 :
    slotLookup (224 * 601) 0 8 oddLam9 50 = oddAngRow 224 9 50 := by
  cega

/-- The stored row `51` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row051 :
    slotLookup (224 * 601) 0 8 oddLam9 51 = oddAngRow 224 9 51 := by
  cega

/-- The stored row `52` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row052 :
    slotLookup (224 * 601) 0 8 oddLam9 52 = oddAngRow 224 9 52 := by
  cega

/-- The stored row `53` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row053 :
    slotLookup (224 * 601) 0 8 oddLam9 53 = oddAngRow 224 9 53 := by
  cega

/-- The stored row `54` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row054 :
    slotLookup (224 * 601) 0 8 oddLam9 54 = oddAngRow 224 9 54 := by
  cega

/-- The stored row `55` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row055 :
    slotLookup (224 * 601) 0 8 oddLam9 55 = oddAngRow 224 9 55 := by
  cega

/-- The stored row `56` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row056 :
    slotLookup (224 * 601) 0 8 oddLam9 56 = oddAngRow 224 9 56 := by
  cega

/-- The stored row `57` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row057 :
    slotLookup (224 * 601) 0 8 oddLam9 57 = oddAngRow 224 9 57 := by
  cega

/-- The stored row `58` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row058 :
    slotLookup (224 * 601) 0 8 oddLam9 58 = oddAngRow 224 9 58 := by
  cega

/-- The stored row `59` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row059 :
    slotLookup (224 * 601) 0 8 oddLam9 59 = oddAngRow 224 9 59 := by
  cega

/-- The stored row `60` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row060 :
    slotLookup (224 * 601) 0 8 oddLam9 60 = oddAngRow 224 9 60 := by
  cega

/-- The stored row `61` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row061 :
    slotLookup (224 * 601) 0 8 oddLam9 61 = oddAngRow 224 9 61 := by
  cega

/-- The stored row `62` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row062 :
    slotLookup (224 * 601) 0 8 oddLam9 62 = oddAngRow 224 9 62 := by
  cega

/-- The stored row `63` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row063 :
    slotLookup (224 * 601) 0 8 oddLam9 63 = oddAngRow 224 9 63 := by
  cega

/-- The stored row `64` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row064 :
    slotLookup (224 * 601) 0 8 oddLam9 64 = oddAngRow 224 9 64 := by
  cega

/-- The stored row `65` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row065 :
    slotLookup (224 * 601) 0 8 oddLam9 65 = oddAngRow 224 9 65 := by
  cega

/-- The stored row `66` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row066 :
    slotLookup (224 * 601) 0 8 oddLam9 66 = oddAngRow 224 9 66 := by
  cega

/-- The stored row `67` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row067 :
    slotLookup (224 * 601) 0 8 oddLam9 67 = oddAngRow 224 9 67 := by
  cega

/-- The stored row `68` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row068 :
    slotLookup (224 * 601) 0 8 oddLam9 68 = oddAngRow 224 9 68 := by
  cega

/-- The stored row `69` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row069 :
    slotLookup (224 * 601) 0 8 oddLam9 69 = oddAngRow 224 9 69 := by
  cega

/-- The stored row `70` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row070 :
    slotLookup (224 * 601) 0 8 oddLam9 70 = oddAngRow 224 9 70 := by
  cega

/-- The stored row `71` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row071 :
    slotLookup (224 * 601) 0 8 oddLam9 71 = oddAngRow 224 9 71 := by
  cega

/-- The stored row `72` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row072 :
    slotLookup (224 * 601) 0 8 oddLam9 72 = oddAngRow 224 9 72 := by
  cega

/-- The stored row `73` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row073 :
    slotLookup (224 * 601) 0 8 oddLam9 73 = oddAngRow 224 9 73 := by
  cega

/-- The stored row `74` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row074 :
    slotLookup (224 * 601) 0 8 oddLam9 74 = oddAngRow 224 9 74 := by
  cega

/-- The stored row `75` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row075 :
    slotLookup (224 * 601) 0 8 oddLam9 75 = oddAngRow 224 9 75 := by
  cega

/-- The stored row `76` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row076 :
    slotLookup (224 * 601) 0 8 oddLam9 76 = oddAngRow 224 9 76 := by
  cega

/-- The stored row `77` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row077 :
    slotLookup (224 * 601) 0 8 oddLam9 77 = oddAngRow 224 9 77 := by
  cega

/-- The stored row `78` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row078 :
    slotLookup (224 * 601) 0 8 oddLam9 78 = oddAngRow 224 9 78 := by
  cega

/-- The stored row `79` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row079 :
    slotLookup (224 * 601) 0 8 oddLam9 79 = oddAngRow 224 9 79 := by
  cega

/-- The stored row `80` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row080 :
    slotLookup (224 * 601) 0 8 oddLam9 80 = oddAngRow 224 9 80 := by
  cega

/-- The stored row `81` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row081 :
    slotLookup (224 * 601) 0 8 oddLam9 81 = oddAngRow 224 9 81 := by
  cega

/-- The stored row `82` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row082 :
    slotLookup (224 * 601) 0 8 oddLam9 82 = oddAngRow 224 9 82 := by
  cega

/-- The stored row `83` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row083 :
    slotLookup (224 * 601) 0 8 oddLam9 83 = oddAngRow 224 9 83 := by
  cega

/-- The stored row `84` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row084 :
    slotLookup (224 * 601) 0 8 oddLam9 84 = oddAngRow 224 9 84 := by
  cega

/-- The stored row `85` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row085 :
    slotLookup (224 * 601) 0 8 oddLam9 85 = oddAngRow 224 9 85 := by
  cega

/-- The stored row `86` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row086 :
    slotLookup (224 * 601) 0 8 oddLam9 86 = oddAngRow 224 9 86 := by
  cega

/-- The stored row `87` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row087 :
    slotLookup (224 * 601) 0 8 oddLam9 87 = oddAngRow 224 9 87 := by
  cega

/-- The stored row `88` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row088 :
    slotLookup (224 * 601) 0 8 oddLam9 88 = oddAngRow 224 9 88 := by
  cega

/-- The stored row `89` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row089 :
    slotLookup (224 * 601) 0 8 oddLam9 89 = oddAngRow 224 9 89 := by
  cega

/-- The stored row `90` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row090 :
    slotLookup (224 * 601) 0 8 oddLam9 90 = oddAngRow 224 9 90 := by
  cega

/-- The stored row `91` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row091 :
    slotLookup (224 * 601) 0 8 oddLam9 91 = oddAngRow 224 9 91 := by
  cega

/-- The stored row `92` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row092 :
    slotLookup (224 * 601) 0 8 oddLam9 92 = oddAngRow 224 9 92 := by
  cega

/-- The stored row `93` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row093 :
    slotLookup (224 * 601) 0 8 oddLam9 93 = oddAngRow 224 9 93 := by
  cega

/-- The stored row `94` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row094 :
    slotLookup (224 * 601) 0 8 oddLam9 94 = oddAngRow 224 9 94 := by
  cega

/-- The stored row `95` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row095 :
    slotLookup (224 * 601) 0 8 oddLam9 95 = oddAngRow 224 9 95 := by
  cega

/-- The stored row `96` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row096 :
    slotLookup (224 * 601) 0 8 oddLam9 96 = oddAngRow 224 9 96 := by
  cega

/-- The stored row `97` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row097 :
    slotLookup (224 * 601) 0 8 oddLam9 97 = oddAngRow 224 9 97 := by
  cega

/-- The stored row `98` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row098 :
    slotLookup (224 * 601) 0 8 oddLam9 98 = oddAngRow 224 9 98 := by
  cega

/-- The stored row `99` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row099 :
    slotLookup (224 * 601) 0 8 oddLam9 99 = oddAngRow 224 9 99 := by
  cega

/-- The stored rows `50` to `99` of the family `9` of the odd fields are the rows of the program. -/
theorem oddLam9_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 oddLam9 l = oddAngRow 224 9 l := by
  interval_cases l
  exacts [oddLam9_row050, oddLam9_row051, oddLam9_row052, oddLam9_row053, oddLam9_row054,
    oddLam9_row055, oddLam9_row056, oddLam9_row057, oddLam9_row058, oddLam9_row059,
    oddLam9_row060, oddLam9_row061, oddLam9_row062, oddLam9_row063, oddLam9_row064,
    oddLam9_row065, oddLam9_row066, oddLam9_row067, oddLam9_row068, oddLam9_row069,
    oddLam9_row070, oddLam9_row071, oddLam9_row072, oddLam9_row073, oddLam9_row074,
    oddLam9_row075, oddLam9_row076, oddLam9_row077, oddLam9_row078, oddLam9_row079,
    oddLam9_row080, oddLam9_row081, oddLam9_row082, oddLam9_row083, oddLam9_row084,
    oddLam9_row085, oddLam9_row086, oddLam9_row087, oddLam9_row088, oddLam9_row089,
    oddLam9_row090, oddLam9_row091, oddLam9_row092, oddLam9_row093, oddLam9_row094,
    oddLam9_row095, oddLam9_row096, oddLam9_row097, oddLam9_row098, oddLam9_row099]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
