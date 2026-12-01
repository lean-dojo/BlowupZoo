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
# The stored angular rows `50` to `99` of the family `1` of the odd fields

## Motivation

The literal `oddLam1` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `50` to `99` the rows `oddAngRow 224 1 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam1_row050` to `oddLam1_row099` (one example each): one stored row is the row of the
  program.
* `oddLam1_rows01`: the same for every row `l` with `50 ≤ l < 100`.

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

/-- The stored row `50` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row050 :
    slotLookup (224 * 601) 0 8 oddLam1 50 = oddAngRow 224 1 50 := by
  cega

/-- The stored row `51` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row051 :
    slotLookup (224 * 601) 0 8 oddLam1 51 = oddAngRow 224 1 51 := by
  cega

/-- The stored row `52` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row052 :
    slotLookup (224 * 601) 0 8 oddLam1 52 = oddAngRow 224 1 52 := by
  cega

/-- The stored row `53` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row053 :
    slotLookup (224 * 601) 0 8 oddLam1 53 = oddAngRow 224 1 53 := by
  cega

/-- The stored row `54` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row054 :
    slotLookup (224 * 601) 0 8 oddLam1 54 = oddAngRow 224 1 54 := by
  cega

/-- The stored row `55` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row055 :
    slotLookup (224 * 601) 0 8 oddLam1 55 = oddAngRow 224 1 55 := by
  cega

/-- The stored row `56` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row056 :
    slotLookup (224 * 601) 0 8 oddLam1 56 = oddAngRow 224 1 56 := by
  cega

/-- The stored row `57` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row057 :
    slotLookup (224 * 601) 0 8 oddLam1 57 = oddAngRow 224 1 57 := by
  cega

/-- The stored row `58` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row058 :
    slotLookup (224 * 601) 0 8 oddLam1 58 = oddAngRow 224 1 58 := by
  cega

/-- The stored row `59` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row059 :
    slotLookup (224 * 601) 0 8 oddLam1 59 = oddAngRow 224 1 59 := by
  cega

/-- The stored row `60` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row060 :
    slotLookup (224 * 601) 0 8 oddLam1 60 = oddAngRow 224 1 60 := by
  cega

/-- The stored row `61` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row061 :
    slotLookup (224 * 601) 0 8 oddLam1 61 = oddAngRow 224 1 61 := by
  cega

/-- The stored row `62` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row062 :
    slotLookup (224 * 601) 0 8 oddLam1 62 = oddAngRow 224 1 62 := by
  cega

/-- The stored row `63` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row063 :
    slotLookup (224 * 601) 0 8 oddLam1 63 = oddAngRow 224 1 63 := by
  cega

/-- The stored row `64` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row064 :
    slotLookup (224 * 601) 0 8 oddLam1 64 = oddAngRow 224 1 64 := by
  cega

/-- The stored row `65` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row065 :
    slotLookup (224 * 601) 0 8 oddLam1 65 = oddAngRow 224 1 65 := by
  cega

/-- The stored row `66` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row066 :
    slotLookup (224 * 601) 0 8 oddLam1 66 = oddAngRow 224 1 66 := by
  cega

/-- The stored row `67` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row067 :
    slotLookup (224 * 601) 0 8 oddLam1 67 = oddAngRow 224 1 67 := by
  cega

/-- The stored row `68` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row068 :
    slotLookup (224 * 601) 0 8 oddLam1 68 = oddAngRow 224 1 68 := by
  cega

/-- The stored row `69` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row069 :
    slotLookup (224 * 601) 0 8 oddLam1 69 = oddAngRow 224 1 69 := by
  cega

/-- The stored row `70` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row070 :
    slotLookup (224 * 601) 0 8 oddLam1 70 = oddAngRow 224 1 70 := by
  cega

/-- The stored row `71` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row071 :
    slotLookup (224 * 601) 0 8 oddLam1 71 = oddAngRow 224 1 71 := by
  cega

/-- The stored row `72` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row072 :
    slotLookup (224 * 601) 0 8 oddLam1 72 = oddAngRow 224 1 72 := by
  cega

/-- The stored row `73` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row073 :
    slotLookup (224 * 601) 0 8 oddLam1 73 = oddAngRow 224 1 73 := by
  cega

/-- The stored row `74` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row074 :
    slotLookup (224 * 601) 0 8 oddLam1 74 = oddAngRow 224 1 74 := by
  cega

/-- The stored row `75` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row075 :
    slotLookup (224 * 601) 0 8 oddLam1 75 = oddAngRow 224 1 75 := by
  cega

/-- The stored row `76` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row076 :
    slotLookup (224 * 601) 0 8 oddLam1 76 = oddAngRow 224 1 76 := by
  cega

/-- The stored row `77` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row077 :
    slotLookup (224 * 601) 0 8 oddLam1 77 = oddAngRow 224 1 77 := by
  cega

/-- The stored row `78` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row078 :
    slotLookup (224 * 601) 0 8 oddLam1 78 = oddAngRow 224 1 78 := by
  cega

/-- The stored row `79` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row079 :
    slotLookup (224 * 601) 0 8 oddLam1 79 = oddAngRow 224 1 79 := by
  cega

/-- The stored row `80` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row080 :
    slotLookup (224 * 601) 0 8 oddLam1 80 = oddAngRow 224 1 80 := by
  cega

/-- The stored row `81` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row081 :
    slotLookup (224 * 601) 0 8 oddLam1 81 = oddAngRow 224 1 81 := by
  cega

/-- The stored row `82` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row082 :
    slotLookup (224 * 601) 0 8 oddLam1 82 = oddAngRow 224 1 82 := by
  cega

/-- The stored row `83` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row083 :
    slotLookup (224 * 601) 0 8 oddLam1 83 = oddAngRow 224 1 83 := by
  cega

/-- The stored row `84` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row084 :
    slotLookup (224 * 601) 0 8 oddLam1 84 = oddAngRow 224 1 84 := by
  cega

/-- The stored row `85` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row085 :
    slotLookup (224 * 601) 0 8 oddLam1 85 = oddAngRow 224 1 85 := by
  cega

/-- The stored row `86` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row086 :
    slotLookup (224 * 601) 0 8 oddLam1 86 = oddAngRow 224 1 86 := by
  cega

/-- The stored row `87` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row087 :
    slotLookup (224 * 601) 0 8 oddLam1 87 = oddAngRow 224 1 87 := by
  cega

/-- The stored row `88` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row088 :
    slotLookup (224 * 601) 0 8 oddLam1 88 = oddAngRow 224 1 88 := by
  cega

/-- The stored row `89` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row089 :
    slotLookup (224 * 601) 0 8 oddLam1 89 = oddAngRow 224 1 89 := by
  cega

/-- The stored row `90` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row090 :
    slotLookup (224 * 601) 0 8 oddLam1 90 = oddAngRow 224 1 90 := by
  cega

/-- The stored row `91` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row091 :
    slotLookup (224 * 601) 0 8 oddLam1 91 = oddAngRow 224 1 91 := by
  cega

/-- The stored row `92` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row092 :
    slotLookup (224 * 601) 0 8 oddLam1 92 = oddAngRow 224 1 92 := by
  cega

/-- The stored row `93` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row093 :
    slotLookup (224 * 601) 0 8 oddLam1 93 = oddAngRow 224 1 93 := by
  cega

/-- The stored row `94` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row094 :
    slotLookup (224 * 601) 0 8 oddLam1 94 = oddAngRow 224 1 94 := by
  cega

/-- The stored row `95` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row095 :
    slotLookup (224 * 601) 0 8 oddLam1 95 = oddAngRow 224 1 95 := by
  cega

/-- The stored row `96` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row096 :
    slotLookup (224 * 601) 0 8 oddLam1 96 = oddAngRow 224 1 96 := by
  cega

/-- The stored row `97` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row097 :
    slotLookup (224 * 601) 0 8 oddLam1 97 = oddAngRow 224 1 97 := by
  cega

/-- The stored row `98` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row098 :
    slotLookup (224 * 601) 0 8 oddLam1 98 = oddAngRow 224 1 98 := by
  cega

/-- The stored row `99` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row099 :
    slotLookup (224 * 601) 0 8 oddLam1 99 = oddAngRow 224 1 99 := by
  cega

/-- The stored rows `50` to `99` of the family `1` of the odd fields are the rows of the program. -/
theorem oddLam1_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 oddLam1 l = oddAngRow 224 1 l := by
  interval_cases l
  exacts [oddLam1_row050, oddLam1_row051, oddLam1_row052, oddLam1_row053, oddLam1_row054,
    oddLam1_row055, oddLam1_row056, oddLam1_row057, oddLam1_row058, oddLam1_row059,
    oddLam1_row060, oddLam1_row061, oddLam1_row062, oddLam1_row063, oddLam1_row064,
    oddLam1_row065, oddLam1_row066, oddLam1_row067, oddLam1_row068, oddLam1_row069,
    oddLam1_row070, oddLam1_row071, oddLam1_row072, oddLam1_row073, oddLam1_row074,
    oddLam1_row075, oddLam1_row076, oddLam1_row077, oddLam1_row078, oddLam1_row079,
    oddLam1_row080, oddLam1_row081, oddLam1_row082, oddLam1_row083, oddLam1_row084,
    oddLam1_row085, oddLam1_row086, oddLam1_row087, oddLam1_row088, oddLam1_row089,
    oddLam1_row090, oddLam1_row091, oddLam1_row092, oddLam1_row093, oddLam1_row094,
    oddLam1_row095, oddLam1_row096, oddLam1_row097, oddLam1_row098, oddLam1_row099]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
