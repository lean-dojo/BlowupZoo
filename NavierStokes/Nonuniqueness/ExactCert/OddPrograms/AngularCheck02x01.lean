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
# The stored angular rows `50` to `99` of the family `2` of the odd fields

## Motivation

The literal `oddLam2` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `50` to `99` the rows `oddAngRow 224 2 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam2_row050` to `oddLam2_row099` (one example each): one stored row is the row of the
  program.
* `oddLam2_rows01`: the same for every row `l` with `50 ≤ l < 100`.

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

/-- The stored row `50` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row050 :
    slotLookup (224 * 601) 0 8 oddLam2 50 = oddAngRow 224 2 50 := by
  cega

/-- The stored row `51` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row051 :
    slotLookup (224 * 601) 0 8 oddLam2 51 = oddAngRow 224 2 51 := by
  cega

/-- The stored row `52` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row052 :
    slotLookup (224 * 601) 0 8 oddLam2 52 = oddAngRow 224 2 52 := by
  cega

/-- The stored row `53` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row053 :
    slotLookup (224 * 601) 0 8 oddLam2 53 = oddAngRow 224 2 53 := by
  cega

/-- The stored row `54` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row054 :
    slotLookup (224 * 601) 0 8 oddLam2 54 = oddAngRow 224 2 54 := by
  cega

/-- The stored row `55` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row055 :
    slotLookup (224 * 601) 0 8 oddLam2 55 = oddAngRow 224 2 55 := by
  cega

/-- The stored row `56` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row056 :
    slotLookup (224 * 601) 0 8 oddLam2 56 = oddAngRow 224 2 56 := by
  cega

/-- The stored row `57` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row057 :
    slotLookup (224 * 601) 0 8 oddLam2 57 = oddAngRow 224 2 57 := by
  cega

/-- The stored row `58` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row058 :
    slotLookup (224 * 601) 0 8 oddLam2 58 = oddAngRow 224 2 58 := by
  cega

/-- The stored row `59` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row059 :
    slotLookup (224 * 601) 0 8 oddLam2 59 = oddAngRow 224 2 59 := by
  cega

/-- The stored row `60` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row060 :
    slotLookup (224 * 601) 0 8 oddLam2 60 = oddAngRow 224 2 60 := by
  cega

/-- The stored row `61` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row061 :
    slotLookup (224 * 601) 0 8 oddLam2 61 = oddAngRow 224 2 61 := by
  cega

/-- The stored row `62` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row062 :
    slotLookup (224 * 601) 0 8 oddLam2 62 = oddAngRow 224 2 62 := by
  cega

/-- The stored row `63` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row063 :
    slotLookup (224 * 601) 0 8 oddLam2 63 = oddAngRow 224 2 63 := by
  cega

/-- The stored row `64` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row064 :
    slotLookup (224 * 601) 0 8 oddLam2 64 = oddAngRow 224 2 64 := by
  cega

/-- The stored row `65` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row065 :
    slotLookup (224 * 601) 0 8 oddLam2 65 = oddAngRow 224 2 65 := by
  cega

/-- The stored row `66` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row066 :
    slotLookup (224 * 601) 0 8 oddLam2 66 = oddAngRow 224 2 66 := by
  cega

/-- The stored row `67` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row067 :
    slotLookup (224 * 601) 0 8 oddLam2 67 = oddAngRow 224 2 67 := by
  cega

/-- The stored row `68` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row068 :
    slotLookup (224 * 601) 0 8 oddLam2 68 = oddAngRow 224 2 68 := by
  cega

/-- The stored row `69` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row069 :
    slotLookup (224 * 601) 0 8 oddLam2 69 = oddAngRow 224 2 69 := by
  cega

/-- The stored row `70` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row070 :
    slotLookup (224 * 601) 0 8 oddLam2 70 = oddAngRow 224 2 70 := by
  cega

/-- The stored row `71` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row071 :
    slotLookup (224 * 601) 0 8 oddLam2 71 = oddAngRow 224 2 71 := by
  cega

/-- The stored row `72` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row072 :
    slotLookup (224 * 601) 0 8 oddLam2 72 = oddAngRow 224 2 72 := by
  cega

/-- The stored row `73` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row073 :
    slotLookup (224 * 601) 0 8 oddLam2 73 = oddAngRow 224 2 73 := by
  cega

/-- The stored row `74` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row074 :
    slotLookup (224 * 601) 0 8 oddLam2 74 = oddAngRow 224 2 74 := by
  cega

/-- The stored row `75` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row075 :
    slotLookup (224 * 601) 0 8 oddLam2 75 = oddAngRow 224 2 75 := by
  cega

/-- The stored row `76` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row076 :
    slotLookup (224 * 601) 0 8 oddLam2 76 = oddAngRow 224 2 76 := by
  cega

/-- The stored row `77` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row077 :
    slotLookup (224 * 601) 0 8 oddLam2 77 = oddAngRow 224 2 77 := by
  cega

/-- The stored row `78` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row078 :
    slotLookup (224 * 601) 0 8 oddLam2 78 = oddAngRow 224 2 78 := by
  cega

/-- The stored row `79` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row079 :
    slotLookup (224 * 601) 0 8 oddLam2 79 = oddAngRow 224 2 79 := by
  cega

/-- The stored row `80` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row080 :
    slotLookup (224 * 601) 0 8 oddLam2 80 = oddAngRow 224 2 80 := by
  cega

/-- The stored row `81` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row081 :
    slotLookup (224 * 601) 0 8 oddLam2 81 = oddAngRow 224 2 81 := by
  cega

/-- The stored row `82` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row082 :
    slotLookup (224 * 601) 0 8 oddLam2 82 = oddAngRow 224 2 82 := by
  cega

/-- The stored row `83` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row083 :
    slotLookup (224 * 601) 0 8 oddLam2 83 = oddAngRow 224 2 83 := by
  cega

/-- The stored row `84` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row084 :
    slotLookup (224 * 601) 0 8 oddLam2 84 = oddAngRow 224 2 84 := by
  cega

/-- The stored row `85` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row085 :
    slotLookup (224 * 601) 0 8 oddLam2 85 = oddAngRow 224 2 85 := by
  cega

/-- The stored row `86` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row086 :
    slotLookup (224 * 601) 0 8 oddLam2 86 = oddAngRow 224 2 86 := by
  cega

/-- The stored row `87` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row087 :
    slotLookup (224 * 601) 0 8 oddLam2 87 = oddAngRow 224 2 87 := by
  cega

/-- The stored row `88` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row088 :
    slotLookup (224 * 601) 0 8 oddLam2 88 = oddAngRow 224 2 88 := by
  cega

/-- The stored row `89` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row089 :
    slotLookup (224 * 601) 0 8 oddLam2 89 = oddAngRow 224 2 89 := by
  cega

/-- The stored row `90` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row090 :
    slotLookup (224 * 601) 0 8 oddLam2 90 = oddAngRow 224 2 90 := by
  cega

/-- The stored row `91` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row091 :
    slotLookup (224 * 601) 0 8 oddLam2 91 = oddAngRow 224 2 91 := by
  cega

/-- The stored row `92` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row092 :
    slotLookup (224 * 601) 0 8 oddLam2 92 = oddAngRow 224 2 92 := by
  cega

/-- The stored row `93` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row093 :
    slotLookup (224 * 601) 0 8 oddLam2 93 = oddAngRow 224 2 93 := by
  cega

/-- The stored row `94` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row094 :
    slotLookup (224 * 601) 0 8 oddLam2 94 = oddAngRow 224 2 94 := by
  cega

/-- The stored row `95` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row095 :
    slotLookup (224 * 601) 0 8 oddLam2 95 = oddAngRow 224 2 95 := by
  cega

/-- The stored row `96` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row096 :
    slotLookup (224 * 601) 0 8 oddLam2 96 = oddAngRow 224 2 96 := by
  cega

/-- The stored row `97` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row097 :
    slotLookup (224 * 601) 0 8 oddLam2 97 = oddAngRow 224 2 97 := by
  cega

/-- The stored row `98` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row098 :
    slotLookup (224 * 601) 0 8 oddLam2 98 = oddAngRow 224 2 98 := by
  cega

/-- The stored row `99` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row099 :
    slotLookup (224 * 601) 0 8 oddLam2 99 = oddAngRow 224 2 99 := by
  cega

/-- The stored rows `50` to `99` of the family `2` of the odd fields are the rows of the program. -/
theorem oddLam2_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 oddLam2 l = oddAngRow 224 2 l := by
  interval_cases l
  exacts [oddLam2_row050, oddLam2_row051, oddLam2_row052, oddLam2_row053, oddLam2_row054,
    oddLam2_row055, oddLam2_row056, oddLam2_row057, oddLam2_row058, oddLam2_row059,
    oddLam2_row060, oddLam2_row061, oddLam2_row062, oddLam2_row063, oddLam2_row064,
    oddLam2_row065, oddLam2_row066, oddLam2_row067, oddLam2_row068, oddLam2_row069,
    oddLam2_row070, oddLam2_row071, oddLam2_row072, oddLam2_row073, oddLam2_row074,
    oddLam2_row075, oddLam2_row076, oddLam2_row077, oddLam2_row078, oddLam2_row079,
    oddLam2_row080, oddLam2_row081, oddLam2_row082, oddLam2_row083, oddLam2_row084,
    oddLam2_row085, oddLam2_row086, oddLam2_row087, oddLam2_row088, oddLam2_row089,
    oddLam2_row090, oddLam2_row091, oddLam2_row092, oddLam2_row093, oddLam2_row094,
    oddLam2_row095, oddLam2_row096, oddLam2_row097, oddLam2_row098, oddLam2_row099]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
