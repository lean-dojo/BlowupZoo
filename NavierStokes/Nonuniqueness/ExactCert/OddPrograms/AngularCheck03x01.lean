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
# The stored angular rows `50` to `99` of the family `3` of the odd fields

## Motivation

The literal `oddLam3` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `50` to `99` the rows `oddAngRow 224 3 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam3_row050` to `oddLam3_row099` (one example each): one stored row is the row of the
  program.
* `oddLam3_rows01`: the same for every row `l` with `50 ≤ l < 100`.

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

/-- The stored row `50` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row050 :
    slotLookup (224 * 601) 0 8 oddLam3 50 = oddAngRow 224 3 50 := by
  cega

/-- The stored row `51` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row051 :
    slotLookup (224 * 601) 0 8 oddLam3 51 = oddAngRow 224 3 51 := by
  cega

/-- The stored row `52` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row052 :
    slotLookup (224 * 601) 0 8 oddLam3 52 = oddAngRow 224 3 52 := by
  cega

/-- The stored row `53` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row053 :
    slotLookup (224 * 601) 0 8 oddLam3 53 = oddAngRow 224 3 53 := by
  cega

/-- The stored row `54` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row054 :
    slotLookup (224 * 601) 0 8 oddLam3 54 = oddAngRow 224 3 54 := by
  cega

/-- The stored row `55` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row055 :
    slotLookup (224 * 601) 0 8 oddLam3 55 = oddAngRow 224 3 55 := by
  cega

/-- The stored row `56` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row056 :
    slotLookup (224 * 601) 0 8 oddLam3 56 = oddAngRow 224 3 56 := by
  cega

/-- The stored row `57` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row057 :
    slotLookup (224 * 601) 0 8 oddLam3 57 = oddAngRow 224 3 57 := by
  cega

/-- The stored row `58` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row058 :
    slotLookup (224 * 601) 0 8 oddLam3 58 = oddAngRow 224 3 58 := by
  cega

/-- The stored row `59` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row059 :
    slotLookup (224 * 601) 0 8 oddLam3 59 = oddAngRow 224 3 59 := by
  cega

/-- The stored row `60` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row060 :
    slotLookup (224 * 601) 0 8 oddLam3 60 = oddAngRow 224 3 60 := by
  cega

/-- The stored row `61` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row061 :
    slotLookup (224 * 601) 0 8 oddLam3 61 = oddAngRow 224 3 61 := by
  cega

/-- The stored row `62` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row062 :
    slotLookup (224 * 601) 0 8 oddLam3 62 = oddAngRow 224 3 62 := by
  cega

/-- The stored row `63` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row063 :
    slotLookup (224 * 601) 0 8 oddLam3 63 = oddAngRow 224 3 63 := by
  cega

/-- The stored row `64` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row064 :
    slotLookup (224 * 601) 0 8 oddLam3 64 = oddAngRow 224 3 64 := by
  cega

/-- The stored row `65` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row065 :
    slotLookup (224 * 601) 0 8 oddLam3 65 = oddAngRow 224 3 65 := by
  cega

/-- The stored row `66` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row066 :
    slotLookup (224 * 601) 0 8 oddLam3 66 = oddAngRow 224 3 66 := by
  cega

/-- The stored row `67` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row067 :
    slotLookup (224 * 601) 0 8 oddLam3 67 = oddAngRow 224 3 67 := by
  cega

/-- The stored row `68` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row068 :
    slotLookup (224 * 601) 0 8 oddLam3 68 = oddAngRow 224 3 68 := by
  cega

/-- The stored row `69` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row069 :
    slotLookup (224 * 601) 0 8 oddLam3 69 = oddAngRow 224 3 69 := by
  cega

/-- The stored row `70` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row070 :
    slotLookup (224 * 601) 0 8 oddLam3 70 = oddAngRow 224 3 70 := by
  cega

/-- The stored row `71` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row071 :
    slotLookup (224 * 601) 0 8 oddLam3 71 = oddAngRow 224 3 71 := by
  cega

/-- The stored row `72` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row072 :
    slotLookup (224 * 601) 0 8 oddLam3 72 = oddAngRow 224 3 72 := by
  cega

/-- The stored row `73` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row073 :
    slotLookup (224 * 601) 0 8 oddLam3 73 = oddAngRow 224 3 73 := by
  cega

/-- The stored row `74` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row074 :
    slotLookup (224 * 601) 0 8 oddLam3 74 = oddAngRow 224 3 74 := by
  cega

/-- The stored row `75` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row075 :
    slotLookup (224 * 601) 0 8 oddLam3 75 = oddAngRow 224 3 75 := by
  cega

/-- The stored row `76` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row076 :
    slotLookup (224 * 601) 0 8 oddLam3 76 = oddAngRow 224 3 76 := by
  cega

/-- The stored row `77` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row077 :
    slotLookup (224 * 601) 0 8 oddLam3 77 = oddAngRow 224 3 77 := by
  cega

/-- The stored row `78` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row078 :
    slotLookup (224 * 601) 0 8 oddLam3 78 = oddAngRow 224 3 78 := by
  cega

/-- The stored row `79` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row079 :
    slotLookup (224 * 601) 0 8 oddLam3 79 = oddAngRow 224 3 79 := by
  cega

/-- The stored row `80` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row080 :
    slotLookup (224 * 601) 0 8 oddLam3 80 = oddAngRow 224 3 80 := by
  cega

/-- The stored row `81` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row081 :
    slotLookup (224 * 601) 0 8 oddLam3 81 = oddAngRow 224 3 81 := by
  cega

/-- The stored row `82` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row082 :
    slotLookup (224 * 601) 0 8 oddLam3 82 = oddAngRow 224 3 82 := by
  cega

/-- The stored row `83` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row083 :
    slotLookup (224 * 601) 0 8 oddLam3 83 = oddAngRow 224 3 83 := by
  cega

/-- The stored row `84` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row084 :
    slotLookup (224 * 601) 0 8 oddLam3 84 = oddAngRow 224 3 84 := by
  cega

/-- The stored row `85` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row085 :
    slotLookup (224 * 601) 0 8 oddLam3 85 = oddAngRow 224 3 85 := by
  cega

/-- The stored row `86` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row086 :
    slotLookup (224 * 601) 0 8 oddLam3 86 = oddAngRow 224 3 86 := by
  cega

/-- The stored row `87` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row087 :
    slotLookup (224 * 601) 0 8 oddLam3 87 = oddAngRow 224 3 87 := by
  cega

/-- The stored row `88` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row088 :
    slotLookup (224 * 601) 0 8 oddLam3 88 = oddAngRow 224 3 88 := by
  cega

/-- The stored row `89` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row089 :
    slotLookup (224 * 601) 0 8 oddLam3 89 = oddAngRow 224 3 89 := by
  cega

/-- The stored row `90` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row090 :
    slotLookup (224 * 601) 0 8 oddLam3 90 = oddAngRow 224 3 90 := by
  cega

/-- The stored row `91` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row091 :
    slotLookup (224 * 601) 0 8 oddLam3 91 = oddAngRow 224 3 91 := by
  cega

/-- The stored row `92` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row092 :
    slotLookup (224 * 601) 0 8 oddLam3 92 = oddAngRow 224 3 92 := by
  cega

/-- The stored row `93` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row093 :
    slotLookup (224 * 601) 0 8 oddLam3 93 = oddAngRow 224 3 93 := by
  cega

/-- The stored row `94` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row094 :
    slotLookup (224 * 601) 0 8 oddLam3 94 = oddAngRow 224 3 94 := by
  cega

/-- The stored row `95` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row095 :
    slotLookup (224 * 601) 0 8 oddLam3 95 = oddAngRow 224 3 95 := by
  cega

/-- The stored row `96` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row096 :
    slotLookup (224 * 601) 0 8 oddLam3 96 = oddAngRow 224 3 96 := by
  cega

/-- The stored row `97` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row097 :
    slotLookup (224 * 601) 0 8 oddLam3 97 = oddAngRow 224 3 97 := by
  cega

/-- The stored row `98` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row098 :
    slotLookup (224 * 601) 0 8 oddLam3 98 = oddAngRow 224 3 98 := by
  cega

/-- The stored row `99` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row099 :
    slotLookup (224 * 601) 0 8 oddLam3 99 = oddAngRow 224 3 99 := by
  cega

/-- The stored rows `50` to `99` of the family `3` of the odd fields are the rows of the program. -/
theorem oddLam3_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 oddLam3 l = oddAngRow 224 3 l := by
  interval_cases l
  exacts [oddLam3_row050, oddLam3_row051, oddLam3_row052, oddLam3_row053, oddLam3_row054,
    oddLam3_row055, oddLam3_row056, oddLam3_row057, oddLam3_row058, oddLam3_row059,
    oddLam3_row060, oddLam3_row061, oddLam3_row062, oddLam3_row063, oddLam3_row064,
    oddLam3_row065, oddLam3_row066, oddLam3_row067, oddLam3_row068, oddLam3_row069,
    oddLam3_row070, oddLam3_row071, oddLam3_row072, oddLam3_row073, oddLam3_row074,
    oddLam3_row075, oddLam3_row076, oddLam3_row077, oddLam3_row078, oddLam3_row079,
    oddLam3_row080, oddLam3_row081, oddLam3_row082, oddLam3_row083, oddLam3_row084,
    oddLam3_row085, oddLam3_row086, oddLam3_row087, oddLam3_row088, oddLam3_row089,
    oddLam3_row090, oddLam3_row091, oddLam3_row092, oddLam3_row093, oddLam3_row094,
    oddLam3_row095, oddLam3_row096, oddLam3_row097, oddLam3_row098, oddLam3_row099]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
