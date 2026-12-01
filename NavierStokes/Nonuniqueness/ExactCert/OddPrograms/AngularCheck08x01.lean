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
# The stored angular rows `50` to `99` of the family `8` of the odd fields

## Motivation

The literal `oddLam8` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `50` to `99` the rows `oddAngRow 224 8 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam8_row050` to `oddLam8_row099` (one example each): one stored row is the row of the
  program.
* `oddLam8_rows01`: the same for every row `l` with `50 ≤ l < 100`.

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

/-- The stored row `50` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row050 :
    slotLookup (224 * 601) 0 8 oddLam8 50 = oddAngRow 224 8 50 := by
  cega

/-- The stored row `51` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row051 :
    slotLookup (224 * 601) 0 8 oddLam8 51 = oddAngRow 224 8 51 := by
  cega

/-- The stored row `52` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row052 :
    slotLookup (224 * 601) 0 8 oddLam8 52 = oddAngRow 224 8 52 := by
  cega

/-- The stored row `53` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row053 :
    slotLookup (224 * 601) 0 8 oddLam8 53 = oddAngRow 224 8 53 := by
  cega

/-- The stored row `54` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row054 :
    slotLookup (224 * 601) 0 8 oddLam8 54 = oddAngRow 224 8 54 := by
  cega

/-- The stored row `55` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row055 :
    slotLookup (224 * 601) 0 8 oddLam8 55 = oddAngRow 224 8 55 := by
  cega

/-- The stored row `56` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row056 :
    slotLookup (224 * 601) 0 8 oddLam8 56 = oddAngRow 224 8 56 := by
  cega

/-- The stored row `57` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row057 :
    slotLookup (224 * 601) 0 8 oddLam8 57 = oddAngRow 224 8 57 := by
  cega

/-- The stored row `58` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row058 :
    slotLookup (224 * 601) 0 8 oddLam8 58 = oddAngRow 224 8 58 := by
  cega

/-- The stored row `59` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row059 :
    slotLookup (224 * 601) 0 8 oddLam8 59 = oddAngRow 224 8 59 := by
  cega

/-- The stored row `60` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row060 :
    slotLookup (224 * 601) 0 8 oddLam8 60 = oddAngRow 224 8 60 := by
  cega

/-- The stored row `61` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row061 :
    slotLookup (224 * 601) 0 8 oddLam8 61 = oddAngRow 224 8 61 := by
  cega

/-- The stored row `62` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row062 :
    slotLookup (224 * 601) 0 8 oddLam8 62 = oddAngRow 224 8 62 := by
  cega

/-- The stored row `63` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row063 :
    slotLookup (224 * 601) 0 8 oddLam8 63 = oddAngRow 224 8 63 := by
  cega

/-- The stored row `64` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row064 :
    slotLookup (224 * 601) 0 8 oddLam8 64 = oddAngRow 224 8 64 := by
  cega

/-- The stored row `65` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row065 :
    slotLookup (224 * 601) 0 8 oddLam8 65 = oddAngRow 224 8 65 := by
  cega

/-- The stored row `66` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row066 :
    slotLookup (224 * 601) 0 8 oddLam8 66 = oddAngRow 224 8 66 := by
  cega

/-- The stored row `67` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row067 :
    slotLookup (224 * 601) 0 8 oddLam8 67 = oddAngRow 224 8 67 := by
  cega

/-- The stored row `68` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row068 :
    slotLookup (224 * 601) 0 8 oddLam8 68 = oddAngRow 224 8 68 := by
  cega

/-- The stored row `69` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row069 :
    slotLookup (224 * 601) 0 8 oddLam8 69 = oddAngRow 224 8 69 := by
  cega

/-- The stored row `70` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row070 :
    slotLookup (224 * 601) 0 8 oddLam8 70 = oddAngRow 224 8 70 := by
  cega

/-- The stored row `71` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row071 :
    slotLookup (224 * 601) 0 8 oddLam8 71 = oddAngRow 224 8 71 := by
  cega

/-- The stored row `72` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row072 :
    slotLookup (224 * 601) 0 8 oddLam8 72 = oddAngRow 224 8 72 := by
  cega

/-- The stored row `73` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row073 :
    slotLookup (224 * 601) 0 8 oddLam8 73 = oddAngRow 224 8 73 := by
  cega

/-- The stored row `74` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row074 :
    slotLookup (224 * 601) 0 8 oddLam8 74 = oddAngRow 224 8 74 := by
  cega

/-- The stored row `75` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row075 :
    slotLookup (224 * 601) 0 8 oddLam8 75 = oddAngRow 224 8 75 := by
  cega

/-- The stored row `76` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row076 :
    slotLookup (224 * 601) 0 8 oddLam8 76 = oddAngRow 224 8 76 := by
  cega

/-- The stored row `77` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row077 :
    slotLookup (224 * 601) 0 8 oddLam8 77 = oddAngRow 224 8 77 := by
  cega

/-- The stored row `78` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row078 :
    slotLookup (224 * 601) 0 8 oddLam8 78 = oddAngRow 224 8 78 := by
  cega

/-- The stored row `79` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row079 :
    slotLookup (224 * 601) 0 8 oddLam8 79 = oddAngRow 224 8 79 := by
  cega

/-- The stored row `80` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row080 :
    slotLookup (224 * 601) 0 8 oddLam8 80 = oddAngRow 224 8 80 := by
  cega

/-- The stored row `81` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row081 :
    slotLookup (224 * 601) 0 8 oddLam8 81 = oddAngRow 224 8 81 := by
  cega

/-- The stored row `82` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row082 :
    slotLookup (224 * 601) 0 8 oddLam8 82 = oddAngRow 224 8 82 := by
  cega

/-- The stored row `83` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row083 :
    slotLookup (224 * 601) 0 8 oddLam8 83 = oddAngRow 224 8 83 := by
  cega

/-- The stored row `84` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row084 :
    slotLookup (224 * 601) 0 8 oddLam8 84 = oddAngRow 224 8 84 := by
  cega

/-- The stored row `85` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row085 :
    slotLookup (224 * 601) 0 8 oddLam8 85 = oddAngRow 224 8 85 := by
  cega

/-- The stored row `86` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row086 :
    slotLookup (224 * 601) 0 8 oddLam8 86 = oddAngRow 224 8 86 := by
  cega

/-- The stored row `87` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row087 :
    slotLookup (224 * 601) 0 8 oddLam8 87 = oddAngRow 224 8 87 := by
  cega

/-- The stored row `88` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row088 :
    slotLookup (224 * 601) 0 8 oddLam8 88 = oddAngRow 224 8 88 := by
  cega

/-- The stored row `89` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row089 :
    slotLookup (224 * 601) 0 8 oddLam8 89 = oddAngRow 224 8 89 := by
  cega

/-- The stored row `90` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row090 :
    slotLookup (224 * 601) 0 8 oddLam8 90 = oddAngRow 224 8 90 := by
  cega

/-- The stored row `91` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row091 :
    slotLookup (224 * 601) 0 8 oddLam8 91 = oddAngRow 224 8 91 := by
  cega

/-- The stored row `92` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row092 :
    slotLookup (224 * 601) 0 8 oddLam8 92 = oddAngRow 224 8 92 := by
  cega

/-- The stored row `93` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row093 :
    slotLookup (224 * 601) 0 8 oddLam8 93 = oddAngRow 224 8 93 := by
  cega

/-- The stored row `94` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row094 :
    slotLookup (224 * 601) 0 8 oddLam8 94 = oddAngRow 224 8 94 := by
  cega

/-- The stored row `95` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row095 :
    slotLookup (224 * 601) 0 8 oddLam8 95 = oddAngRow 224 8 95 := by
  cega

/-- The stored row `96` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row096 :
    slotLookup (224 * 601) 0 8 oddLam8 96 = oddAngRow 224 8 96 := by
  cega

/-- The stored row `97` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row097 :
    slotLookup (224 * 601) 0 8 oddLam8 97 = oddAngRow 224 8 97 := by
  cega

/-- The stored row `98` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row098 :
    slotLookup (224 * 601) 0 8 oddLam8 98 = oddAngRow 224 8 98 := by
  cega

/-- The stored row `99` of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row099 :
    slotLookup (224 * 601) 0 8 oddLam8 99 = oddAngRow 224 8 99 := by
  cega

/-- The stored rows `50` to `99` of the family `8` of the odd fields are the rows of the program. -/
theorem oddLam8_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 oddLam8 l = oddAngRow 224 8 l := by
  interval_cases l
  exacts [oddLam8_row050, oddLam8_row051, oddLam8_row052, oddLam8_row053, oddLam8_row054,
    oddLam8_row055, oddLam8_row056, oddLam8_row057, oddLam8_row058, oddLam8_row059,
    oddLam8_row060, oddLam8_row061, oddLam8_row062, oddLam8_row063, oddLam8_row064,
    oddLam8_row065, oddLam8_row066, oddLam8_row067, oddLam8_row068, oddLam8_row069,
    oddLam8_row070, oddLam8_row071, oddLam8_row072, oddLam8_row073, oddLam8_row074,
    oddLam8_row075, oddLam8_row076, oddLam8_row077, oddLam8_row078, oddLam8_row079,
    oddLam8_row080, oddLam8_row081, oddLam8_row082, oddLam8_row083, oddLam8_row084,
    oddLam8_row085, oddLam8_row086, oddLam8_row087, oddLam8_row088, oddLam8_row089,
    oddLam8_row090, oddLam8_row091, oddLam8_row092, oddLam8_row093, oddLam8_row094,
    oddLam8_row095, oddLam8_row096, oddLam8_row097, oddLam8_row098, oddLam8_row099]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
