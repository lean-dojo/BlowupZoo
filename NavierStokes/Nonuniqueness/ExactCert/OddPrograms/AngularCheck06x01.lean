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
# The stored angular rows `50` to `99` of the family `6` of the odd fields

## Motivation

The literal `oddLam6` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `50` to `99` the rows `oddAngRow 224 6 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam6_row050` to `oddLam6_row099` (one example each): one stored row is the row of the
  program.
* `oddLam6_rows01`: the same for every row `l` with `50 ≤ l < 100`.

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

/-- The stored row `50` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row050 :
    slotLookup (224 * 601) 0 8 oddLam6 50 = oddAngRow 224 6 50 := by
  cega

/-- The stored row `51` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row051 :
    slotLookup (224 * 601) 0 8 oddLam6 51 = oddAngRow 224 6 51 := by
  cega

/-- The stored row `52` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row052 :
    slotLookup (224 * 601) 0 8 oddLam6 52 = oddAngRow 224 6 52 := by
  cega

/-- The stored row `53` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row053 :
    slotLookup (224 * 601) 0 8 oddLam6 53 = oddAngRow 224 6 53 := by
  cega

/-- The stored row `54` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row054 :
    slotLookup (224 * 601) 0 8 oddLam6 54 = oddAngRow 224 6 54 := by
  cega

/-- The stored row `55` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row055 :
    slotLookup (224 * 601) 0 8 oddLam6 55 = oddAngRow 224 6 55 := by
  cega

/-- The stored row `56` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row056 :
    slotLookup (224 * 601) 0 8 oddLam6 56 = oddAngRow 224 6 56 := by
  cega

/-- The stored row `57` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row057 :
    slotLookup (224 * 601) 0 8 oddLam6 57 = oddAngRow 224 6 57 := by
  cega

/-- The stored row `58` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row058 :
    slotLookup (224 * 601) 0 8 oddLam6 58 = oddAngRow 224 6 58 := by
  cega

/-- The stored row `59` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row059 :
    slotLookup (224 * 601) 0 8 oddLam6 59 = oddAngRow 224 6 59 := by
  cega

/-- The stored row `60` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row060 :
    slotLookup (224 * 601) 0 8 oddLam6 60 = oddAngRow 224 6 60 := by
  cega

/-- The stored row `61` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row061 :
    slotLookup (224 * 601) 0 8 oddLam6 61 = oddAngRow 224 6 61 := by
  cega

/-- The stored row `62` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row062 :
    slotLookup (224 * 601) 0 8 oddLam6 62 = oddAngRow 224 6 62 := by
  cega

/-- The stored row `63` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row063 :
    slotLookup (224 * 601) 0 8 oddLam6 63 = oddAngRow 224 6 63 := by
  cega

/-- The stored row `64` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row064 :
    slotLookup (224 * 601) 0 8 oddLam6 64 = oddAngRow 224 6 64 := by
  cega

/-- The stored row `65` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row065 :
    slotLookup (224 * 601) 0 8 oddLam6 65 = oddAngRow 224 6 65 := by
  cega

/-- The stored row `66` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row066 :
    slotLookup (224 * 601) 0 8 oddLam6 66 = oddAngRow 224 6 66 := by
  cega

/-- The stored row `67` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row067 :
    slotLookup (224 * 601) 0 8 oddLam6 67 = oddAngRow 224 6 67 := by
  cega

/-- The stored row `68` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row068 :
    slotLookup (224 * 601) 0 8 oddLam6 68 = oddAngRow 224 6 68 := by
  cega

/-- The stored row `69` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row069 :
    slotLookup (224 * 601) 0 8 oddLam6 69 = oddAngRow 224 6 69 := by
  cega

/-- The stored row `70` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row070 :
    slotLookup (224 * 601) 0 8 oddLam6 70 = oddAngRow 224 6 70 := by
  cega

/-- The stored row `71` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row071 :
    slotLookup (224 * 601) 0 8 oddLam6 71 = oddAngRow 224 6 71 := by
  cega

/-- The stored row `72` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row072 :
    slotLookup (224 * 601) 0 8 oddLam6 72 = oddAngRow 224 6 72 := by
  cega

/-- The stored row `73` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row073 :
    slotLookup (224 * 601) 0 8 oddLam6 73 = oddAngRow 224 6 73 := by
  cega

/-- The stored row `74` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row074 :
    slotLookup (224 * 601) 0 8 oddLam6 74 = oddAngRow 224 6 74 := by
  cega

/-- The stored row `75` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row075 :
    slotLookup (224 * 601) 0 8 oddLam6 75 = oddAngRow 224 6 75 := by
  cega

/-- The stored row `76` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row076 :
    slotLookup (224 * 601) 0 8 oddLam6 76 = oddAngRow 224 6 76 := by
  cega

/-- The stored row `77` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row077 :
    slotLookup (224 * 601) 0 8 oddLam6 77 = oddAngRow 224 6 77 := by
  cega

/-- The stored row `78` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row078 :
    slotLookup (224 * 601) 0 8 oddLam6 78 = oddAngRow 224 6 78 := by
  cega

/-- The stored row `79` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row079 :
    slotLookup (224 * 601) 0 8 oddLam6 79 = oddAngRow 224 6 79 := by
  cega

/-- The stored row `80` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row080 :
    slotLookup (224 * 601) 0 8 oddLam6 80 = oddAngRow 224 6 80 := by
  cega

/-- The stored row `81` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row081 :
    slotLookup (224 * 601) 0 8 oddLam6 81 = oddAngRow 224 6 81 := by
  cega

/-- The stored row `82` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row082 :
    slotLookup (224 * 601) 0 8 oddLam6 82 = oddAngRow 224 6 82 := by
  cega

/-- The stored row `83` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row083 :
    slotLookup (224 * 601) 0 8 oddLam6 83 = oddAngRow 224 6 83 := by
  cega

/-- The stored row `84` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row084 :
    slotLookup (224 * 601) 0 8 oddLam6 84 = oddAngRow 224 6 84 := by
  cega

/-- The stored row `85` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row085 :
    slotLookup (224 * 601) 0 8 oddLam6 85 = oddAngRow 224 6 85 := by
  cega

/-- The stored row `86` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row086 :
    slotLookup (224 * 601) 0 8 oddLam6 86 = oddAngRow 224 6 86 := by
  cega

/-- The stored row `87` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row087 :
    slotLookup (224 * 601) 0 8 oddLam6 87 = oddAngRow 224 6 87 := by
  cega

/-- The stored row `88` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row088 :
    slotLookup (224 * 601) 0 8 oddLam6 88 = oddAngRow 224 6 88 := by
  cega

/-- The stored row `89` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row089 :
    slotLookup (224 * 601) 0 8 oddLam6 89 = oddAngRow 224 6 89 := by
  cega

/-- The stored row `90` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row090 :
    slotLookup (224 * 601) 0 8 oddLam6 90 = oddAngRow 224 6 90 := by
  cega

/-- The stored row `91` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row091 :
    slotLookup (224 * 601) 0 8 oddLam6 91 = oddAngRow 224 6 91 := by
  cega

/-- The stored row `92` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row092 :
    slotLookup (224 * 601) 0 8 oddLam6 92 = oddAngRow 224 6 92 := by
  cega

/-- The stored row `93` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row093 :
    slotLookup (224 * 601) 0 8 oddLam6 93 = oddAngRow 224 6 93 := by
  cega

/-- The stored row `94` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row094 :
    slotLookup (224 * 601) 0 8 oddLam6 94 = oddAngRow 224 6 94 := by
  cega

/-- The stored row `95` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row095 :
    slotLookup (224 * 601) 0 8 oddLam6 95 = oddAngRow 224 6 95 := by
  cega

/-- The stored row `96` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row096 :
    slotLookup (224 * 601) 0 8 oddLam6 96 = oddAngRow 224 6 96 := by
  cega

/-- The stored row `97` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row097 :
    slotLookup (224 * 601) 0 8 oddLam6 97 = oddAngRow 224 6 97 := by
  cega

/-- The stored row `98` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row098 :
    slotLookup (224 * 601) 0 8 oddLam6 98 = oddAngRow 224 6 98 := by
  cega

/-- The stored row `99` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row099 :
    slotLookup (224 * 601) 0 8 oddLam6 99 = oddAngRow 224 6 99 := by
  cega

/-- The stored rows `50` to `99` of the family `6` of the odd fields are the rows of the program. -/
theorem oddLam6_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 oddLam6 l = oddAngRow 224 6 l := by
  interval_cases l
  exacts [oddLam6_row050, oddLam6_row051, oddLam6_row052, oddLam6_row053, oddLam6_row054,
    oddLam6_row055, oddLam6_row056, oddLam6_row057, oddLam6_row058, oddLam6_row059,
    oddLam6_row060, oddLam6_row061, oddLam6_row062, oddLam6_row063, oddLam6_row064,
    oddLam6_row065, oddLam6_row066, oddLam6_row067, oddLam6_row068, oddLam6_row069,
    oddLam6_row070, oddLam6_row071, oddLam6_row072, oddLam6_row073, oddLam6_row074,
    oddLam6_row075, oddLam6_row076, oddLam6_row077, oddLam6_row078, oddLam6_row079,
    oddLam6_row080, oddLam6_row081, oddLam6_row082, oddLam6_row083, oddLam6_row084,
    oddLam6_row085, oddLam6_row086, oddLam6_row087, oddLam6_row088, oddLam6_row089,
    oddLam6_row090, oddLam6_row091, oddLam6_row092, oddLam6_row093, oddLam6_row094,
    oddLam6_row095, oddLam6_row096, oddLam6_row097, oddLam6_row098, oddLam6_row099]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
