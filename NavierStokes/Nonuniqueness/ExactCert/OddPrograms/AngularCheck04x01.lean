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
# The stored angular rows `50` to `99` of the family `4` of the odd fields

## Motivation

The literal `oddLam4` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `50` to `99` the rows `oddAngRow 224 4 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam4_row050` to `oddLam4_row099` (one example each): one stored row is the row of the
  program.
* `oddLam4_rows01`: the same for every row `l` with `50 ≤ l < 100`.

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

/-- The stored row `50` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row050 :
    slotLookup (224 * 601) 0 8 oddLam4 50 = oddAngRow 224 4 50 := by
  cega

/-- The stored row `51` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row051 :
    slotLookup (224 * 601) 0 8 oddLam4 51 = oddAngRow 224 4 51 := by
  cega

/-- The stored row `52` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row052 :
    slotLookup (224 * 601) 0 8 oddLam4 52 = oddAngRow 224 4 52 := by
  cega

/-- The stored row `53` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row053 :
    slotLookup (224 * 601) 0 8 oddLam4 53 = oddAngRow 224 4 53 := by
  cega

/-- The stored row `54` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row054 :
    slotLookup (224 * 601) 0 8 oddLam4 54 = oddAngRow 224 4 54 := by
  cega

/-- The stored row `55` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row055 :
    slotLookup (224 * 601) 0 8 oddLam4 55 = oddAngRow 224 4 55 := by
  cega

/-- The stored row `56` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row056 :
    slotLookup (224 * 601) 0 8 oddLam4 56 = oddAngRow 224 4 56 := by
  cega

/-- The stored row `57` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row057 :
    slotLookup (224 * 601) 0 8 oddLam4 57 = oddAngRow 224 4 57 := by
  cega

/-- The stored row `58` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row058 :
    slotLookup (224 * 601) 0 8 oddLam4 58 = oddAngRow 224 4 58 := by
  cega

/-- The stored row `59` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row059 :
    slotLookup (224 * 601) 0 8 oddLam4 59 = oddAngRow 224 4 59 := by
  cega

/-- The stored row `60` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row060 :
    slotLookup (224 * 601) 0 8 oddLam4 60 = oddAngRow 224 4 60 := by
  cega

/-- The stored row `61` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row061 :
    slotLookup (224 * 601) 0 8 oddLam4 61 = oddAngRow 224 4 61 := by
  cega

/-- The stored row `62` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row062 :
    slotLookup (224 * 601) 0 8 oddLam4 62 = oddAngRow 224 4 62 := by
  cega

/-- The stored row `63` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row063 :
    slotLookup (224 * 601) 0 8 oddLam4 63 = oddAngRow 224 4 63 := by
  cega

/-- The stored row `64` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row064 :
    slotLookup (224 * 601) 0 8 oddLam4 64 = oddAngRow 224 4 64 := by
  cega

/-- The stored row `65` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row065 :
    slotLookup (224 * 601) 0 8 oddLam4 65 = oddAngRow 224 4 65 := by
  cega

/-- The stored row `66` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row066 :
    slotLookup (224 * 601) 0 8 oddLam4 66 = oddAngRow 224 4 66 := by
  cega

/-- The stored row `67` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row067 :
    slotLookup (224 * 601) 0 8 oddLam4 67 = oddAngRow 224 4 67 := by
  cega

/-- The stored row `68` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row068 :
    slotLookup (224 * 601) 0 8 oddLam4 68 = oddAngRow 224 4 68 := by
  cega

/-- The stored row `69` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row069 :
    slotLookup (224 * 601) 0 8 oddLam4 69 = oddAngRow 224 4 69 := by
  cega

/-- The stored row `70` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row070 :
    slotLookup (224 * 601) 0 8 oddLam4 70 = oddAngRow 224 4 70 := by
  cega

/-- The stored row `71` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row071 :
    slotLookup (224 * 601) 0 8 oddLam4 71 = oddAngRow 224 4 71 := by
  cega

/-- The stored row `72` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row072 :
    slotLookup (224 * 601) 0 8 oddLam4 72 = oddAngRow 224 4 72 := by
  cega

/-- The stored row `73` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row073 :
    slotLookup (224 * 601) 0 8 oddLam4 73 = oddAngRow 224 4 73 := by
  cega

/-- The stored row `74` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row074 :
    slotLookup (224 * 601) 0 8 oddLam4 74 = oddAngRow 224 4 74 := by
  cega

/-- The stored row `75` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row075 :
    slotLookup (224 * 601) 0 8 oddLam4 75 = oddAngRow 224 4 75 := by
  cega

/-- The stored row `76` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row076 :
    slotLookup (224 * 601) 0 8 oddLam4 76 = oddAngRow 224 4 76 := by
  cega

/-- The stored row `77` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row077 :
    slotLookup (224 * 601) 0 8 oddLam4 77 = oddAngRow 224 4 77 := by
  cega

/-- The stored row `78` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row078 :
    slotLookup (224 * 601) 0 8 oddLam4 78 = oddAngRow 224 4 78 := by
  cega

/-- The stored row `79` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row079 :
    slotLookup (224 * 601) 0 8 oddLam4 79 = oddAngRow 224 4 79 := by
  cega

/-- The stored row `80` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row080 :
    slotLookup (224 * 601) 0 8 oddLam4 80 = oddAngRow 224 4 80 := by
  cega

/-- The stored row `81` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row081 :
    slotLookup (224 * 601) 0 8 oddLam4 81 = oddAngRow 224 4 81 := by
  cega

/-- The stored row `82` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row082 :
    slotLookup (224 * 601) 0 8 oddLam4 82 = oddAngRow 224 4 82 := by
  cega

/-- The stored row `83` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row083 :
    slotLookup (224 * 601) 0 8 oddLam4 83 = oddAngRow 224 4 83 := by
  cega

/-- The stored row `84` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row084 :
    slotLookup (224 * 601) 0 8 oddLam4 84 = oddAngRow 224 4 84 := by
  cega

/-- The stored row `85` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row085 :
    slotLookup (224 * 601) 0 8 oddLam4 85 = oddAngRow 224 4 85 := by
  cega

/-- The stored row `86` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row086 :
    slotLookup (224 * 601) 0 8 oddLam4 86 = oddAngRow 224 4 86 := by
  cega

/-- The stored row `87` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row087 :
    slotLookup (224 * 601) 0 8 oddLam4 87 = oddAngRow 224 4 87 := by
  cega

/-- The stored row `88` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row088 :
    slotLookup (224 * 601) 0 8 oddLam4 88 = oddAngRow 224 4 88 := by
  cega

/-- The stored row `89` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row089 :
    slotLookup (224 * 601) 0 8 oddLam4 89 = oddAngRow 224 4 89 := by
  cega

/-- The stored row `90` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row090 :
    slotLookup (224 * 601) 0 8 oddLam4 90 = oddAngRow 224 4 90 := by
  cega

/-- The stored row `91` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row091 :
    slotLookup (224 * 601) 0 8 oddLam4 91 = oddAngRow 224 4 91 := by
  cega

/-- The stored row `92` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row092 :
    slotLookup (224 * 601) 0 8 oddLam4 92 = oddAngRow 224 4 92 := by
  cega

/-- The stored row `93` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row093 :
    slotLookup (224 * 601) 0 8 oddLam4 93 = oddAngRow 224 4 93 := by
  cega

/-- The stored row `94` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row094 :
    slotLookup (224 * 601) 0 8 oddLam4 94 = oddAngRow 224 4 94 := by
  cega

/-- The stored row `95` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row095 :
    slotLookup (224 * 601) 0 8 oddLam4 95 = oddAngRow 224 4 95 := by
  cega

/-- The stored row `96` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row096 :
    slotLookup (224 * 601) 0 8 oddLam4 96 = oddAngRow 224 4 96 := by
  cega

/-- The stored row `97` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row097 :
    slotLookup (224 * 601) 0 8 oddLam4 97 = oddAngRow 224 4 97 := by
  cega

/-- The stored row `98` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row098 :
    slotLookup (224 * 601) 0 8 oddLam4 98 = oddAngRow 224 4 98 := by
  cega

/-- The stored row `99` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row099 :
    slotLookup (224 * 601) 0 8 oddLam4 99 = oddAngRow 224 4 99 := by
  cega

/-- The stored rows `50` to `99` of the family `4` of the odd fields are the rows of the program. -/
theorem oddLam4_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 oddLam4 l = oddAngRow 224 4 l := by
  interval_cases l
  exacts [oddLam4_row050, oddLam4_row051, oddLam4_row052, oddLam4_row053, oddLam4_row054,
    oddLam4_row055, oddLam4_row056, oddLam4_row057, oddLam4_row058, oddLam4_row059,
    oddLam4_row060, oddLam4_row061, oddLam4_row062, oddLam4_row063, oddLam4_row064,
    oddLam4_row065, oddLam4_row066, oddLam4_row067, oddLam4_row068, oddLam4_row069,
    oddLam4_row070, oddLam4_row071, oddLam4_row072, oddLam4_row073, oddLam4_row074,
    oddLam4_row075, oddLam4_row076, oddLam4_row077, oddLam4_row078, oddLam4_row079,
    oddLam4_row080, oddLam4_row081, oddLam4_row082, oddLam4_row083, oddLam4_row084,
    oddLam4_row085, oddLam4_row086, oddLam4_row087, oddLam4_row088, oddLam4_row089,
    oddLam4_row090, oddLam4_row091, oddLam4_row092, oddLam4_row093, oddLam4_row094,
    oddLam4_row095, oddLam4_row096, oddLam4_row097, oddLam4_row098, oddLam4_row099]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
