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
# The stored angular rows `50` to `99` of the family `10` of the odd fields

## Motivation

The literal `oddLam10` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `50` to `99` the rows `oddAngRow 224 10 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam10_row050` to `oddLam10_row099` (one example each): one stored row is the row of the
  program.
* `oddLam10_rows01`: the same for every row `l` with `50 ≤ l < 100`.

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

/-- The stored row `50` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row050 :
    slotLookup (224 * 601) 0 8 oddLam10 50 = oddAngRow 224 10 50 := by
  cega

/-- The stored row `51` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row051 :
    slotLookup (224 * 601) 0 8 oddLam10 51 = oddAngRow 224 10 51 := by
  cega

/-- The stored row `52` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row052 :
    slotLookup (224 * 601) 0 8 oddLam10 52 = oddAngRow 224 10 52 := by
  cega

/-- The stored row `53` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row053 :
    slotLookup (224 * 601) 0 8 oddLam10 53 = oddAngRow 224 10 53 := by
  cega

/-- The stored row `54` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row054 :
    slotLookup (224 * 601) 0 8 oddLam10 54 = oddAngRow 224 10 54 := by
  cega

/-- The stored row `55` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row055 :
    slotLookup (224 * 601) 0 8 oddLam10 55 = oddAngRow 224 10 55 := by
  cega

/-- The stored row `56` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row056 :
    slotLookup (224 * 601) 0 8 oddLam10 56 = oddAngRow 224 10 56 := by
  cega

/-- The stored row `57` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row057 :
    slotLookup (224 * 601) 0 8 oddLam10 57 = oddAngRow 224 10 57 := by
  cega

/-- The stored row `58` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row058 :
    slotLookup (224 * 601) 0 8 oddLam10 58 = oddAngRow 224 10 58 := by
  cega

/-- The stored row `59` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row059 :
    slotLookup (224 * 601) 0 8 oddLam10 59 = oddAngRow 224 10 59 := by
  cega

/-- The stored row `60` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row060 :
    slotLookup (224 * 601) 0 8 oddLam10 60 = oddAngRow 224 10 60 := by
  cega

/-- The stored row `61` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row061 :
    slotLookup (224 * 601) 0 8 oddLam10 61 = oddAngRow 224 10 61 := by
  cega

/-- The stored row `62` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row062 :
    slotLookup (224 * 601) 0 8 oddLam10 62 = oddAngRow 224 10 62 := by
  cega

/-- The stored row `63` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row063 :
    slotLookup (224 * 601) 0 8 oddLam10 63 = oddAngRow 224 10 63 := by
  cega

/-- The stored row `64` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row064 :
    slotLookup (224 * 601) 0 8 oddLam10 64 = oddAngRow 224 10 64 := by
  cega

/-- The stored row `65` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row065 :
    slotLookup (224 * 601) 0 8 oddLam10 65 = oddAngRow 224 10 65 := by
  cega

/-- The stored row `66` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row066 :
    slotLookup (224 * 601) 0 8 oddLam10 66 = oddAngRow 224 10 66 := by
  cega

/-- The stored row `67` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row067 :
    slotLookup (224 * 601) 0 8 oddLam10 67 = oddAngRow 224 10 67 := by
  cega

/-- The stored row `68` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row068 :
    slotLookup (224 * 601) 0 8 oddLam10 68 = oddAngRow 224 10 68 := by
  cega

/-- The stored row `69` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row069 :
    slotLookup (224 * 601) 0 8 oddLam10 69 = oddAngRow 224 10 69 := by
  cega

/-- The stored row `70` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row070 :
    slotLookup (224 * 601) 0 8 oddLam10 70 = oddAngRow 224 10 70 := by
  cega

/-- The stored row `71` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row071 :
    slotLookup (224 * 601) 0 8 oddLam10 71 = oddAngRow 224 10 71 := by
  cega

/-- The stored row `72` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row072 :
    slotLookup (224 * 601) 0 8 oddLam10 72 = oddAngRow 224 10 72 := by
  cega

/-- The stored row `73` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row073 :
    slotLookup (224 * 601) 0 8 oddLam10 73 = oddAngRow 224 10 73 := by
  cega

/-- The stored row `74` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row074 :
    slotLookup (224 * 601) 0 8 oddLam10 74 = oddAngRow 224 10 74 := by
  cega

/-- The stored row `75` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row075 :
    slotLookup (224 * 601) 0 8 oddLam10 75 = oddAngRow 224 10 75 := by
  cega

/-- The stored row `76` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row076 :
    slotLookup (224 * 601) 0 8 oddLam10 76 = oddAngRow 224 10 76 := by
  cega

/-- The stored row `77` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row077 :
    slotLookup (224 * 601) 0 8 oddLam10 77 = oddAngRow 224 10 77 := by
  cega

/-- The stored row `78` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row078 :
    slotLookup (224 * 601) 0 8 oddLam10 78 = oddAngRow 224 10 78 := by
  cega

/-- The stored row `79` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row079 :
    slotLookup (224 * 601) 0 8 oddLam10 79 = oddAngRow 224 10 79 := by
  cega

/-- The stored row `80` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row080 :
    slotLookup (224 * 601) 0 8 oddLam10 80 = oddAngRow 224 10 80 := by
  cega

/-- The stored row `81` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row081 :
    slotLookup (224 * 601) 0 8 oddLam10 81 = oddAngRow 224 10 81 := by
  cega

/-- The stored row `82` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row082 :
    slotLookup (224 * 601) 0 8 oddLam10 82 = oddAngRow 224 10 82 := by
  cega

/-- The stored row `83` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row083 :
    slotLookup (224 * 601) 0 8 oddLam10 83 = oddAngRow 224 10 83 := by
  cega

/-- The stored row `84` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row084 :
    slotLookup (224 * 601) 0 8 oddLam10 84 = oddAngRow 224 10 84 := by
  cega

/-- The stored row `85` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row085 :
    slotLookup (224 * 601) 0 8 oddLam10 85 = oddAngRow 224 10 85 := by
  cega

/-- The stored row `86` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row086 :
    slotLookup (224 * 601) 0 8 oddLam10 86 = oddAngRow 224 10 86 := by
  cega

/-- The stored row `87` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row087 :
    slotLookup (224 * 601) 0 8 oddLam10 87 = oddAngRow 224 10 87 := by
  cega

/-- The stored row `88` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row088 :
    slotLookup (224 * 601) 0 8 oddLam10 88 = oddAngRow 224 10 88 := by
  cega

/-- The stored row `89` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row089 :
    slotLookup (224 * 601) 0 8 oddLam10 89 = oddAngRow 224 10 89 := by
  cega

/-- The stored row `90` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row090 :
    slotLookup (224 * 601) 0 8 oddLam10 90 = oddAngRow 224 10 90 := by
  cega

/-- The stored row `91` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row091 :
    slotLookup (224 * 601) 0 8 oddLam10 91 = oddAngRow 224 10 91 := by
  cega

/-- The stored row `92` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row092 :
    slotLookup (224 * 601) 0 8 oddLam10 92 = oddAngRow 224 10 92 := by
  cega

/-- The stored row `93` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row093 :
    slotLookup (224 * 601) 0 8 oddLam10 93 = oddAngRow 224 10 93 := by
  cega

/-- The stored row `94` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row094 :
    slotLookup (224 * 601) 0 8 oddLam10 94 = oddAngRow 224 10 94 := by
  cega

/-- The stored row `95` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row095 :
    slotLookup (224 * 601) 0 8 oddLam10 95 = oddAngRow 224 10 95 := by
  cega

/-- The stored row `96` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row096 :
    slotLookup (224 * 601) 0 8 oddLam10 96 = oddAngRow 224 10 96 := by
  cega

/-- The stored row `97` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row097 :
    slotLookup (224 * 601) 0 8 oddLam10 97 = oddAngRow 224 10 97 := by
  cega

/-- The stored row `98` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row098 :
    slotLookup (224 * 601) 0 8 oddLam10 98 = oddAngRow 224 10 98 := by
  cega

/-- The stored row `99` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row099 :
    slotLookup (224 * 601) 0 8 oddLam10 99 = oddAngRow 224 10 99 := by
  cega

/-- The stored rows `50` to `99` of the family `10` of the odd fields are the rows of the
program. -/
theorem oddLam10_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 oddLam10 l = oddAngRow 224 10 l := by
  interval_cases l
  exacts [oddLam10_row050, oddLam10_row051, oddLam10_row052, oddLam10_row053, oddLam10_row054,
    oddLam10_row055, oddLam10_row056, oddLam10_row057, oddLam10_row058, oddLam10_row059,
    oddLam10_row060, oddLam10_row061, oddLam10_row062, oddLam10_row063, oddLam10_row064,
    oddLam10_row065, oddLam10_row066, oddLam10_row067, oddLam10_row068, oddLam10_row069,
    oddLam10_row070, oddLam10_row071, oddLam10_row072, oddLam10_row073, oddLam10_row074,
    oddLam10_row075, oddLam10_row076, oddLam10_row077, oddLam10_row078, oddLam10_row079,
    oddLam10_row080, oddLam10_row081, oddLam10_row082, oddLam10_row083, oddLam10_row084,
    oddLam10_row085, oddLam10_row086, oddLam10_row087, oddLam10_row088, oddLam10_row089,
    oddLam10_row090, oddLam10_row091, oddLam10_row092, oddLam10_row093, oddLam10_row094,
    oddLam10_row095, oddLam10_row096, oddLam10_row097, oddLam10_row098, oddLam10_row099]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
