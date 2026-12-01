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
# The stored angular rows `50` to `99` of the family `0` of the odd fields

## Motivation

The literal `oddLam0` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `50` to `99` the rows `oddAngRow 224 0 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam0_row050` to `oddLam0_row099` (one example each): one stored row is the row of the
  program.
* `oddLam0_rows01`: the same for every row `l` with `50 ≤ l < 100`.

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

/-- The stored row `50` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row050 :
    slotLookup (224 * 601) 0 8 oddLam0 50 = oddAngRow 224 0 50 := by
  cega

/-- The stored row `51` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row051 :
    slotLookup (224 * 601) 0 8 oddLam0 51 = oddAngRow 224 0 51 := by
  cega

/-- The stored row `52` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row052 :
    slotLookup (224 * 601) 0 8 oddLam0 52 = oddAngRow 224 0 52 := by
  cega

/-- The stored row `53` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row053 :
    slotLookup (224 * 601) 0 8 oddLam0 53 = oddAngRow 224 0 53 := by
  cega

/-- The stored row `54` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row054 :
    slotLookup (224 * 601) 0 8 oddLam0 54 = oddAngRow 224 0 54 := by
  cega

/-- The stored row `55` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row055 :
    slotLookup (224 * 601) 0 8 oddLam0 55 = oddAngRow 224 0 55 := by
  cega

/-- The stored row `56` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row056 :
    slotLookup (224 * 601) 0 8 oddLam0 56 = oddAngRow 224 0 56 := by
  cega

/-- The stored row `57` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row057 :
    slotLookup (224 * 601) 0 8 oddLam0 57 = oddAngRow 224 0 57 := by
  cega

/-- The stored row `58` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row058 :
    slotLookup (224 * 601) 0 8 oddLam0 58 = oddAngRow 224 0 58 := by
  cega

/-- The stored row `59` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row059 :
    slotLookup (224 * 601) 0 8 oddLam0 59 = oddAngRow 224 0 59 := by
  cega

/-- The stored row `60` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row060 :
    slotLookup (224 * 601) 0 8 oddLam0 60 = oddAngRow 224 0 60 := by
  cega

/-- The stored row `61` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row061 :
    slotLookup (224 * 601) 0 8 oddLam0 61 = oddAngRow 224 0 61 := by
  cega

/-- The stored row `62` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row062 :
    slotLookup (224 * 601) 0 8 oddLam0 62 = oddAngRow 224 0 62 := by
  cega

/-- The stored row `63` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row063 :
    slotLookup (224 * 601) 0 8 oddLam0 63 = oddAngRow 224 0 63 := by
  cega

/-- The stored row `64` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row064 :
    slotLookup (224 * 601) 0 8 oddLam0 64 = oddAngRow 224 0 64 := by
  cega

/-- The stored row `65` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row065 :
    slotLookup (224 * 601) 0 8 oddLam0 65 = oddAngRow 224 0 65 := by
  cega

/-- The stored row `66` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row066 :
    slotLookup (224 * 601) 0 8 oddLam0 66 = oddAngRow 224 0 66 := by
  cega

/-- The stored row `67` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row067 :
    slotLookup (224 * 601) 0 8 oddLam0 67 = oddAngRow 224 0 67 := by
  cega

/-- The stored row `68` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row068 :
    slotLookup (224 * 601) 0 8 oddLam0 68 = oddAngRow 224 0 68 := by
  cega

/-- The stored row `69` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row069 :
    slotLookup (224 * 601) 0 8 oddLam0 69 = oddAngRow 224 0 69 := by
  cega

/-- The stored row `70` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row070 :
    slotLookup (224 * 601) 0 8 oddLam0 70 = oddAngRow 224 0 70 := by
  cega

/-- The stored row `71` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row071 :
    slotLookup (224 * 601) 0 8 oddLam0 71 = oddAngRow 224 0 71 := by
  cega

/-- The stored row `72` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row072 :
    slotLookup (224 * 601) 0 8 oddLam0 72 = oddAngRow 224 0 72 := by
  cega

/-- The stored row `73` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row073 :
    slotLookup (224 * 601) 0 8 oddLam0 73 = oddAngRow 224 0 73 := by
  cega

/-- The stored row `74` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row074 :
    slotLookup (224 * 601) 0 8 oddLam0 74 = oddAngRow 224 0 74 := by
  cega

/-- The stored row `75` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row075 :
    slotLookup (224 * 601) 0 8 oddLam0 75 = oddAngRow 224 0 75 := by
  cega

/-- The stored row `76` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row076 :
    slotLookup (224 * 601) 0 8 oddLam0 76 = oddAngRow 224 0 76 := by
  cega

/-- The stored row `77` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row077 :
    slotLookup (224 * 601) 0 8 oddLam0 77 = oddAngRow 224 0 77 := by
  cega

/-- The stored row `78` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row078 :
    slotLookup (224 * 601) 0 8 oddLam0 78 = oddAngRow 224 0 78 := by
  cega

/-- The stored row `79` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row079 :
    slotLookup (224 * 601) 0 8 oddLam0 79 = oddAngRow 224 0 79 := by
  cega

/-- The stored row `80` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row080 :
    slotLookup (224 * 601) 0 8 oddLam0 80 = oddAngRow 224 0 80 := by
  cega

/-- The stored row `81` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row081 :
    slotLookup (224 * 601) 0 8 oddLam0 81 = oddAngRow 224 0 81 := by
  cega

/-- The stored row `82` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row082 :
    slotLookup (224 * 601) 0 8 oddLam0 82 = oddAngRow 224 0 82 := by
  cega

/-- The stored row `83` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row083 :
    slotLookup (224 * 601) 0 8 oddLam0 83 = oddAngRow 224 0 83 := by
  cega

/-- The stored row `84` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row084 :
    slotLookup (224 * 601) 0 8 oddLam0 84 = oddAngRow 224 0 84 := by
  cega

/-- The stored row `85` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row085 :
    slotLookup (224 * 601) 0 8 oddLam0 85 = oddAngRow 224 0 85 := by
  cega

/-- The stored row `86` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row086 :
    slotLookup (224 * 601) 0 8 oddLam0 86 = oddAngRow 224 0 86 := by
  cega

/-- The stored row `87` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row087 :
    slotLookup (224 * 601) 0 8 oddLam0 87 = oddAngRow 224 0 87 := by
  cega

/-- The stored row `88` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row088 :
    slotLookup (224 * 601) 0 8 oddLam0 88 = oddAngRow 224 0 88 := by
  cega

/-- The stored row `89` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row089 :
    slotLookup (224 * 601) 0 8 oddLam0 89 = oddAngRow 224 0 89 := by
  cega

/-- The stored row `90` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row090 :
    slotLookup (224 * 601) 0 8 oddLam0 90 = oddAngRow 224 0 90 := by
  cega

/-- The stored row `91` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row091 :
    slotLookup (224 * 601) 0 8 oddLam0 91 = oddAngRow 224 0 91 := by
  cega

/-- The stored row `92` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row092 :
    slotLookup (224 * 601) 0 8 oddLam0 92 = oddAngRow 224 0 92 := by
  cega

/-- The stored row `93` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row093 :
    slotLookup (224 * 601) 0 8 oddLam0 93 = oddAngRow 224 0 93 := by
  cega

/-- The stored row `94` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row094 :
    slotLookup (224 * 601) 0 8 oddLam0 94 = oddAngRow 224 0 94 := by
  cega

/-- The stored row `95` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row095 :
    slotLookup (224 * 601) 0 8 oddLam0 95 = oddAngRow 224 0 95 := by
  cega

/-- The stored row `96` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row096 :
    slotLookup (224 * 601) 0 8 oddLam0 96 = oddAngRow 224 0 96 := by
  cega

/-- The stored row `97` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row097 :
    slotLookup (224 * 601) 0 8 oddLam0 97 = oddAngRow 224 0 97 := by
  cega

/-- The stored row `98` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row098 :
    slotLookup (224 * 601) 0 8 oddLam0 98 = oddAngRow 224 0 98 := by
  cega

/-- The stored row `99` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row099 :
    slotLookup (224 * 601) 0 8 oddLam0 99 = oddAngRow 224 0 99 := by
  cega

/-- The stored rows `50` to `99` of the family `0` of the odd fields are the rows of the program. -/
theorem oddLam0_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 oddLam0 l = oddAngRow 224 0 l := by
  interval_cases l
  exacts [oddLam0_row050, oddLam0_row051, oddLam0_row052, oddLam0_row053, oddLam0_row054,
    oddLam0_row055, oddLam0_row056, oddLam0_row057, oddLam0_row058, oddLam0_row059,
    oddLam0_row060, oddLam0_row061, oddLam0_row062, oddLam0_row063, oddLam0_row064,
    oddLam0_row065, oddLam0_row066, oddLam0_row067, oddLam0_row068, oddLam0_row069,
    oddLam0_row070, oddLam0_row071, oddLam0_row072, oddLam0_row073, oddLam0_row074,
    oddLam0_row075, oddLam0_row076, oddLam0_row077, oddLam0_row078, oddLam0_row079,
    oddLam0_row080, oddLam0_row081, oddLam0_row082, oddLam0_row083, oddLam0_row084,
    oddLam0_row085, oddLam0_row086, oddLam0_row087, oddLam0_row088, oddLam0_row089,
    oddLam0_row090, oddLam0_row091, oddLam0_row092, oddLam0_row093, oddLam0_row094,
    oddLam0_row095, oddLam0_row096, oddLam0_row097, oddLam0_row098, oddLam0_row099]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
