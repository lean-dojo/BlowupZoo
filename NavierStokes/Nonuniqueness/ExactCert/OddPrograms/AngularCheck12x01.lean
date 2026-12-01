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
# The stored angular rows `50` to `99` of the family `12` of the odd fields

## Motivation

The literal `oddLam12` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `50` to `99` the rows `oddAngRow 224 12 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam12_row050` to `oddLam12_row099` (one example each): one stored row is the row of the
  program.
* `oddLam12_rows01`: the same for every row `l` with `50 ≤ l < 100`.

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

/-- The stored row `50` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row050 :
    slotLookup (224 * 601) 0 8 oddLam12 50 = oddAngRow 224 12 50 := by
  cega

/-- The stored row `51` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row051 :
    slotLookup (224 * 601) 0 8 oddLam12 51 = oddAngRow 224 12 51 := by
  cega

/-- The stored row `52` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row052 :
    slotLookup (224 * 601) 0 8 oddLam12 52 = oddAngRow 224 12 52 := by
  cega

/-- The stored row `53` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row053 :
    slotLookup (224 * 601) 0 8 oddLam12 53 = oddAngRow 224 12 53 := by
  cega

/-- The stored row `54` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row054 :
    slotLookup (224 * 601) 0 8 oddLam12 54 = oddAngRow 224 12 54 := by
  cega

/-- The stored row `55` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row055 :
    slotLookup (224 * 601) 0 8 oddLam12 55 = oddAngRow 224 12 55 := by
  cega

/-- The stored row `56` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row056 :
    slotLookup (224 * 601) 0 8 oddLam12 56 = oddAngRow 224 12 56 := by
  cega

/-- The stored row `57` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row057 :
    slotLookup (224 * 601) 0 8 oddLam12 57 = oddAngRow 224 12 57 := by
  cega

/-- The stored row `58` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row058 :
    slotLookup (224 * 601) 0 8 oddLam12 58 = oddAngRow 224 12 58 := by
  cega

/-- The stored row `59` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row059 :
    slotLookup (224 * 601) 0 8 oddLam12 59 = oddAngRow 224 12 59 := by
  cega

/-- The stored row `60` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row060 :
    slotLookup (224 * 601) 0 8 oddLam12 60 = oddAngRow 224 12 60 := by
  cega

/-- The stored row `61` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row061 :
    slotLookup (224 * 601) 0 8 oddLam12 61 = oddAngRow 224 12 61 := by
  cega

/-- The stored row `62` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row062 :
    slotLookup (224 * 601) 0 8 oddLam12 62 = oddAngRow 224 12 62 := by
  cega

/-- The stored row `63` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row063 :
    slotLookup (224 * 601) 0 8 oddLam12 63 = oddAngRow 224 12 63 := by
  cega

/-- The stored row `64` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row064 :
    slotLookup (224 * 601) 0 8 oddLam12 64 = oddAngRow 224 12 64 := by
  cega

/-- The stored row `65` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row065 :
    slotLookup (224 * 601) 0 8 oddLam12 65 = oddAngRow 224 12 65 := by
  cega

/-- The stored row `66` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row066 :
    slotLookup (224 * 601) 0 8 oddLam12 66 = oddAngRow 224 12 66 := by
  cega

/-- The stored row `67` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row067 :
    slotLookup (224 * 601) 0 8 oddLam12 67 = oddAngRow 224 12 67 := by
  cega

/-- The stored row `68` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row068 :
    slotLookup (224 * 601) 0 8 oddLam12 68 = oddAngRow 224 12 68 := by
  cega

/-- The stored row `69` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row069 :
    slotLookup (224 * 601) 0 8 oddLam12 69 = oddAngRow 224 12 69 := by
  cega

/-- The stored row `70` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row070 :
    slotLookup (224 * 601) 0 8 oddLam12 70 = oddAngRow 224 12 70 := by
  cega

/-- The stored row `71` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row071 :
    slotLookup (224 * 601) 0 8 oddLam12 71 = oddAngRow 224 12 71 := by
  cega

/-- The stored row `72` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row072 :
    slotLookup (224 * 601) 0 8 oddLam12 72 = oddAngRow 224 12 72 := by
  cega

/-- The stored row `73` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row073 :
    slotLookup (224 * 601) 0 8 oddLam12 73 = oddAngRow 224 12 73 := by
  cega

/-- The stored row `74` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row074 :
    slotLookup (224 * 601) 0 8 oddLam12 74 = oddAngRow 224 12 74 := by
  cega

/-- The stored row `75` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row075 :
    slotLookup (224 * 601) 0 8 oddLam12 75 = oddAngRow 224 12 75 := by
  cega

/-- The stored row `76` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row076 :
    slotLookup (224 * 601) 0 8 oddLam12 76 = oddAngRow 224 12 76 := by
  cega

/-- The stored row `77` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row077 :
    slotLookup (224 * 601) 0 8 oddLam12 77 = oddAngRow 224 12 77 := by
  cega

/-- The stored row `78` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row078 :
    slotLookup (224 * 601) 0 8 oddLam12 78 = oddAngRow 224 12 78 := by
  cega

/-- The stored row `79` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row079 :
    slotLookup (224 * 601) 0 8 oddLam12 79 = oddAngRow 224 12 79 := by
  cega

/-- The stored row `80` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row080 :
    slotLookup (224 * 601) 0 8 oddLam12 80 = oddAngRow 224 12 80 := by
  cega

/-- The stored row `81` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row081 :
    slotLookup (224 * 601) 0 8 oddLam12 81 = oddAngRow 224 12 81 := by
  cega

/-- The stored row `82` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row082 :
    slotLookup (224 * 601) 0 8 oddLam12 82 = oddAngRow 224 12 82 := by
  cega

/-- The stored row `83` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row083 :
    slotLookup (224 * 601) 0 8 oddLam12 83 = oddAngRow 224 12 83 := by
  cega

/-- The stored row `84` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row084 :
    slotLookup (224 * 601) 0 8 oddLam12 84 = oddAngRow 224 12 84 := by
  cega

/-- The stored row `85` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row085 :
    slotLookup (224 * 601) 0 8 oddLam12 85 = oddAngRow 224 12 85 := by
  cega

/-- The stored row `86` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row086 :
    slotLookup (224 * 601) 0 8 oddLam12 86 = oddAngRow 224 12 86 := by
  cega

/-- The stored row `87` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row087 :
    slotLookup (224 * 601) 0 8 oddLam12 87 = oddAngRow 224 12 87 := by
  cega

/-- The stored row `88` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row088 :
    slotLookup (224 * 601) 0 8 oddLam12 88 = oddAngRow 224 12 88 := by
  cega

/-- The stored row `89` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row089 :
    slotLookup (224 * 601) 0 8 oddLam12 89 = oddAngRow 224 12 89 := by
  cega

/-- The stored row `90` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row090 :
    slotLookup (224 * 601) 0 8 oddLam12 90 = oddAngRow 224 12 90 := by
  cega

/-- The stored row `91` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row091 :
    slotLookup (224 * 601) 0 8 oddLam12 91 = oddAngRow 224 12 91 := by
  cega

/-- The stored row `92` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row092 :
    slotLookup (224 * 601) 0 8 oddLam12 92 = oddAngRow 224 12 92 := by
  cega

/-- The stored row `93` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row093 :
    slotLookup (224 * 601) 0 8 oddLam12 93 = oddAngRow 224 12 93 := by
  cega

/-- The stored row `94` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row094 :
    slotLookup (224 * 601) 0 8 oddLam12 94 = oddAngRow 224 12 94 := by
  cega

/-- The stored row `95` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row095 :
    slotLookup (224 * 601) 0 8 oddLam12 95 = oddAngRow 224 12 95 := by
  cega

/-- The stored row `96` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row096 :
    slotLookup (224 * 601) 0 8 oddLam12 96 = oddAngRow 224 12 96 := by
  cega

/-- The stored row `97` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row097 :
    slotLookup (224 * 601) 0 8 oddLam12 97 = oddAngRow 224 12 97 := by
  cega

/-- The stored row `98` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row098 :
    slotLookup (224 * 601) 0 8 oddLam12 98 = oddAngRow 224 12 98 := by
  cega

/-- The stored row `99` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row099 :
    slotLookup (224 * 601) 0 8 oddLam12 99 = oddAngRow 224 12 99 := by
  cega

/-- The stored rows `50` to `99` of the family `12` of the odd fields are the rows of the
program. -/
theorem oddLam12_rows01 {l : ℕ} (h0 : 50 ≤ l) (h1 : l < 100) :
    slotLookup (224 * 601) 0 8 oddLam12 l = oddAngRow 224 12 l := by
  interval_cases l
  exacts [oddLam12_row050, oddLam12_row051, oddLam12_row052, oddLam12_row053, oddLam12_row054,
    oddLam12_row055, oddLam12_row056, oddLam12_row057, oddLam12_row058, oddLam12_row059,
    oddLam12_row060, oddLam12_row061, oddLam12_row062, oddLam12_row063, oddLam12_row064,
    oddLam12_row065, oddLam12_row066, oddLam12_row067, oddLam12_row068, oddLam12_row069,
    oddLam12_row070, oddLam12_row071, oddLam12_row072, oddLam12_row073, oddLam12_row074,
    oddLam12_row075, oddLam12_row076, oddLam12_row077, oddLam12_row078, oddLam12_row079,
    oddLam12_row080, oddLam12_row081, oddLam12_row082, oddLam12_row083, oddLam12_row084,
    oddLam12_row085, oddLam12_row086, oddLam12_row087, oddLam12_row088, oddLam12_row089,
    oddLam12_row090, oddLam12_row091, oddLam12_row092, oddLam12_row093, oddLam12_row094,
    oddLam12_row095, oddLam12_row096, oddLam12_row097, oddLam12_row098, oddLam12_row099]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
