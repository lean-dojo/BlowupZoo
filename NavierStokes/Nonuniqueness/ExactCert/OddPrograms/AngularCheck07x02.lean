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
# The stored angular rows `100` to `149` of the family `7` of the odd fields

## Motivation

The literal `oddLam7` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `100` to `149` the rows `oddAngRow 224 7 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam7_row100` to `oddLam7_row149` (one example each): one stored row is the row of the
  program.
* `oddLam7_rows02`: the same for every row `l` with `100 ≤ l < 150`.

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

/-- The stored row `100` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row100 :
    slotLookup (224 * 601) 0 8 oddLam7 100 = oddAngRow 224 7 100 := by
  cega

/-- The stored row `101` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row101 :
    slotLookup (224 * 601) 0 8 oddLam7 101 = oddAngRow 224 7 101 := by
  cega

/-- The stored row `102` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row102 :
    slotLookup (224 * 601) 0 8 oddLam7 102 = oddAngRow 224 7 102 := by
  cega

/-- The stored row `103` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row103 :
    slotLookup (224 * 601) 0 8 oddLam7 103 = oddAngRow 224 7 103 := by
  cega

/-- The stored row `104` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row104 :
    slotLookup (224 * 601) 0 8 oddLam7 104 = oddAngRow 224 7 104 := by
  cega

/-- The stored row `105` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row105 :
    slotLookup (224 * 601) 0 8 oddLam7 105 = oddAngRow 224 7 105 := by
  cega

/-- The stored row `106` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row106 :
    slotLookup (224 * 601) 0 8 oddLam7 106 = oddAngRow 224 7 106 := by
  cega

/-- The stored row `107` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row107 :
    slotLookup (224 * 601) 0 8 oddLam7 107 = oddAngRow 224 7 107 := by
  cega

/-- The stored row `108` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row108 :
    slotLookup (224 * 601) 0 8 oddLam7 108 = oddAngRow 224 7 108 := by
  cega

/-- The stored row `109` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row109 :
    slotLookup (224 * 601) 0 8 oddLam7 109 = oddAngRow 224 7 109 := by
  cega

/-- The stored row `110` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row110 :
    slotLookup (224 * 601) 0 8 oddLam7 110 = oddAngRow 224 7 110 := by
  cega

/-- The stored row `111` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row111 :
    slotLookup (224 * 601) 0 8 oddLam7 111 = oddAngRow 224 7 111 := by
  cega

/-- The stored row `112` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row112 :
    slotLookup (224 * 601) 0 8 oddLam7 112 = oddAngRow 224 7 112 := by
  cega

/-- The stored row `113` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row113 :
    slotLookup (224 * 601) 0 8 oddLam7 113 = oddAngRow 224 7 113 := by
  cega

/-- The stored row `114` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row114 :
    slotLookup (224 * 601) 0 8 oddLam7 114 = oddAngRow 224 7 114 := by
  cega

/-- The stored row `115` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row115 :
    slotLookup (224 * 601) 0 8 oddLam7 115 = oddAngRow 224 7 115 := by
  cega

/-- The stored row `116` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row116 :
    slotLookup (224 * 601) 0 8 oddLam7 116 = oddAngRow 224 7 116 := by
  cega

/-- The stored row `117` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row117 :
    slotLookup (224 * 601) 0 8 oddLam7 117 = oddAngRow 224 7 117 := by
  cega

/-- The stored row `118` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row118 :
    slotLookup (224 * 601) 0 8 oddLam7 118 = oddAngRow 224 7 118 := by
  cega

/-- The stored row `119` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row119 :
    slotLookup (224 * 601) 0 8 oddLam7 119 = oddAngRow 224 7 119 := by
  cega

/-- The stored row `120` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row120 :
    slotLookup (224 * 601) 0 8 oddLam7 120 = oddAngRow 224 7 120 := by
  cega

/-- The stored row `121` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row121 :
    slotLookup (224 * 601) 0 8 oddLam7 121 = oddAngRow 224 7 121 := by
  cega

/-- The stored row `122` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row122 :
    slotLookup (224 * 601) 0 8 oddLam7 122 = oddAngRow 224 7 122 := by
  cega

/-- The stored row `123` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row123 :
    slotLookup (224 * 601) 0 8 oddLam7 123 = oddAngRow 224 7 123 := by
  cega

/-- The stored row `124` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row124 :
    slotLookup (224 * 601) 0 8 oddLam7 124 = oddAngRow 224 7 124 := by
  cega

/-- The stored row `125` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row125 :
    slotLookup (224 * 601) 0 8 oddLam7 125 = oddAngRow 224 7 125 := by
  cega

/-- The stored row `126` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row126 :
    slotLookup (224 * 601) 0 8 oddLam7 126 = oddAngRow 224 7 126 := by
  cega

/-- The stored row `127` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row127 :
    slotLookup (224 * 601) 0 8 oddLam7 127 = oddAngRow 224 7 127 := by
  cega

/-- The stored row `128` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row128 :
    slotLookup (224 * 601) 0 8 oddLam7 128 = oddAngRow 224 7 128 := by
  cega

/-- The stored row `129` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row129 :
    slotLookup (224 * 601) 0 8 oddLam7 129 = oddAngRow 224 7 129 := by
  cega

/-- The stored row `130` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row130 :
    slotLookup (224 * 601) 0 8 oddLam7 130 = oddAngRow 224 7 130 := by
  cega

/-- The stored row `131` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row131 :
    slotLookup (224 * 601) 0 8 oddLam7 131 = oddAngRow 224 7 131 := by
  cega

/-- The stored row `132` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row132 :
    slotLookup (224 * 601) 0 8 oddLam7 132 = oddAngRow 224 7 132 := by
  cega

/-- The stored row `133` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row133 :
    slotLookup (224 * 601) 0 8 oddLam7 133 = oddAngRow 224 7 133 := by
  cega

/-- The stored row `134` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row134 :
    slotLookup (224 * 601) 0 8 oddLam7 134 = oddAngRow 224 7 134 := by
  cega

/-- The stored row `135` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row135 :
    slotLookup (224 * 601) 0 8 oddLam7 135 = oddAngRow 224 7 135 := by
  cega

/-- The stored row `136` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row136 :
    slotLookup (224 * 601) 0 8 oddLam7 136 = oddAngRow 224 7 136 := by
  cega

/-- The stored row `137` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row137 :
    slotLookup (224 * 601) 0 8 oddLam7 137 = oddAngRow 224 7 137 := by
  cega

/-- The stored row `138` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row138 :
    slotLookup (224 * 601) 0 8 oddLam7 138 = oddAngRow 224 7 138 := by
  cega

/-- The stored row `139` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row139 :
    slotLookup (224 * 601) 0 8 oddLam7 139 = oddAngRow 224 7 139 := by
  cega

/-- The stored row `140` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row140 :
    slotLookup (224 * 601) 0 8 oddLam7 140 = oddAngRow 224 7 140 := by
  cega

/-- The stored row `141` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row141 :
    slotLookup (224 * 601) 0 8 oddLam7 141 = oddAngRow 224 7 141 := by
  cega

/-- The stored row `142` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row142 :
    slotLookup (224 * 601) 0 8 oddLam7 142 = oddAngRow 224 7 142 := by
  cega

/-- The stored row `143` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row143 :
    slotLookup (224 * 601) 0 8 oddLam7 143 = oddAngRow 224 7 143 := by
  cega

/-- The stored row `144` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row144 :
    slotLookup (224 * 601) 0 8 oddLam7 144 = oddAngRow 224 7 144 := by
  cega

/-- The stored row `145` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row145 :
    slotLookup (224 * 601) 0 8 oddLam7 145 = oddAngRow 224 7 145 := by
  cega

/-- The stored row `146` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row146 :
    slotLookup (224 * 601) 0 8 oddLam7 146 = oddAngRow 224 7 146 := by
  cega

/-- The stored row `147` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row147 :
    slotLookup (224 * 601) 0 8 oddLam7 147 = oddAngRow 224 7 147 := by
  cega

/-- The stored row `148` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row148 :
    slotLookup (224 * 601) 0 8 oddLam7 148 = oddAngRow 224 7 148 := by
  cega

/-- The stored row `149` of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row149 :
    slotLookup (224 * 601) 0 8 oddLam7 149 = oddAngRow 224 7 149 := by
  cega

/-- The stored rows `100` to `149` of the family `7` of the odd fields are the rows of the
program. -/
theorem oddLam7_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam7 l = oddAngRow 224 7 l := by
  interval_cases l
  exacts [oddLam7_row100, oddLam7_row101, oddLam7_row102, oddLam7_row103, oddLam7_row104,
    oddLam7_row105, oddLam7_row106, oddLam7_row107, oddLam7_row108, oddLam7_row109,
    oddLam7_row110, oddLam7_row111, oddLam7_row112, oddLam7_row113, oddLam7_row114,
    oddLam7_row115, oddLam7_row116, oddLam7_row117, oddLam7_row118, oddLam7_row119,
    oddLam7_row120, oddLam7_row121, oddLam7_row122, oddLam7_row123, oddLam7_row124,
    oddLam7_row125, oddLam7_row126, oddLam7_row127, oddLam7_row128, oddLam7_row129,
    oddLam7_row130, oddLam7_row131, oddLam7_row132, oddLam7_row133, oddLam7_row134,
    oddLam7_row135, oddLam7_row136, oddLam7_row137, oddLam7_row138, oddLam7_row139,
    oddLam7_row140, oddLam7_row141, oddLam7_row142, oddLam7_row143, oddLam7_row144,
    oddLam7_row145, oddLam7_row146, oddLam7_row147, oddLam7_row148, oddLam7_row149]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
