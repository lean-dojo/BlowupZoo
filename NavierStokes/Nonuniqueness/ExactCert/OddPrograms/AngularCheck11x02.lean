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
# The stored angular rows `100` to `149` of the family `11` of the odd fields

## Motivation

The literal `oddLam11` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `100` to `149` the rows `oddAngRow 224 11 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam11_row100` to `oddLam11_row149` (one example each): one stored row is the row of the
  program.
* `oddLam11_rows02`: the same for every row `l` with `100 ≤ l < 150`.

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

/-- The stored row `100` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row100 :
    slotLookup (224 * 601) 0 8 oddLam11 100 = oddAngRow 224 11 100 := by
  cega

/-- The stored row `101` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row101 :
    slotLookup (224 * 601) 0 8 oddLam11 101 = oddAngRow 224 11 101 := by
  cega

/-- The stored row `102` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row102 :
    slotLookup (224 * 601) 0 8 oddLam11 102 = oddAngRow 224 11 102 := by
  cega

/-- The stored row `103` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row103 :
    slotLookup (224 * 601) 0 8 oddLam11 103 = oddAngRow 224 11 103 := by
  cega

/-- The stored row `104` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row104 :
    slotLookup (224 * 601) 0 8 oddLam11 104 = oddAngRow 224 11 104 := by
  cega

/-- The stored row `105` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row105 :
    slotLookup (224 * 601) 0 8 oddLam11 105 = oddAngRow 224 11 105 := by
  cega

/-- The stored row `106` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row106 :
    slotLookup (224 * 601) 0 8 oddLam11 106 = oddAngRow 224 11 106 := by
  cega

/-- The stored row `107` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row107 :
    slotLookup (224 * 601) 0 8 oddLam11 107 = oddAngRow 224 11 107 := by
  cega

/-- The stored row `108` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row108 :
    slotLookup (224 * 601) 0 8 oddLam11 108 = oddAngRow 224 11 108 := by
  cega

/-- The stored row `109` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row109 :
    slotLookup (224 * 601) 0 8 oddLam11 109 = oddAngRow 224 11 109 := by
  cega

/-- The stored row `110` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row110 :
    slotLookup (224 * 601) 0 8 oddLam11 110 = oddAngRow 224 11 110 := by
  cega

/-- The stored row `111` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row111 :
    slotLookup (224 * 601) 0 8 oddLam11 111 = oddAngRow 224 11 111 := by
  cega

/-- The stored row `112` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row112 :
    slotLookup (224 * 601) 0 8 oddLam11 112 = oddAngRow 224 11 112 := by
  cega

/-- The stored row `113` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row113 :
    slotLookup (224 * 601) 0 8 oddLam11 113 = oddAngRow 224 11 113 := by
  cega

/-- The stored row `114` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row114 :
    slotLookup (224 * 601) 0 8 oddLam11 114 = oddAngRow 224 11 114 := by
  cega

/-- The stored row `115` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row115 :
    slotLookup (224 * 601) 0 8 oddLam11 115 = oddAngRow 224 11 115 := by
  cega

/-- The stored row `116` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row116 :
    slotLookup (224 * 601) 0 8 oddLam11 116 = oddAngRow 224 11 116 := by
  cega

/-- The stored row `117` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row117 :
    slotLookup (224 * 601) 0 8 oddLam11 117 = oddAngRow 224 11 117 := by
  cega

/-- The stored row `118` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row118 :
    slotLookup (224 * 601) 0 8 oddLam11 118 = oddAngRow 224 11 118 := by
  cega

/-- The stored row `119` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row119 :
    slotLookup (224 * 601) 0 8 oddLam11 119 = oddAngRow 224 11 119 := by
  cega

/-- The stored row `120` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row120 :
    slotLookup (224 * 601) 0 8 oddLam11 120 = oddAngRow 224 11 120 := by
  cega

/-- The stored row `121` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row121 :
    slotLookup (224 * 601) 0 8 oddLam11 121 = oddAngRow 224 11 121 := by
  cega

/-- The stored row `122` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row122 :
    slotLookup (224 * 601) 0 8 oddLam11 122 = oddAngRow 224 11 122 := by
  cega

/-- The stored row `123` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row123 :
    slotLookup (224 * 601) 0 8 oddLam11 123 = oddAngRow 224 11 123 := by
  cega

/-- The stored row `124` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row124 :
    slotLookup (224 * 601) 0 8 oddLam11 124 = oddAngRow 224 11 124 := by
  cega

/-- The stored row `125` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row125 :
    slotLookup (224 * 601) 0 8 oddLam11 125 = oddAngRow 224 11 125 := by
  cega

/-- The stored row `126` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row126 :
    slotLookup (224 * 601) 0 8 oddLam11 126 = oddAngRow 224 11 126 := by
  cega

/-- The stored row `127` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row127 :
    slotLookup (224 * 601) 0 8 oddLam11 127 = oddAngRow 224 11 127 := by
  cega

/-- The stored row `128` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row128 :
    slotLookup (224 * 601) 0 8 oddLam11 128 = oddAngRow 224 11 128 := by
  cega

/-- The stored row `129` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row129 :
    slotLookup (224 * 601) 0 8 oddLam11 129 = oddAngRow 224 11 129 := by
  cega

/-- The stored row `130` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row130 :
    slotLookup (224 * 601) 0 8 oddLam11 130 = oddAngRow 224 11 130 := by
  cega

/-- The stored row `131` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row131 :
    slotLookup (224 * 601) 0 8 oddLam11 131 = oddAngRow 224 11 131 := by
  cega

/-- The stored row `132` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row132 :
    slotLookup (224 * 601) 0 8 oddLam11 132 = oddAngRow 224 11 132 := by
  cega

/-- The stored row `133` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row133 :
    slotLookup (224 * 601) 0 8 oddLam11 133 = oddAngRow 224 11 133 := by
  cega

/-- The stored row `134` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row134 :
    slotLookup (224 * 601) 0 8 oddLam11 134 = oddAngRow 224 11 134 := by
  cega

/-- The stored row `135` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row135 :
    slotLookup (224 * 601) 0 8 oddLam11 135 = oddAngRow 224 11 135 := by
  cega

/-- The stored row `136` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row136 :
    slotLookup (224 * 601) 0 8 oddLam11 136 = oddAngRow 224 11 136 := by
  cega

/-- The stored row `137` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row137 :
    slotLookup (224 * 601) 0 8 oddLam11 137 = oddAngRow 224 11 137 := by
  cega

/-- The stored row `138` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row138 :
    slotLookup (224 * 601) 0 8 oddLam11 138 = oddAngRow 224 11 138 := by
  cega

/-- The stored row `139` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row139 :
    slotLookup (224 * 601) 0 8 oddLam11 139 = oddAngRow 224 11 139 := by
  cega

/-- The stored row `140` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row140 :
    slotLookup (224 * 601) 0 8 oddLam11 140 = oddAngRow 224 11 140 := by
  cega

/-- The stored row `141` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row141 :
    slotLookup (224 * 601) 0 8 oddLam11 141 = oddAngRow 224 11 141 := by
  cega

/-- The stored row `142` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row142 :
    slotLookup (224 * 601) 0 8 oddLam11 142 = oddAngRow 224 11 142 := by
  cega

/-- The stored row `143` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row143 :
    slotLookup (224 * 601) 0 8 oddLam11 143 = oddAngRow 224 11 143 := by
  cega

/-- The stored row `144` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row144 :
    slotLookup (224 * 601) 0 8 oddLam11 144 = oddAngRow 224 11 144 := by
  cega

/-- The stored row `145` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row145 :
    slotLookup (224 * 601) 0 8 oddLam11 145 = oddAngRow 224 11 145 := by
  cega

/-- The stored row `146` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row146 :
    slotLookup (224 * 601) 0 8 oddLam11 146 = oddAngRow 224 11 146 := by
  cega

/-- The stored row `147` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row147 :
    slotLookup (224 * 601) 0 8 oddLam11 147 = oddAngRow 224 11 147 := by
  cega

/-- The stored row `148` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row148 :
    slotLookup (224 * 601) 0 8 oddLam11 148 = oddAngRow 224 11 148 := by
  cega

/-- The stored row `149` of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row149 :
    slotLookup (224 * 601) 0 8 oddLam11 149 = oddAngRow 224 11 149 := by
  cega

/-- The stored rows `100` to `149` of the family `11` of the odd fields are the rows of the
program. -/
theorem oddLam11_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam11 l = oddAngRow 224 11 l := by
  interval_cases l
  exacts [oddLam11_row100, oddLam11_row101, oddLam11_row102, oddLam11_row103, oddLam11_row104,
    oddLam11_row105, oddLam11_row106, oddLam11_row107, oddLam11_row108, oddLam11_row109,
    oddLam11_row110, oddLam11_row111, oddLam11_row112, oddLam11_row113, oddLam11_row114,
    oddLam11_row115, oddLam11_row116, oddLam11_row117, oddLam11_row118, oddLam11_row119,
    oddLam11_row120, oddLam11_row121, oddLam11_row122, oddLam11_row123, oddLam11_row124,
    oddLam11_row125, oddLam11_row126, oddLam11_row127, oddLam11_row128, oddLam11_row129,
    oddLam11_row130, oddLam11_row131, oddLam11_row132, oddLam11_row133, oddLam11_row134,
    oddLam11_row135, oddLam11_row136, oddLam11_row137, oddLam11_row138, oddLam11_row139,
    oddLam11_row140, oddLam11_row141, oddLam11_row142, oddLam11_row143, oddLam11_row144,
    oddLam11_row145, oddLam11_row146, oddLam11_row147, oddLam11_row148, oddLam11_row149]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
