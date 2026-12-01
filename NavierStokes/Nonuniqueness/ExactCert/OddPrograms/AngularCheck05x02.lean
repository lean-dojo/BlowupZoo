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
# The stored angular rows `100` to `149` of the family `5` of the odd fields

## Motivation

The literal `oddLam5` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `100` to `149` the rows `oddAngRow 224 5 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam5_row100` to `oddLam5_row149` (one example each): one stored row is the row of the
  program.
* `oddLam5_rows02`: the same for every row `l` with `100 ≤ l < 150`.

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

/-- The stored row `100` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row100 :
    slotLookup (224 * 601) 0 8 oddLam5 100 = oddAngRow 224 5 100 := by
  cega

/-- The stored row `101` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row101 :
    slotLookup (224 * 601) 0 8 oddLam5 101 = oddAngRow 224 5 101 := by
  cega

/-- The stored row `102` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row102 :
    slotLookup (224 * 601) 0 8 oddLam5 102 = oddAngRow 224 5 102 := by
  cega

/-- The stored row `103` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row103 :
    slotLookup (224 * 601) 0 8 oddLam5 103 = oddAngRow 224 5 103 := by
  cega

/-- The stored row `104` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row104 :
    slotLookup (224 * 601) 0 8 oddLam5 104 = oddAngRow 224 5 104 := by
  cega

/-- The stored row `105` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row105 :
    slotLookup (224 * 601) 0 8 oddLam5 105 = oddAngRow 224 5 105 := by
  cega

/-- The stored row `106` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row106 :
    slotLookup (224 * 601) 0 8 oddLam5 106 = oddAngRow 224 5 106 := by
  cega

/-- The stored row `107` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row107 :
    slotLookup (224 * 601) 0 8 oddLam5 107 = oddAngRow 224 5 107 := by
  cega

/-- The stored row `108` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row108 :
    slotLookup (224 * 601) 0 8 oddLam5 108 = oddAngRow 224 5 108 := by
  cega

/-- The stored row `109` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row109 :
    slotLookup (224 * 601) 0 8 oddLam5 109 = oddAngRow 224 5 109 := by
  cega

/-- The stored row `110` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row110 :
    slotLookup (224 * 601) 0 8 oddLam5 110 = oddAngRow 224 5 110 := by
  cega

/-- The stored row `111` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row111 :
    slotLookup (224 * 601) 0 8 oddLam5 111 = oddAngRow 224 5 111 := by
  cega

/-- The stored row `112` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row112 :
    slotLookup (224 * 601) 0 8 oddLam5 112 = oddAngRow 224 5 112 := by
  cega

/-- The stored row `113` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row113 :
    slotLookup (224 * 601) 0 8 oddLam5 113 = oddAngRow 224 5 113 := by
  cega

/-- The stored row `114` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row114 :
    slotLookup (224 * 601) 0 8 oddLam5 114 = oddAngRow 224 5 114 := by
  cega

/-- The stored row `115` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row115 :
    slotLookup (224 * 601) 0 8 oddLam5 115 = oddAngRow 224 5 115 := by
  cega

/-- The stored row `116` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row116 :
    slotLookup (224 * 601) 0 8 oddLam5 116 = oddAngRow 224 5 116 := by
  cega

/-- The stored row `117` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row117 :
    slotLookup (224 * 601) 0 8 oddLam5 117 = oddAngRow 224 5 117 := by
  cega

/-- The stored row `118` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row118 :
    slotLookup (224 * 601) 0 8 oddLam5 118 = oddAngRow 224 5 118 := by
  cega

/-- The stored row `119` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row119 :
    slotLookup (224 * 601) 0 8 oddLam5 119 = oddAngRow 224 5 119 := by
  cega

/-- The stored row `120` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row120 :
    slotLookup (224 * 601) 0 8 oddLam5 120 = oddAngRow 224 5 120 := by
  cega

/-- The stored row `121` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row121 :
    slotLookup (224 * 601) 0 8 oddLam5 121 = oddAngRow 224 5 121 := by
  cega

/-- The stored row `122` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row122 :
    slotLookup (224 * 601) 0 8 oddLam5 122 = oddAngRow 224 5 122 := by
  cega

/-- The stored row `123` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row123 :
    slotLookup (224 * 601) 0 8 oddLam5 123 = oddAngRow 224 5 123 := by
  cega

/-- The stored row `124` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row124 :
    slotLookup (224 * 601) 0 8 oddLam5 124 = oddAngRow 224 5 124 := by
  cega

/-- The stored row `125` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row125 :
    slotLookup (224 * 601) 0 8 oddLam5 125 = oddAngRow 224 5 125 := by
  cega

/-- The stored row `126` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row126 :
    slotLookup (224 * 601) 0 8 oddLam5 126 = oddAngRow 224 5 126 := by
  cega

/-- The stored row `127` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row127 :
    slotLookup (224 * 601) 0 8 oddLam5 127 = oddAngRow 224 5 127 := by
  cega

/-- The stored row `128` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row128 :
    slotLookup (224 * 601) 0 8 oddLam5 128 = oddAngRow 224 5 128 := by
  cega

/-- The stored row `129` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row129 :
    slotLookup (224 * 601) 0 8 oddLam5 129 = oddAngRow 224 5 129 := by
  cega

/-- The stored row `130` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row130 :
    slotLookup (224 * 601) 0 8 oddLam5 130 = oddAngRow 224 5 130 := by
  cega

/-- The stored row `131` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row131 :
    slotLookup (224 * 601) 0 8 oddLam5 131 = oddAngRow 224 5 131 := by
  cega

/-- The stored row `132` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row132 :
    slotLookup (224 * 601) 0 8 oddLam5 132 = oddAngRow 224 5 132 := by
  cega

/-- The stored row `133` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row133 :
    slotLookup (224 * 601) 0 8 oddLam5 133 = oddAngRow 224 5 133 := by
  cega

/-- The stored row `134` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row134 :
    slotLookup (224 * 601) 0 8 oddLam5 134 = oddAngRow 224 5 134 := by
  cega

/-- The stored row `135` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row135 :
    slotLookup (224 * 601) 0 8 oddLam5 135 = oddAngRow 224 5 135 := by
  cega

/-- The stored row `136` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row136 :
    slotLookup (224 * 601) 0 8 oddLam5 136 = oddAngRow 224 5 136 := by
  cega

/-- The stored row `137` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row137 :
    slotLookup (224 * 601) 0 8 oddLam5 137 = oddAngRow 224 5 137 := by
  cega

/-- The stored row `138` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row138 :
    slotLookup (224 * 601) 0 8 oddLam5 138 = oddAngRow 224 5 138 := by
  cega

/-- The stored row `139` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row139 :
    slotLookup (224 * 601) 0 8 oddLam5 139 = oddAngRow 224 5 139 := by
  cega

/-- The stored row `140` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row140 :
    slotLookup (224 * 601) 0 8 oddLam5 140 = oddAngRow 224 5 140 := by
  cega

/-- The stored row `141` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row141 :
    slotLookup (224 * 601) 0 8 oddLam5 141 = oddAngRow 224 5 141 := by
  cega

/-- The stored row `142` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row142 :
    slotLookup (224 * 601) 0 8 oddLam5 142 = oddAngRow 224 5 142 := by
  cega

/-- The stored row `143` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row143 :
    slotLookup (224 * 601) 0 8 oddLam5 143 = oddAngRow 224 5 143 := by
  cega

/-- The stored row `144` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row144 :
    slotLookup (224 * 601) 0 8 oddLam5 144 = oddAngRow 224 5 144 := by
  cega

/-- The stored row `145` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row145 :
    slotLookup (224 * 601) 0 8 oddLam5 145 = oddAngRow 224 5 145 := by
  cega

/-- The stored row `146` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row146 :
    slotLookup (224 * 601) 0 8 oddLam5 146 = oddAngRow 224 5 146 := by
  cega

/-- The stored row `147` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row147 :
    slotLookup (224 * 601) 0 8 oddLam5 147 = oddAngRow 224 5 147 := by
  cega

/-- The stored row `148` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row148 :
    slotLookup (224 * 601) 0 8 oddLam5 148 = oddAngRow 224 5 148 := by
  cega

/-- The stored row `149` of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row149 :
    slotLookup (224 * 601) 0 8 oddLam5 149 = oddAngRow 224 5 149 := by
  cega

/-- The stored rows `100` to `149` of the family `5` of the odd fields are the rows of the
program. -/
theorem oddLam5_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam5 l = oddAngRow 224 5 l := by
  interval_cases l
  exacts [oddLam5_row100, oddLam5_row101, oddLam5_row102, oddLam5_row103, oddLam5_row104,
    oddLam5_row105, oddLam5_row106, oddLam5_row107, oddLam5_row108, oddLam5_row109,
    oddLam5_row110, oddLam5_row111, oddLam5_row112, oddLam5_row113, oddLam5_row114,
    oddLam5_row115, oddLam5_row116, oddLam5_row117, oddLam5_row118, oddLam5_row119,
    oddLam5_row120, oddLam5_row121, oddLam5_row122, oddLam5_row123, oddLam5_row124,
    oddLam5_row125, oddLam5_row126, oddLam5_row127, oddLam5_row128, oddLam5_row129,
    oddLam5_row130, oddLam5_row131, oddLam5_row132, oddLam5_row133, oddLam5_row134,
    oddLam5_row135, oddLam5_row136, oddLam5_row137, oddLam5_row138, oddLam5_row139,
    oddLam5_row140, oddLam5_row141, oddLam5_row142, oddLam5_row143, oddLam5_row144,
    oddLam5_row145, oddLam5_row146, oddLam5_row147, oddLam5_row148, oddLam5_row149]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
