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
# The stored angular rows `100` to `149` of the family `2` of the odd fields

## Motivation

The literal `oddLam2` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `100` to `149` the rows `oddAngRow 224 2 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam2_row100` to `oddLam2_row149` (one example each): one stored row is the row of the
  program.
* `oddLam2_rows02`: the same for every row `l` with `100 ≤ l < 150`.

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

/-- The stored row `100` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row100 :
    slotLookup (224 * 601) 0 8 oddLam2 100 = oddAngRow 224 2 100 := by
  cega

/-- The stored row `101` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row101 :
    slotLookup (224 * 601) 0 8 oddLam2 101 = oddAngRow 224 2 101 := by
  cega

/-- The stored row `102` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row102 :
    slotLookup (224 * 601) 0 8 oddLam2 102 = oddAngRow 224 2 102 := by
  cega

/-- The stored row `103` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row103 :
    slotLookup (224 * 601) 0 8 oddLam2 103 = oddAngRow 224 2 103 := by
  cega

/-- The stored row `104` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row104 :
    slotLookup (224 * 601) 0 8 oddLam2 104 = oddAngRow 224 2 104 := by
  cega

/-- The stored row `105` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row105 :
    slotLookup (224 * 601) 0 8 oddLam2 105 = oddAngRow 224 2 105 := by
  cega

/-- The stored row `106` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row106 :
    slotLookup (224 * 601) 0 8 oddLam2 106 = oddAngRow 224 2 106 := by
  cega

/-- The stored row `107` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row107 :
    slotLookup (224 * 601) 0 8 oddLam2 107 = oddAngRow 224 2 107 := by
  cega

/-- The stored row `108` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row108 :
    slotLookup (224 * 601) 0 8 oddLam2 108 = oddAngRow 224 2 108 := by
  cega

/-- The stored row `109` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row109 :
    slotLookup (224 * 601) 0 8 oddLam2 109 = oddAngRow 224 2 109 := by
  cega

/-- The stored row `110` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row110 :
    slotLookup (224 * 601) 0 8 oddLam2 110 = oddAngRow 224 2 110 := by
  cega

/-- The stored row `111` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row111 :
    slotLookup (224 * 601) 0 8 oddLam2 111 = oddAngRow 224 2 111 := by
  cega

/-- The stored row `112` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row112 :
    slotLookup (224 * 601) 0 8 oddLam2 112 = oddAngRow 224 2 112 := by
  cega

/-- The stored row `113` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row113 :
    slotLookup (224 * 601) 0 8 oddLam2 113 = oddAngRow 224 2 113 := by
  cega

/-- The stored row `114` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row114 :
    slotLookup (224 * 601) 0 8 oddLam2 114 = oddAngRow 224 2 114 := by
  cega

/-- The stored row `115` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row115 :
    slotLookup (224 * 601) 0 8 oddLam2 115 = oddAngRow 224 2 115 := by
  cega

/-- The stored row `116` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row116 :
    slotLookup (224 * 601) 0 8 oddLam2 116 = oddAngRow 224 2 116 := by
  cega

/-- The stored row `117` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row117 :
    slotLookup (224 * 601) 0 8 oddLam2 117 = oddAngRow 224 2 117 := by
  cega

/-- The stored row `118` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row118 :
    slotLookup (224 * 601) 0 8 oddLam2 118 = oddAngRow 224 2 118 := by
  cega

/-- The stored row `119` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row119 :
    slotLookup (224 * 601) 0 8 oddLam2 119 = oddAngRow 224 2 119 := by
  cega

/-- The stored row `120` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row120 :
    slotLookup (224 * 601) 0 8 oddLam2 120 = oddAngRow 224 2 120 := by
  cega

/-- The stored row `121` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row121 :
    slotLookup (224 * 601) 0 8 oddLam2 121 = oddAngRow 224 2 121 := by
  cega

/-- The stored row `122` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row122 :
    slotLookup (224 * 601) 0 8 oddLam2 122 = oddAngRow 224 2 122 := by
  cega

/-- The stored row `123` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row123 :
    slotLookup (224 * 601) 0 8 oddLam2 123 = oddAngRow 224 2 123 := by
  cega

/-- The stored row `124` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row124 :
    slotLookup (224 * 601) 0 8 oddLam2 124 = oddAngRow 224 2 124 := by
  cega

/-- The stored row `125` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row125 :
    slotLookup (224 * 601) 0 8 oddLam2 125 = oddAngRow 224 2 125 := by
  cega

/-- The stored row `126` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row126 :
    slotLookup (224 * 601) 0 8 oddLam2 126 = oddAngRow 224 2 126 := by
  cega

/-- The stored row `127` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row127 :
    slotLookup (224 * 601) 0 8 oddLam2 127 = oddAngRow 224 2 127 := by
  cega

/-- The stored row `128` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row128 :
    slotLookup (224 * 601) 0 8 oddLam2 128 = oddAngRow 224 2 128 := by
  cega

/-- The stored row `129` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row129 :
    slotLookup (224 * 601) 0 8 oddLam2 129 = oddAngRow 224 2 129 := by
  cega

/-- The stored row `130` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row130 :
    slotLookup (224 * 601) 0 8 oddLam2 130 = oddAngRow 224 2 130 := by
  cega

/-- The stored row `131` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row131 :
    slotLookup (224 * 601) 0 8 oddLam2 131 = oddAngRow 224 2 131 := by
  cega

/-- The stored row `132` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row132 :
    slotLookup (224 * 601) 0 8 oddLam2 132 = oddAngRow 224 2 132 := by
  cega

/-- The stored row `133` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row133 :
    slotLookup (224 * 601) 0 8 oddLam2 133 = oddAngRow 224 2 133 := by
  cega

/-- The stored row `134` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row134 :
    slotLookup (224 * 601) 0 8 oddLam2 134 = oddAngRow 224 2 134 := by
  cega

/-- The stored row `135` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row135 :
    slotLookup (224 * 601) 0 8 oddLam2 135 = oddAngRow 224 2 135 := by
  cega

/-- The stored row `136` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row136 :
    slotLookup (224 * 601) 0 8 oddLam2 136 = oddAngRow 224 2 136 := by
  cega

/-- The stored row `137` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row137 :
    slotLookup (224 * 601) 0 8 oddLam2 137 = oddAngRow 224 2 137 := by
  cega

/-- The stored row `138` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row138 :
    slotLookup (224 * 601) 0 8 oddLam2 138 = oddAngRow 224 2 138 := by
  cega

/-- The stored row `139` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row139 :
    slotLookup (224 * 601) 0 8 oddLam2 139 = oddAngRow 224 2 139 := by
  cega

/-- The stored row `140` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row140 :
    slotLookup (224 * 601) 0 8 oddLam2 140 = oddAngRow 224 2 140 := by
  cega

/-- The stored row `141` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row141 :
    slotLookup (224 * 601) 0 8 oddLam2 141 = oddAngRow 224 2 141 := by
  cega

/-- The stored row `142` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row142 :
    slotLookup (224 * 601) 0 8 oddLam2 142 = oddAngRow 224 2 142 := by
  cega

/-- The stored row `143` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row143 :
    slotLookup (224 * 601) 0 8 oddLam2 143 = oddAngRow 224 2 143 := by
  cega

/-- The stored row `144` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row144 :
    slotLookup (224 * 601) 0 8 oddLam2 144 = oddAngRow 224 2 144 := by
  cega

/-- The stored row `145` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row145 :
    slotLookup (224 * 601) 0 8 oddLam2 145 = oddAngRow 224 2 145 := by
  cega

/-- The stored row `146` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row146 :
    slotLookup (224 * 601) 0 8 oddLam2 146 = oddAngRow 224 2 146 := by
  cega

/-- The stored row `147` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row147 :
    slotLookup (224 * 601) 0 8 oddLam2 147 = oddAngRow 224 2 147 := by
  cega

/-- The stored row `148` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row148 :
    slotLookup (224 * 601) 0 8 oddLam2 148 = oddAngRow 224 2 148 := by
  cega

/-- The stored row `149` of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row149 :
    slotLookup (224 * 601) 0 8 oddLam2 149 = oddAngRow 224 2 149 := by
  cega

/-- The stored rows `100` to `149` of the family `2` of the odd fields are the rows of the
program. -/
theorem oddLam2_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam2 l = oddAngRow 224 2 l := by
  interval_cases l
  exacts [oddLam2_row100, oddLam2_row101, oddLam2_row102, oddLam2_row103, oddLam2_row104,
    oddLam2_row105, oddLam2_row106, oddLam2_row107, oddLam2_row108, oddLam2_row109,
    oddLam2_row110, oddLam2_row111, oddLam2_row112, oddLam2_row113, oddLam2_row114,
    oddLam2_row115, oddLam2_row116, oddLam2_row117, oddLam2_row118, oddLam2_row119,
    oddLam2_row120, oddLam2_row121, oddLam2_row122, oddLam2_row123, oddLam2_row124,
    oddLam2_row125, oddLam2_row126, oddLam2_row127, oddLam2_row128, oddLam2_row129,
    oddLam2_row130, oddLam2_row131, oddLam2_row132, oddLam2_row133, oddLam2_row134,
    oddLam2_row135, oddLam2_row136, oddLam2_row137, oddLam2_row138, oddLam2_row139,
    oddLam2_row140, oddLam2_row141, oddLam2_row142, oddLam2_row143, oddLam2_row144,
    oddLam2_row145, oddLam2_row146, oddLam2_row147, oddLam2_row148, oddLam2_row149]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
