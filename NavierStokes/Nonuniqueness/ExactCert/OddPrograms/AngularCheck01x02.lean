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
# The stored angular rows `100` to `149` of the family `1` of the odd fields

## Motivation

The literal `oddLam1` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `100` to `149` the rows `oddAngRow 224 1 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam1_row100` to `oddLam1_row149` (one example each): one stored row is the row of the
  program.
* `oddLam1_rows02`: the same for every row `l` with `100 ≤ l < 150`.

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

/-- The stored row `100` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row100 :
    slotLookup (224 * 601) 0 8 oddLam1 100 = oddAngRow 224 1 100 := by
  cega

/-- The stored row `101` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row101 :
    slotLookup (224 * 601) 0 8 oddLam1 101 = oddAngRow 224 1 101 := by
  cega

/-- The stored row `102` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row102 :
    slotLookup (224 * 601) 0 8 oddLam1 102 = oddAngRow 224 1 102 := by
  cega

/-- The stored row `103` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row103 :
    slotLookup (224 * 601) 0 8 oddLam1 103 = oddAngRow 224 1 103 := by
  cega

/-- The stored row `104` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row104 :
    slotLookup (224 * 601) 0 8 oddLam1 104 = oddAngRow 224 1 104 := by
  cega

/-- The stored row `105` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row105 :
    slotLookup (224 * 601) 0 8 oddLam1 105 = oddAngRow 224 1 105 := by
  cega

/-- The stored row `106` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row106 :
    slotLookup (224 * 601) 0 8 oddLam1 106 = oddAngRow 224 1 106 := by
  cega

/-- The stored row `107` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row107 :
    slotLookup (224 * 601) 0 8 oddLam1 107 = oddAngRow 224 1 107 := by
  cega

/-- The stored row `108` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row108 :
    slotLookup (224 * 601) 0 8 oddLam1 108 = oddAngRow 224 1 108 := by
  cega

/-- The stored row `109` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row109 :
    slotLookup (224 * 601) 0 8 oddLam1 109 = oddAngRow 224 1 109 := by
  cega

/-- The stored row `110` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row110 :
    slotLookup (224 * 601) 0 8 oddLam1 110 = oddAngRow 224 1 110 := by
  cega

/-- The stored row `111` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row111 :
    slotLookup (224 * 601) 0 8 oddLam1 111 = oddAngRow 224 1 111 := by
  cega

/-- The stored row `112` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row112 :
    slotLookup (224 * 601) 0 8 oddLam1 112 = oddAngRow 224 1 112 := by
  cega

/-- The stored row `113` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row113 :
    slotLookup (224 * 601) 0 8 oddLam1 113 = oddAngRow 224 1 113 := by
  cega

/-- The stored row `114` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row114 :
    slotLookup (224 * 601) 0 8 oddLam1 114 = oddAngRow 224 1 114 := by
  cega

/-- The stored row `115` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row115 :
    slotLookup (224 * 601) 0 8 oddLam1 115 = oddAngRow 224 1 115 := by
  cega

/-- The stored row `116` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row116 :
    slotLookup (224 * 601) 0 8 oddLam1 116 = oddAngRow 224 1 116 := by
  cega

/-- The stored row `117` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row117 :
    slotLookup (224 * 601) 0 8 oddLam1 117 = oddAngRow 224 1 117 := by
  cega

/-- The stored row `118` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row118 :
    slotLookup (224 * 601) 0 8 oddLam1 118 = oddAngRow 224 1 118 := by
  cega

/-- The stored row `119` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row119 :
    slotLookup (224 * 601) 0 8 oddLam1 119 = oddAngRow 224 1 119 := by
  cega

/-- The stored row `120` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row120 :
    slotLookup (224 * 601) 0 8 oddLam1 120 = oddAngRow 224 1 120 := by
  cega

/-- The stored row `121` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row121 :
    slotLookup (224 * 601) 0 8 oddLam1 121 = oddAngRow 224 1 121 := by
  cega

/-- The stored row `122` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row122 :
    slotLookup (224 * 601) 0 8 oddLam1 122 = oddAngRow 224 1 122 := by
  cega

/-- The stored row `123` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row123 :
    slotLookup (224 * 601) 0 8 oddLam1 123 = oddAngRow 224 1 123 := by
  cega

/-- The stored row `124` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row124 :
    slotLookup (224 * 601) 0 8 oddLam1 124 = oddAngRow 224 1 124 := by
  cega

/-- The stored row `125` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row125 :
    slotLookup (224 * 601) 0 8 oddLam1 125 = oddAngRow 224 1 125 := by
  cega

/-- The stored row `126` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row126 :
    slotLookup (224 * 601) 0 8 oddLam1 126 = oddAngRow 224 1 126 := by
  cega

/-- The stored row `127` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row127 :
    slotLookup (224 * 601) 0 8 oddLam1 127 = oddAngRow 224 1 127 := by
  cega

/-- The stored row `128` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row128 :
    slotLookup (224 * 601) 0 8 oddLam1 128 = oddAngRow 224 1 128 := by
  cega

/-- The stored row `129` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row129 :
    slotLookup (224 * 601) 0 8 oddLam1 129 = oddAngRow 224 1 129 := by
  cega

/-- The stored row `130` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row130 :
    slotLookup (224 * 601) 0 8 oddLam1 130 = oddAngRow 224 1 130 := by
  cega

/-- The stored row `131` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row131 :
    slotLookup (224 * 601) 0 8 oddLam1 131 = oddAngRow 224 1 131 := by
  cega

/-- The stored row `132` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row132 :
    slotLookup (224 * 601) 0 8 oddLam1 132 = oddAngRow 224 1 132 := by
  cega

/-- The stored row `133` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row133 :
    slotLookup (224 * 601) 0 8 oddLam1 133 = oddAngRow 224 1 133 := by
  cega

/-- The stored row `134` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row134 :
    slotLookup (224 * 601) 0 8 oddLam1 134 = oddAngRow 224 1 134 := by
  cega

/-- The stored row `135` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row135 :
    slotLookup (224 * 601) 0 8 oddLam1 135 = oddAngRow 224 1 135 := by
  cega

/-- The stored row `136` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row136 :
    slotLookup (224 * 601) 0 8 oddLam1 136 = oddAngRow 224 1 136 := by
  cega

/-- The stored row `137` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row137 :
    slotLookup (224 * 601) 0 8 oddLam1 137 = oddAngRow 224 1 137 := by
  cega

/-- The stored row `138` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row138 :
    slotLookup (224 * 601) 0 8 oddLam1 138 = oddAngRow 224 1 138 := by
  cega

/-- The stored row `139` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row139 :
    slotLookup (224 * 601) 0 8 oddLam1 139 = oddAngRow 224 1 139 := by
  cega

/-- The stored row `140` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row140 :
    slotLookup (224 * 601) 0 8 oddLam1 140 = oddAngRow 224 1 140 := by
  cega

/-- The stored row `141` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row141 :
    slotLookup (224 * 601) 0 8 oddLam1 141 = oddAngRow 224 1 141 := by
  cega

/-- The stored row `142` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row142 :
    slotLookup (224 * 601) 0 8 oddLam1 142 = oddAngRow 224 1 142 := by
  cega

/-- The stored row `143` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row143 :
    slotLookup (224 * 601) 0 8 oddLam1 143 = oddAngRow 224 1 143 := by
  cega

/-- The stored row `144` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row144 :
    slotLookup (224 * 601) 0 8 oddLam1 144 = oddAngRow 224 1 144 := by
  cega

/-- The stored row `145` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row145 :
    slotLookup (224 * 601) 0 8 oddLam1 145 = oddAngRow 224 1 145 := by
  cega

/-- The stored row `146` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row146 :
    slotLookup (224 * 601) 0 8 oddLam1 146 = oddAngRow 224 1 146 := by
  cega

/-- The stored row `147` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row147 :
    slotLookup (224 * 601) 0 8 oddLam1 147 = oddAngRow 224 1 147 := by
  cega

/-- The stored row `148` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row148 :
    slotLookup (224 * 601) 0 8 oddLam1 148 = oddAngRow 224 1 148 := by
  cega

/-- The stored row `149` of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row149 :
    slotLookup (224 * 601) 0 8 oddLam1 149 = oddAngRow 224 1 149 := by
  cega

/-- The stored rows `100` to `149` of the family `1` of the odd fields are the rows of the
program. -/
theorem oddLam1_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam1 l = oddAngRow 224 1 l := by
  interval_cases l
  exacts [oddLam1_row100, oddLam1_row101, oddLam1_row102, oddLam1_row103, oddLam1_row104,
    oddLam1_row105, oddLam1_row106, oddLam1_row107, oddLam1_row108, oddLam1_row109,
    oddLam1_row110, oddLam1_row111, oddLam1_row112, oddLam1_row113, oddLam1_row114,
    oddLam1_row115, oddLam1_row116, oddLam1_row117, oddLam1_row118, oddLam1_row119,
    oddLam1_row120, oddLam1_row121, oddLam1_row122, oddLam1_row123, oddLam1_row124,
    oddLam1_row125, oddLam1_row126, oddLam1_row127, oddLam1_row128, oddLam1_row129,
    oddLam1_row130, oddLam1_row131, oddLam1_row132, oddLam1_row133, oddLam1_row134,
    oddLam1_row135, oddLam1_row136, oddLam1_row137, oddLam1_row138, oddLam1_row139,
    oddLam1_row140, oddLam1_row141, oddLam1_row142, oddLam1_row143, oddLam1_row144,
    oddLam1_row145, oddLam1_row146, oddLam1_row147, oddLam1_row148, oddLam1_row149]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
