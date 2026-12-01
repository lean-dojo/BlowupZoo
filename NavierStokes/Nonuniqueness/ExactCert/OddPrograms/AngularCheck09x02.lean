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
# The stored angular rows `100` to `149` of the family `9` of the odd fields

## Motivation

The literal `oddLam9` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `100` to `149` the rows `oddAngRow 224 9 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam9_row100` to `oddLam9_row149` (one example each): one stored row is the row of the
  program.
* `oddLam9_rows02`: the same for every row `l` with `100 ≤ l < 150`.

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

/-- The stored row `100` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row100 :
    slotLookup (224 * 601) 0 8 oddLam9 100 = oddAngRow 224 9 100 := by
  cega

/-- The stored row `101` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row101 :
    slotLookup (224 * 601) 0 8 oddLam9 101 = oddAngRow 224 9 101 := by
  cega

/-- The stored row `102` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row102 :
    slotLookup (224 * 601) 0 8 oddLam9 102 = oddAngRow 224 9 102 := by
  cega

/-- The stored row `103` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row103 :
    slotLookup (224 * 601) 0 8 oddLam9 103 = oddAngRow 224 9 103 := by
  cega

/-- The stored row `104` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row104 :
    slotLookup (224 * 601) 0 8 oddLam9 104 = oddAngRow 224 9 104 := by
  cega

/-- The stored row `105` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row105 :
    slotLookup (224 * 601) 0 8 oddLam9 105 = oddAngRow 224 9 105 := by
  cega

/-- The stored row `106` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row106 :
    slotLookup (224 * 601) 0 8 oddLam9 106 = oddAngRow 224 9 106 := by
  cega

/-- The stored row `107` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row107 :
    slotLookup (224 * 601) 0 8 oddLam9 107 = oddAngRow 224 9 107 := by
  cega

/-- The stored row `108` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row108 :
    slotLookup (224 * 601) 0 8 oddLam9 108 = oddAngRow 224 9 108 := by
  cega

/-- The stored row `109` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row109 :
    slotLookup (224 * 601) 0 8 oddLam9 109 = oddAngRow 224 9 109 := by
  cega

/-- The stored row `110` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row110 :
    slotLookup (224 * 601) 0 8 oddLam9 110 = oddAngRow 224 9 110 := by
  cega

/-- The stored row `111` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row111 :
    slotLookup (224 * 601) 0 8 oddLam9 111 = oddAngRow 224 9 111 := by
  cega

/-- The stored row `112` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row112 :
    slotLookup (224 * 601) 0 8 oddLam9 112 = oddAngRow 224 9 112 := by
  cega

/-- The stored row `113` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row113 :
    slotLookup (224 * 601) 0 8 oddLam9 113 = oddAngRow 224 9 113 := by
  cega

/-- The stored row `114` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row114 :
    slotLookup (224 * 601) 0 8 oddLam9 114 = oddAngRow 224 9 114 := by
  cega

/-- The stored row `115` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row115 :
    slotLookup (224 * 601) 0 8 oddLam9 115 = oddAngRow 224 9 115 := by
  cega

/-- The stored row `116` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row116 :
    slotLookup (224 * 601) 0 8 oddLam9 116 = oddAngRow 224 9 116 := by
  cega

/-- The stored row `117` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row117 :
    slotLookup (224 * 601) 0 8 oddLam9 117 = oddAngRow 224 9 117 := by
  cega

/-- The stored row `118` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row118 :
    slotLookup (224 * 601) 0 8 oddLam9 118 = oddAngRow 224 9 118 := by
  cega

/-- The stored row `119` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row119 :
    slotLookup (224 * 601) 0 8 oddLam9 119 = oddAngRow 224 9 119 := by
  cega

/-- The stored row `120` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row120 :
    slotLookup (224 * 601) 0 8 oddLam9 120 = oddAngRow 224 9 120 := by
  cega

/-- The stored row `121` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row121 :
    slotLookup (224 * 601) 0 8 oddLam9 121 = oddAngRow 224 9 121 := by
  cega

/-- The stored row `122` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row122 :
    slotLookup (224 * 601) 0 8 oddLam9 122 = oddAngRow 224 9 122 := by
  cega

/-- The stored row `123` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row123 :
    slotLookup (224 * 601) 0 8 oddLam9 123 = oddAngRow 224 9 123 := by
  cega

/-- The stored row `124` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row124 :
    slotLookup (224 * 601) 0 8 oddLam9 124 = oddAngRow 224 9 124 := by
  cega

/-- The stored row `125` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row125 :
    slotLookup (224 * 601) 0 8 oddLam9 125 = oddAngRow 224 9 125 := by
  cega

/-- The stored row `126` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row126 :
    slotLookup (224 * 601) 0 8 oddLam9 126 = oddAngRow 224 9 126 := by
  cega

/-- The stored row `127` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row127 :
    slotLookup (224 * 601) 0 8 oddLam9 127 = oddAngRow 224 9 127 := by
  cega

/-- The stored row `128` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row128 :
    slotLookup (224 * 601) 0 8 oddLam9 128 = oddAngRow 224 9 128 := by
  cega

/-- The stored row `129` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row129 :
    slotLookup (224 * 601) 0 8 oddLam9 129 = oddAngRow 224 9 129 := by
  cega

/-- The stored row `130` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row130 :
    slotLookup (224 * 601) 0 8 oddLam9 130 = oddAngRow 224 9 130 := by
  cega

/-- The stored row `131` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row131 :
    slotLookup (224 * 601) 0 8 oddLam9 131 = oddAngRow 224 9 131 := by
  cega

/-- The stored row `132` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row132 :
    slotLookup (224 * 601) 0 8 oddLam9 132 = oddAngRow 224 9 132 := by
  cega

/-- The stored row `133` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row133 :
    slotLookup (224 * 601) 0 8 oddLam9 133 = oddAngRow 224 9 133 := by
  cega

/-- The stored row `134` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row134 :
    slotLookup (224 * 601) 0 8 oddLam9 134 = oddAngRow 224 9 134 := by
  cega

/-- The stored row `135` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row135 :
    slotLookup (224 * 601) 0 8 oddLam9 135 = oddAngRow 224 9 135 := by
  cega

/-- The stored row `136` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row136 :
    slotLookup (224 * 601) 0 8 oddLam9 136 = oddAngRow 224 9 136 := by
  cega

/-- The stored row `137` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row137 :
    slotLookup (224 * 601) 0 8 oddLam9 137 = oddAngRow 224 9 137 := by
  cega

/-- The stored row `138` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row138 :
    slotLookup (224 * 601) 0 8 oddLam9 138 = oddAngRow 224 9 138 := by
  cega

/-- The stored row `139` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row139 :
    slotLookup (224 * 601) 0 8 oddLam9 139 = oddAngRow 224 9 139 := by
  cega

/-- The stored row `140` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row140 :
    slotLookup (224 * 601) 0 8 oddLam9 140 = oddAngRow 224 9 140 := by
  cega

/-- The stored row `141` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row141 :
    slotLookup (224 * 601) 0 8 oddLam9 141 = oddAngRow 224 9 141 := by
  cega

/-- The stored row `142` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row142 :
    slotLookup (224 * 601) 0 8 oddLam9 142 = oddAngRow 224 9 142 := by
  cega

/-- The stored row `143` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row143 :
    slotLookup (224 * 601) 0 8 oddLam9 143 = oddAngRow 224 9 143 := by
  cega

/-- The stored row `144` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row144 :
    slotLookup (224 * 601) 0 8 oddLam9 144 = oddAngRow 224 9 144 := by
  cega

/-- The stored row `145` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row145 :
    slotLookup (224 * 601) 0 8 oddLam9 145 = oddAngRow 224 9 145 := by
  cega

/-- The stored row `146` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row146 :
    slotLookup (224 * 601) 0 8 oddLam9 146 = oddAngRow 224 9 146 := by
  cega

/-- The stored row `147` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row147 :
    slotLookup (224 * 601) 0 8 oddLam9 147 = oddAngRow 224 9 147 := by
  cega

/-- The stored row `148` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row148 :
    slotLookup (224 * 601) 0 8 oddLam9 148 = oddAngRow 224 9 148 := by
  cega

/-- The stored row `149` of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row149 :
    slotLookup (224 * 601) 0 8 oddLam9 149 = oddAngRow 224 9 149 := by
  cega

/-- The stored rows `100` to `149` of the family `9` of the odd fields are the rows of the
program. -/
theorem oddLam9_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam9 l = oddAngRow 224 9 l := by
  interval_cases l
  exacts [oddLam9_row100, oddLam9_row101, oddLam9_row102, oddLam9_row103, oddLam9_row104,
    oddLam9_row105, oddLam9_row106, oddLam9_row107, oddLam9_row108, oddLam9_row109,
    oddLam9_row110, oddLam9_row111, oddLam9_row112, oddLam9_row113, oddLam9_row114,
    oddLam9_row115, oddLam9_row116, oddLam9_row117, oddLam9_row118, oddLam9_row119,
    oddLam9_row120, oddLam9_row121, oddLam9_row122, oddLam9_row123, oddLam9_row124,
    oddLam9_row125, oddLam9_row126, oddLam9_row127, oddLam9_row128, oddLam9_row129,
    oddLam9_row130, oddLam9_row131, oddLam9_row132, oddLam9_row133, oddLam9_row134,
    oddLam9_row135, oddLam9_row136, oddLam9_row137, oddLam9_row138, oddLam9_row139,
    oddLam9_row140, oddLam9_row141, oddLam9_row142, oddLam9_row143, oddLam9_row144,
    oddLam9_row145, oddLam9_row146, oddLam9_row147, oddLam9_row148, oddLam9_row149]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
