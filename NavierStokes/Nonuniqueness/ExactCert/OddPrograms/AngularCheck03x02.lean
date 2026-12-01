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
# The stored angular rows `100` to `149` of the family `3` of the odd fields

## Motivation

The literal `oddLam3` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `100` to `149` the rows `oddAngRow 224 3 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam3_row100` to `oddLam3_row149` (one example each): one stored row is the row of the
  program.
* `oddLam3_rows02`: the same for every row `l` with `100 ≤ l < 150`.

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

/-- The stored row `100` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row100 :
    slotLookup (224 * 601) 0 8 oddLam3 100 = oddAngRow 224 3 100 := by
  cega

/-- The stored row `101` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row101 :
    slotLookup (224 * 601) 0 8 oddLam3 101 = oddAngRow 224 3 101 := by
  cega

/-- The stored row `102` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row102 :
    slotLookup (224 * 601) 0 8 oddLam3 102 = oddAngRow 224 3 102 := by
  cega

/-- The stored row `103` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row103 :
    slotLookup (224 * 601) 0 8 oddLam3 103 = oddAngRow 224 3 103 := by
  cega

/-- The stored row `104` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row104 :
    slotLookup (224 * 601) 0 8 oddLam3 104 = oddAngRow 224 3 104 := by
  cega

/-- The stored row `105` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row105 :
    slotLookup (224 * 601) 0 8 oddLam3 105 = oddAngRow 224 3 105 := by
  cega

/-- The stored row `106` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row106 :
    slotLookup (224 * 601) 0 8 oddLam3 106 = oddAngRow 224 3 106 := by
  cega

/-- The stored row `107` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row107 :
    slotLookup (224 * 601) 0 8 oddLam3 107 = oddAngRow 224 3 107 := by
  cega

/-- The stored row `108` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row108 :
    slotLookup (224 * 601) 0 8 oddLam3 108 = oddAngRow 224 3 108 := by
  cega

/-- The stored row `109` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row109 :
    slotLookup (224 * 601) 0 8 oddLam3 109 = oddAngRow 224 3 109 := by
  cega

/-- The stored row `110` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row110 :
    slotLookup (224 * 601) 0 8 oddLam3 110 = oddAngRow 224 3 110 := by
  cega

/-- The stored row `111` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row111 :
    slotLookup (224 * 601) 0 8 oddLam3 111 = oddAngRow 224 3 111 := by
  cega

/-- The stored row `112` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row112 :
    slotLookup (224 * 601) 0 8 oddLam3 112 = oddAngRow 224 3 112 := by
  cega

/-- The stored row `113` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row113 :
    slotLookup (224 * 601) 0 8 oddLam3 113 = oddAngRow 224 3 113 := by
  cega

/-- The stored row `114` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row114 :
    slotLookup (224 * 601) 0 8 oddLam3 114 = oddAngRow 224 3 114 := by
  cega

/-- The stored row `115` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row115 :
    slotLookup (224 * 601) 0 8 oddLam3 115 = oddAngRow 224 3 115 := by
  cega

/-- The stored row `116` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row116 :
    slotLookup (224 * 601) 0 8 oddLam3 116 = oddAngRow 224 3 116 := by
  cega

/-- The stored row `117` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row117 :
    slotLookup (224 * 601) 0 8 oddLam3 117 = oddAngRow 224 3 117 := by
  cega

/-- The stored row `118` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row118 :
    slotLookup (224 * 601) 0 8 oddLam3 118 = oddAngRow 224 3 118 := by
  cega

/-- The stored row `119` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row119 :
    slotLookup (224 * 601) 0 8 oddLam3 119 = oddAngRow 224 3 119 := by
  cega

/-- The stored row `120` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row120 :
    slotLookup (224 * 601) 0 8 oddLam3 120 = oddAngRow 224 3 120 := by
  cega

/-- The stored row `121` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row121 :
    slotLookup (224 * 601) 0 8 oddLam3 121 = oddAngRow 224 3 121 := by
  cega

/-- The stored row `122` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row122 :
    slotLookup (224 * 601) 0 8 oddLam3 122 = oddAngRow 224 3 122 := by
  cega

/-- The stored row `123` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row123 :
    slotLookup (224 * 601) 0 8 oddLam3 123 = oddAngRow 224 3 123 := by
  cega

/-- The stored row `124` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row124 :
    slotLookup (224 * 601) 0 8 oddLam3 124 = oddAngRow 224 3 124 := by
  cega

/-- The stored row `125` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row125 :
    slotLookup (224 * 601) 0 8 oddLam3 125 = oddAngRow 224 3 125 := by
  cega

/-- The stored row `126` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row126 :
    slotLookup (224 * 601) 0 8 oddLam3 126 = oddAngRow 224 3 126 := by
  cega

/-- The stored row `127` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row127 :
    slotLookup (224 * 601) 0 8 oddLam3 127 = oddAngRow 224 3 127 := by
  cega

/-- The stored row `128` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row128 :
    slotLookup (224 * 601) 0 8 oddLam3 128 = oddAngRow 224 3 128 := by
  cega

/-- The stored row `129` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row129 :
    slotLookup (224 * 601) 0 8 oddLam3 129 = oddAngRow 224 3 129 := by
  cega

/-- The stored row `130` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row130 :
    slotLookup (224 * 601) 0 8 oddLam3 130 = oddAngRow 224 3 130 := by
  cega

/-- The stored row `131` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row131 :
    slotLookup (224 * 601) 0 8 oddLam3 131 = oddAngRow 224 3 131 := by
  cega

/-- The stored row `132` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row132 :
    slotLookup (224 * 601) 0 8 oddLam3 132 = oddAngRow 224 3 132 := by
  cega

/-- The stored row `133` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row133 :
    slotLookup (224 * 601) 0 8 oddLam3 133 = oddAngRow 224 3 133 := by
  cega

/-- The stored row `134` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row134 :
    slotLookup (224 * 601) 0 8 oddLam3 134 = oddAngRow 224 3 134 := by
  cega

/-- The stored row `135` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row135 :
    slotLookup (224 * 601) 0 8 oddLam3 135 = oddAngRow 224 3 135 := by
  cega

/-- The stored row `136` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row136 :
    slotLookup (224 * 601) 0 8 oddLam3 136 = oddAngRow 224 3 136 := by
  cega

/-- The stored row `137` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row137 :
    slotLookup (224 * 601) 0 8 oddLam3 137 = oddAngRow 224 3 137 := by
  cega

/-- The stored row `138` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row138 :
    slotLookup (224 * 601) 0 8 oddLam3 138 = oddAngRow 224 3 138 := by
  cega

/-- The stored row `139` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row139 :
    slotLookup (224 * 601) 0 8 oddLam3 139 = oddAngRow 224 3 139 := by
  cega

/-- The stored row `140` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row140 :
    slotLookup (224 * 601) 0 8 oddLam3 140 = oddAngRow 224 3 140 := by
  cega

/-- The stored row `141` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row141 :
    slotLookup (224 * 601) 0 8 oddLam3 141 = oddAngRow 224 3 141 := by
  cega

/-- The stored row `142` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row142 :
    slotLookup (224 * 601) 0 8 oddLam3 142 = oddAngRow 224 3 142 := by
  cega

/-- The stored row `143` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row143 :
    slotLookup (224 * 601) 0 8 oddLam3 143 = oddAngRow 224 3 143 := by
  cega

/-- The stored row `144` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row144 :
    slotLookup (224 * 601) 0 8 oddLam3 144 = oddAngRow 224 3 144 := by
  cega

/-- The stored row `145` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row145 :
    slotLookup (224 * 601) 0 8 oddLam3 145 = oddAngRow 224 3 145 := by
  cega

/-- The stored row `146` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row146 :
    slotLookup (224 * 601) 0 8 oddLam3 146 = oddAngRow 224 3 146 := by
  cega

/-- The stored row `147` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row147 :
    slotLookup (224 * 601) 0 8 oddLam3 147 = oddAngRow 224 3 147 := by
  cega

/-- The stored row `148` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row148 :
    slotLookup (224 * 601) 0 8 oddLam3 148 = oddAngRow 224 3 148 := by
  cega

/-- The stored row `149` of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row149 :
    slotLookup (224 * 601) 0 8 oddLam3 149 = oddAngRow 224 3 149 := by
  cega

/-- The stored rows `100` to `149` of the family `3` of the odd fields are the rows of the
program. -/
theorem oddLam3_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam3 l = oddAngRow 224 3 l := by
  interval_cases l
  exacts [oddLam3_row100, oddLam3_row101, oddLam3_row102, oddLam3_row103, oddLam3_row104,
    oddLam3_row105, oddLam3_row106, oddLam3_row107, oddLam3_row108, oddLam3_row109,
    oddLam3_row110, oddLam3_row111, oddLam3_row112, oddLam3_row113, oddLam3_row114,
    oddLam3_row115, oddLam3_row116, oddLam3_row117, oddLam3_row118, oddLam3_row119,
    oddLam3_row120, oddLam3_row121, oddLam3_row122, oddLam3_row123, oddLam3_row124,
    oddLam3_row125, oddLam3_row126, oddLam3_row127, oddLam3_row128, oddLam3_row129,
    oddLam3_row130, oddLam3_row131, oddLam3_row132, oddLam3_row133, oddLam3_row134,
    oddLam3_row135, oddLam3_row136, oddLam3_row137, oddLam3_row138, oddLam3_row139,
    oddLam3_row140, oddLam3_row141, oddLam3_row142, oddLam3_row143, oddLam3_row144,
    oddLam3_row145, oddLam3_row146, oddLam3_row147, oddLam3_row148, oddLam3_row149]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
