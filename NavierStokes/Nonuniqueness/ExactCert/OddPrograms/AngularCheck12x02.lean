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
# The stored angular rows `100` to `149` of the family `12` of the odd fields

## Motivation

The literal `oddLam12` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `100` to `149` the rows `oddAngRow 224 12 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam12_row100` to `oddLam12_row149` (one example each): one stored row is the row of the
  program.
* `oddLam12_rows02`: the same for every row `l` with `100 ≤ l < 150`.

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

/-- The stored row `100` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row100 :
    slotLookup (224 * 601) 0 8 oddLam12 100 = oddAngRow 224 12 100 := by
  cega

/-- The stored row `101` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row101 :
    slotLookup (224 * 601) 0 8 oddLam12 101 = oddAngRow 224 12 101 := by
  cega

/-- The stored row `102` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row102 :
    slotLookup (224 * 601) 0 8 oddLam12 102 = oddAngRow 224 12 102 := by
  cega

/-- The stored row `103` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row103 :
    slotLookup (224 * 601) 0 8 oddLam12 103 = oddAngRow 224 12 103 := by
  cega

/-- The stored row `104` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row104 :
    slotLookup (224 * 601) 0 8 oddLam12 104 = oddAngRow 224 12 104 := by
  cega

/-- The stored row `105` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row105 :
    slotLookup (224 * 601) 0 8 oddLam12 105 = oddAngRow 224 12 105 := by
  cega

/-- The stored row `106` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row106 :
    slotLookup (224 * 601) 0 8 oddLam12 106 = oddAngRow 224 12 106 := by
  cega

/-- The stored row `107` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row107 :
    slotLookup (224 * 601) 0 8 oddLam12 107 = oddAngRow 224 12 107 := by
  cega

/-- The stored row `108` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row108 :
    slotLookup (224 * 601) 0 8 oddLam12 108 = oddAngRow 224 12 108 := by
  cega

/-- The stored row `109` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row109 :
    slotLookup (224 * 601) 0 8 oddLam12 109 = oddAngRow 224 12 109 := by
  cega

/-- The stored row `110` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row110 :
    slotLookup (224 * 601) 0 8 oddLam12 110 = oddAngRow 224 12 110 := by
  cega

/-- The stored row `111` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row111 :
    slotLookup (224 * 601) 0 8 oddLam12 111 = oddAngRow 224 12 111 := by
  cega

/-- The stored row `112` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row112 :
    slotLookup (224 * 601) 0 8 oddLam12 112 = oddAngRow 224 12 112 := by
  cega

/-- The stored row `113` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row113 :
    slotLookup (224 * 601) 0 8 oddLam12 113 = oddAngRow 224 12 113 := by
  cega

/-- The stored row `114` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row114 :
    slotLookup (224 * 601) 0 8 oddLam12 114 = oddAngRow 224 12 114 := by
  cega

/-- The stored row `115` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row115 :
    slotLookup (224 * 601) 0 8 oddLam12 115 = oddAngRow 224 12 115 := by
  cega

/-- The stored row `116` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row116 :
    slotLookup (224 * 601) 0 8 oddLam12 116 = oddAngRow 224 12 116 := by
  cega

/-- The stored row `117` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row117 :
    slotLookup (224 * 601) 0 8 oddLam12 117 = oddAngRow 224 12 117 := by
  cega

/-- The stored row `118` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row118 :
    slotLookup (224 * 601) 0 8 oddLam12 118 = oddAngRow 224 12 118 := by
  cega

/-- The stored row `119` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row119 :
    slotLookup (224 * 601) 0 8 oddLam12 119 = oddAngRow 224 12 119 := by
  cega

/-- The stored row `120` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row120 :
    slotLookup (224 * 601) 0 8 oddLam12 120 = oddAngRow 224 12 120 := by
  cega

/-- The stored row `121` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row121 :
    slotLookup (224 * 601) 0 8 oddLam12 121 = oddAngRow 224 12 121 := by
  cega

/-- The stored row `122` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row122 :
    slotLookup (224 * 601) 0 8 oddLam12 122 = oddAngRow 224 12 122 := by
  cega

/-- The stored row `123` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row123 :
    slotLookup (224 * 601) 0 8 oddLam12 123 = oddAngRow 224 12 123 := by
  cega

/-- The stored row `124` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row124 :
    slotLookup (224 * 601) 0 8 oddLam12 124 = oddAngRow 224 12 124 := by
  cega

/-- The stored row `125` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row125 :
    slotLookup (224 * 601) 0 8 oddLam12 125 = oddAngRow 224 12 125 := by
  cega

/-- The stored row `126` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row126 :
    slotLookup (224 * 601) 0 8 oddLam12 126 = oddAngRow 224 12 126 := by
  cega

/-- The stored row `127` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row127 :
    slotLookup (224 * 601) 0 8 oddLam12 127 = oddAngRow 224 12 127 := by
  cega

/-- The stored row `128` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row128 :
    slotLookup (224 * 601) 0 8 oddLam12 128 = oddAngRow 224 12 128 := by
  cega

/-- The stored row `129` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row129 :
    slotLookup (224 * 601) 0 8 oddLam12 129 = oddAngRow 224 12 129 := by
  cega

/-- The stored row `130` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row130 :
    slotLookup (224 * 601) 0 8 oddLam12 130 = oddAngRow 224 12 130 := by
  cega

/-- The stored row `131` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row131 :
    slotLookup (224 * 601) 0 8 oddLam12 131 = oddAngRow 224 12 131 := by
  cega

/-- The stored row `132` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row132 :
    slotLookup (224 * 601) 0 8 oddLam12 132 = oddAngRow 224 12 132 := by
  cega

/-- The stored row `133` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row133 :
    slotLookup (224 * 601) 0 8 oddLam12 133 = oddAngRow 224 12 133 := by
  cega

/-- The stored row `134` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row134 :
    slotLookup (224 * 601) 0 8 oddLam12 134 = oddAngRow 224 12 134 := by
  cega

/-- The stored row `135` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row135 :
    slotLookup (224 * 601) 0 8 oddLam12 135 = oddAngRow 224 12 135 := by
  cega

/-- The stored row `136` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row136 :
    slotLookup (224 * 601) 0 8 oddLam12 136 = oddAngRow 224 12 136 := by
  cega

/-- The stored row `137` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row137 :
    slotLookup (224 * 601) 0 8 oddLam12 137 = oddAngRow 224 12 137 := by
  cega

/-- The stored row `138` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row138 :
    slotLookup (224 * 601) 0 8 oddLam12 138 = oddAngRow 224 12 138 := by
  cega

/-- The stored row `139` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row139 :
    slotLookup (224 * 601) 0 8 oddLam12 139 = oddAngRow 224 12 139 := by
  cega

/-- The stored row `140` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row140 :
    slotLookup (224 * 601) 0 8 oddLam12 140 = oddAngRow 224 12 140 := by
  cega

/-- The stored row `141` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row141 :
    slotLookup (224 * 601) 0 8 oddLam12 141 = oddAngRow 224 12 141 := by
  cega

/-- The stored row `142` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row142 :
    slotLookup (224 * 601) 0 8 oddLam12 142 = oddAngRow 224 12 142 := by
  cega

/-- The stored row `143` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row143 :
    slotLookup (224 * 601) 0 8 oddLam12 143 = oddAngRow 224 12 143 := by
  cega

/-- The stored row `144` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row144 :
    slotLookup (224 * 601) 0 8 oddLam12 144 = oddAngRow 224 12 144 := by
  cega

/-- The stored row `145` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row145 :
    slotLookup (224 * 601) 0 8 oddLam12 145 = oddAngRow 224 12 145 := by
  cega

/-- The stored row `146` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row146 :
    slotLookup (224 * 601) 0 8 oddLam12 146 = oddAngRow 224 12 146 := by
  cega

/-- The stored row `147` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row147 :
    slotLookup (224 * 601) 0 8 oddLam12 147 = oddAngRow 224 12 147 := by
  cega

/-- The stored row `148` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row148 :
    slotLookup (224 * 601) 0 8 oddLam12 148 = oddAngRow 224 12 148 := by
  cega

/-- The stored row `149` of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row149 :
    slotLookup (224 * 601) 0 8 oddLam12 149 = oddAngRow 224 12 149 := by
  cega

/-- The stored rows `100` to `149` of the family `12` of the odd fields are the rows of the
program. -/
theorem oddLam12_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam12 l = oddAngRow 224 12 l := by
  interval_cases l
  exacts [oddLam12_row100, oddLam12_row101, oddLam12_row102, oddLam12_row103, oddLam12_row104,
    oddLam12_row105, oddLam12_row106, oddLam12_row107, oddLam12_row108, oddLam12_row109,
    oddLam12_row110, oddLam12_row111, oddLam12_row112, oddLam12_row113, oddLam12_row114,
    oddLam12_row115, oddLam12_row116, oddLam12_row117, oddLam12_row118, oddLam12_row119,
    oddLam12_row120, oddLam12_row121, oddLam12_row122, oddLam12_row123, oddLam12_row124,
    oddLam12_row125, oddLam12_row126, oddLam12_row127, oddLam12_row128, oddLam12_row129,
    oddLam12_row130, oddLam12_row131, oddLam12_row132, oddLam12_row133, oddLam12_row134,
    oddLam12_row135, oddLam12_row136, oddLam12_row137, oddLam12_row138, oddLam12_row139,
    oddLam12_row140, oddLam12_row141, oddLam12_row142, oddLam12_row143, oddLam12_row144,
    oddLam12_row145, oddLam12_row146, oddLam12_row147, oddLam12_row148, oddLam12_row149]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
