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
# The stored angular rows `100` to `149` of the family `0` of the odd fields

## Motivation

The literal `oddLam0` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `100` to `149` the rows `oddAngRow 224 0 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam0_row100` to `oddLam0_row149` (one example each): one stored row is the row of the
  program.
* `oddLam0_rows02`: the same for every row `l` with `100 ≤ l < 150`.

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

/-- The stored row `100` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row100 :
    slotLookup (224 * 601) 0 8 oddLam0 100 = oddAngRow 224 0 100 := by
  cega

/-- The stored row `101` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row101 :
    slotLookup (224 * 601) 0 8 oddLam0 101 = oddAngRow 224 0 101 := by
  cega

/-- The stored row `102` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row102 :
    slotLookup (224 * 601) 0 8 oddLam0 102 = oddAngRow 224 0 102 := by
  cega

/-- The stored row `103` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row103 :
    slotLookup (224 * 601) 0 8 oddLam0 103 = oddAngRow 224 0 103 := by
  cega

/-- The stored row `104` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row104 :
    slotLookup (224 * 601) 0 8 oddLam0 104 = oddAngRow 224 0 104 := by
  cega

/-- The stored row `105` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row105 :
    slotLookup (224 * 601) 0 8 oddLam0 105 = oddAngRow 224 0 105 := by
  cega

/-- The stored row `106` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row106 :
    slotLookup (224 * 601) 0 8 oddLam0 106 = oddAngRow 224 0 106 := by
  cega

/-- The stored row `107` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row107 :
    slotLookup (224 * 601) 0 8 oddLam0 107 = oddAngRow 224 0 107 := by
  cega

/-- The stored row `108` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row108 :
    slotLookup (224 * 601) 0 8 oddLam0 108 = oddAngRow 224 0 108 := by
  cega

/-- The stored row `109` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row109 :
    slotLookup (224 * 601) 0 8 oddLam0 109 = oddAngRow 224 0 109 := by
  cega

/-- The stored row `110` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row110 :
    slotLookup (224 * 601) 0 8 oddLam0 110 = oddAngRow 224 0 110 := by
  cega

/-- The stored row `111` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row111 :
    slotLookup (224 * 601) 0 8 oddLam0 111 = oddAngRow 224 0 111 := by
  cega

/-- The stored row `112` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row112 :
    slotLookup (224 * 601) 0 8 oddLam0 112 = oddAngRow 224 0 112 := by
  cega

/-- The stored row `113` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row113 :
    slotLookup (224 * 601) 0 8 oddLam0 113 = oddAngRow 224 0 113 := by
  cega

/-- The stored row `114` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row114 :
    slotLookup (224 * 601) 0 8 oddLam0 114 = oddAngRow 224 0 114 := by
  cega

/-- The stored row `115` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row115 :
    slotLookup (224 * 601) 0 8 oddLam0 115 = oddAngRow 224 0 115 := by
  cega

/-- The stored row `116` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row116 :
    slotLookup (224 * 601) 0 8 oddLam0 116 = oddAngRow 224 0 116 := by
  cega

/-- The stored row `117` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row117 :
    slotLookup (224 * 601) 0 8 oddLam0 117 = oddAngRow 224 0 117 := by
  cega

/-- The stored row `118` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row118 :
    slotLookup (224 * 601) 0 8 oddLam0 118 = oddAngRow 224 0 118 := by
  cega

/-- The stored row `119` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row119 :
    slotLookup (224 * 601) 0 8 oddLam0 119 = oddAngRow 224 0 119 := by
  cega

/-- The stored row `120` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row120 :
    slotLookup (224 * 601) 0 8 oddLam0 120 = oddAngRow 224 0 120 := by
  cega

/-- The stored row `121` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row121 :
    slotLookup (224 * 601) 0 8 oddLam0 121 = oddAngRow 224 0 121 := by
  cega

/-- The stored row `122` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row122 :
    slotLookup (224 * 601) 0 8 oddLam0 122 = oddAngRow 224 0 122 := by
  cega

/-- The stored row `123` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row123 :
    slotLookup (224 * 601) 0 8 oddLam0 123 = oddAngRow 224 0 123 := by
  cega

/-- The stored row `124` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row124 :
    slotLookup (224 * 601) 0 8 oddLam0 124 = oddAngRow 224 0 124 := by
  cega

/-- The stored row `125` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row125 :
    slotLookup (224 * 601) 0 8 oddLam0 125 = oddAngRow 224 0 125 := by
  cega

/-- The stored row `126` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row126 :
    slotLookup (224 * 601) 0 8 oddLam0 126 = oddAngRow 224 0 126 := by
  cega

/-- The stored row `127` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row127 :
    slotLookup (224 * 601) 0 8 oddLam0 127 = oddAngRow 224 0 127 := by
  cega

/-- The stored row `128` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row128 :
    slotLookup (224 * 601) 0 8 oddLam0 128 = oddAngRow 224 0 128 := by
  cega

/-- The stored row `129` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row129 :
    slotLookup (224 * 601) 0 8 oddLam0 129 = oddAngRow 224 0 129 := by
  cega

/-- The stored row `130` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row130 :
    slotLookup (224 * 601) 0 8 oddLam0 130 = oddAngRow 224 0 130 := by
  cega

/-- The stored row `131` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row131 :
    slotLookup (224 * 601) 0 8 oddLam0 131 = oddAngRow 224 0 131 := by
  cega

/-- The stored row `132` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row132 :
    slotLookup (224 * 601) 0 8 oddLam0 132 = oddAngRow 224 0 132 := by
  cega

/-- The stored row `133` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row133 :
    slotLookup (224 * 601) 0 8 oddLam0 133 = oddAngRow 224 0 133 := by
  cega

/-- The stored row `134` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row134 :
    slotLookup (224 * 601) 0 8 oddLam0 134 = oddAngRow 224 0 134 := by
  cega

/-- The stored row `135` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row135 :
    slotLookup (224 * 601) 0 8 oddLam0 135 = oddAngRow 224 0 135 := by
  cega

/-- The stored row `136` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row136 :
    slotLookup (224 * 601) 0 8 oddLam0 136 = oddAngRow 224 0 136 := by
  cega

/-- The stored row `137` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row137 :
    slotLookup (224 * 601) 0 8 oddLam0 137 = oddAngRow 224 0 137 := by
  cega

/-- The stored row `138` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row138 :
    slotLookup (224 * 601) 0 8 oddLam0 138 = oddAngRow 224 0 138 := by
  cega

/-- The stored row `139` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row139 :
    slotLookup (224 * 601) 0 8 oddLam0 139 = oddAngRow 224 0 139 := by
  cega

/-- The stored row `140` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row140 :
    slotLookup (224 * 601) 0 8 oddLam0 140 = oddAngRow 224 0 140 := by
  cega

/-- The stored row `141` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row141 :
    slotLookup (224 * 601) 0 8 oddLam0 141 = oddAngRow 224 0 141 := by
  cega

/-- The stored row `142` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row142 :
    slotLookup (224 * 601) 0 8 oddLam0 142 = oddAngRow 224 0 142 := by
  cega

/-- The stored row `143` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row143 :
    slotLookup (224 * 601) 0 8 oddLam0 143 = oddAngRow 224 0 143 := by
  cega

/-- The stored row `144` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row144 :
    slotLookup (224 * 601) 0 8 oddLam0 144 = oddAngRow 224 0 144 := by
  cega

/-- The stored row `145` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row145 :
    slotLookup (224 * 601) 0 8 oddLam0 145 = oddAngRow 224 0 145 := by
  cega

/-- The stored row `146` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row146 :
    slotLookup (224 * 601) 0 8 oddLam0 146 = oddAngRow 224 0 146 := by
  cega

/-- The stored row `147` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row147 :
    slotLookup (224 * 601) 0 8 oddLam0 147 = oddAngRow 224 0 147 := by
  cega

/-- The stored row `148` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row148 :
    slotLookup (224 * 601) 0 8 oddLam0 148 = oddAngRow 224 0 148 := by
  cega

/-- The stored row `149` of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row149 :
    slotLookup (224 * 601) 0 8 oddLam0 149 = oddAngRow 224 0 149 := by
  cega

/-- The stored rows `100` to `149` of the family `0` of the odd fields are the rows of the
program. -/
theorem oddLam0_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam0 l = oddAngRow 224 0 l := by
  interval_cases l
  exacts [oddLam0_row100, oddLam0_row101, oddLam0_row102, oddLam0_row103, oddLam0_row104,
    oddLam0_row105, oddLam0_row106, oddLam0_row107, oddLam0_row108, oddLam0_row109,
    oddLam0_row110, oddLam0_row111, oddLam0_row112, oddLam0_row113, oddLam0_row114,
    oddLam0_row115, oddLam0_row116, oddLam0_row117, oddLam0_row118, oddLam0_row119,
    oddLam0_row120, oddLam0_row121, oddLam0_row122, oddLam0_row123, oddLam0_row124,
    oddLam0_row125, oddLam0_row126, oddLam0_row127, oddLam0_row128, oddLam0_row129,
    oddLam0_row130, oddLam0_row131, oddLam0_row132, oddLam0_row133, oddLam0_row134,
    oddLam0_row135, oddLam0_row136, oddLam0_row137, oddLam0_row138, oddLam0_row139,
    oddLam0_row140, oddLam0_row141, oddLam0_row142, oddLam0_row143, oddLam0_row144,
    oddLam0_row145, oddLam0_row146, oddLam0_row147, oddLam0_row148, oddLam0_row149]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
