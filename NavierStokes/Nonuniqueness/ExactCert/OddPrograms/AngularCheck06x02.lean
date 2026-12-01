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
# The stored angular rows `100` to `149` of the family `6` of the odd fields

## Motivation

The literal `oddLam6` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `100` to `149` the rows `oddAngRow 224 6 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam6_row100` to `oddLam6_row149` (one example each): one stored row is the row of the
  program.
* `oddLam6_rows02`: the same for every row `l` with `100 ≤ l < 150`.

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

/-- The stored row `100` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row100 :
    slotLookup (224 * 601) 0 8 oddLam6 100 = oddAngRow 224 6 100 := by
  cega

/-- The stored row `101` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row101 :
    slotLookup (224 * 601) 0 8 oddLam6 101 = oddAngRow 224 6 101 := by
  cega

/-- The stored row `102` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row102 :
    slotLookup (224 * 601) 0 8 oddLam6 102 = oddAngRow 224 6 102 := by
  cega

/-- The stored row `103` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row103 :
    slotLookup (224 * 601) 0 8 oddLam6 103 = oddAngRow 224 6 103 := by
  cega

/-- The stored row `104` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row104 :
    slotLookup (224 * 601) 0 8 oddLam6 104 = oddAngRow 224 6 104 := by
  cega

/-- The stored row `105` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row105 :
    slotLookup (224 * 601) 0 8 oddLam6 105 = oddAngRow 224 6 105 := by
  cega

/-- The stored row `106` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row106 :
    slotLookup (224 * 601) 0 8 oddLam6 106 = oddAngRow 224 6 106 := by
  cega

/-- The stored row `107` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row107 :
    slotLookup (224 * 601) 0 8 oddLam6 107 = oddAngRow 224 6 107 := by
  cega

/-- The stored row `108` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row108 :
    slotLookup (224 * 601) 0 8 oddLam6 108 = oddAngRow 224 6 108 := by
  cega

/-- The stored row `109` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row109 :
    slotLookup (224 * 601) 0 8 oddLam6 109 = oddAngRow 224 6 109 := by
  cega

/-- The stored row `110` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row110 :
    slotLookup (224 * 601) 0 8 oddLam6 110 = oddAngRow 224 6 110 := by
  cega

/-- The stored row `111` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row111 :
    slotLookup (224 * 601) 0 8 oddLam6 111 = oddAngRow 224 6 111 := by
  cega

/-- The stored row `112` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row112 :
    slotLookup (224 * 601) 0 8 oddLam6 112 = oddAngRow 224 6 112 := by
  cega

/-- The stored row `113` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row113 :
    slotLookup (224 * 601) 0 8 oddLam6 113 = oddAngRow 224 6 113 := by
  cega

/-- The stored row `114` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row114 :
    slotLookup (224 * 601) 0 8 oddLam6 114 = oddAngRow 224 6 114 := by
  cega

/-- The stored row `115` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row115 :
    slotLookup (224 * 601) 0 8 oddLam6 115 = oddAngRow 224 6 115 := by
  cega

/-- The stored row `116` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row116 :
    slotLookup (224 * 601) 0 8 oddLam6 116 = oddAngRow 224 6 116 := by
  cega

/-- The stored row `117` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row117 :
    slotLookup (224 * 601) 0 8 oddLam6 117 = oddAngRow 224 6 117 := by
  cega

/-- The stored row `118` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row118 :
    slotLookup (224 * 601) 0 8 oddLam6 118 = oddAngRow 224 6 118 := by
  cega

/-- The stored row `119` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row119 :
    slotLookup (224 * 601) 0 8 oddLam6 119 = oddAngRow 224 6 119 := by
  cega

/-- The stored row `120` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row120 :
    slotLookup (224 * 601) 0 8 oddLam6 120 = oddAngRow 224 6 120 := by
  cega

/-- The stored row `121` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row121 :
    slotLookup (224 * 601) 0 8 oddLam6 121 = oddAngRow 224 6 121 := by
  cega

/-- The stored row `122` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row122 :
    slotLookup (224 * 601) 0 8 oddLam6 122 = oddAngRow 224 6 122 := by
  cega

/-- The stored row `123` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row123 :
    slotLookup (224 * 601) 0 8 oddLam6 123 = oddAngRow 224 6 123 := by
  cega

/-- The stored row `124` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row124 :
    slotLookup (224 * 601) 0 8 oddLam6 124 = oddAngRow 224 6 124 := by
  cega

/-- The stored row `125` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row125 :
    slotLookup (224 * 601) 0 8 oddLam6 125 = oddAngRow 224 6 125 := by
  cega

/-- The stored row `126` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row126 :
    slotLookup (224 * 601) 0 8 oddLam6 126 = oddAngRow 224 6 126 := by
  cega

/-- The stored row `127` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row127 :
    slotLookup (224 * 601) 0 8 oddLam6 127 = oddAngRow 224 6 127 := by
  cega

/-- The stored row `128` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row128 :
    slotLookup (224 * 601) 0 8 oddLam6 128 = oddAngRow 224 6 128 := by
  cega

/-- The stored row `129` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row129 :
    slotLookup (224 * 601) 0 8 oddLam6 129 = oddAngRow 224 6 129 := by
  cega

/-- The stored row `130` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row130 :
    slotLookup (224 * 601) 0 8 oddLam6 130 = oddAngRow 224 6 130 := by
  cega

/-- The stored row `131` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row131 :
    slotLookup (224 * 601) 0 8 oddLam6 131 = oddAngRow 224 6 131 := by
  cega

/-- The stored row `132` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row132 :
    slotLookup (224 * 601) 0 8 oddLam6 132 = oddAngRow 224 6 132 := by
  cega

/-- The stored row `133` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row133 :
    slotLookup (224 * 601) 0 8 oddLam6 133 = oddAngRow 224 6 133 := by
  cega

/-- The stored row `134` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row134 :
    slotLookup (224 * 601) 0 8 oddLam6 134 = oddAngRow 224 6 134 := by
  cega

/-- The stored row `135` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row135 :
    slotLookup (224 * 601) 0 8 oddLam6 135 = oddAngRow 224 6 135 := by
  cega

/-- The stored row `136` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row136 :
    slotLookup (224 * 601) 0 8 oddLam6 136 = oddAngRow 224 6 136 := by
  cega

/-- The stored row `137` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row137 :
    slotLookup (224 * 601) 0 8 oddLam6 137 = oddAngRow 224 6 137 := by
  cega

/-- The stored row `138` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row138 :
    slotLookup (224 * 601) 0 8 oddLam6 138 = oddAngRow 224 6 138 := by
  cega

/-- The stored row `139` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row139 :
    slotLookup (224 * 601) 0 8 oddLam6 139 = oddAngRow 224 6 139 := by
  cega

/-- The stored row `140` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row140 :
    slotLookup (224 * 601) 0 8 oddLam6 140 = oddAngRow 224 6 140 := by
  cega

/-- The stored row `141` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row141 :
    slotLookup (224 * 601) 0 8 oddLam6 141 = oddAngRow 224 6 141 := by
  cega

/-- The stored row `142` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row142 :
    slotLookup (224 * 601) 0 8 oddLam6 142 = oddAngRow 224 6 142 := by
  cega

/-- The stored row `143` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row143 :
    slotLookup (224 * 601) 0 8 oddLam6 143 = oddAngRow 224 6 143 := by
  cega

/-- The stored row `144` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row144 :
    slotLookup (224 * 601) 0 8 oddLam6 144 = oddAngRow 224 6 144 := by
  cega

/-- The stored row `145` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row145 :
    slotLookup (224 * 601) 0 8 oddLam6 145 = oddAngRow 224 6 145 := by
  cega

/-- The stored row `146` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row146 :
    slotLookup (224 * 601) 0 8 oddLam6 146 = oddAngRow 224 6 146 := by
  cega

/-- The stored row `147` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row147 :
    slotLookup (224 * 601) 0 8 oddLam6 147 = oddAngRow 224 6 147 := by
  cega

/-- The stored row `148` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row148 :
    slotLookup (224 * 601) 0 8 oddLam6 148 = oddAngRow 224 6 148 := by
  cega

/-- The stored row `149` of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row149 :
    slotLookup (224 * 601) 0 8 oddLam6 149 = oddAngRow 224 6 149 := by
  cega

/-- The stored rows `100` to `149` of the family `6` of the odd fields are the rows of the
program. -/
theorem oddLam6_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam6 l = oddAngRow 224 6 l := by
  interval_cases l
  exacts [oddLam6_row100, oddLam6_row101, oddLam6_row102, oddLam6_row103, oddLam6_row104,
    oddLam6_row105, oddLam6_row106, oddLam6_row107, oddLam6_row108, oddLam6_row109,
    oddLam6_row110, oddLam6_row111, oddLam6_row112, oddLam6_row113, oddLam6_row114,
    oddLam6_row115, oddLam6_row116, oddLam6_row117, oddLam6_row118, oddLam6_row119,
    oddLam6_row120, oddLam6_row121, oddLam6_row122, oddLam6_row123, oddLam6_row124,
    oddLam6_row125, oddLam6_row126, oddLam6_row127, oddLam6_row128, oddLam6_row129,
    oddLam6_row130, oddLam6_row131, oddLam6_row132, oddLam6_row133, oddLam6_row134,
    oddLam6_row135, oddLam6_row136, oddLam6_row137, oddLam6_row138, oddLam6_row139,
    oddLam6_row140, oddLam6_row141, oddLam6_row142, oddLam6_row143, oddLam6_row144,
    oddLam6_row145, oddLam6_row146, oddLam6_row147, oddLam6_row148, oddLam6_row149]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
