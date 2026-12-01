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
# The stored angular rows `100` to `149` of the family `10` of the odd fields

## Motivation

The literal `oddLam10` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `100` to `149` the rows `oddAngRow 224 10 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam10_row100` to `oddLam10_row149` (one example each): one stored row is the row of the
  program.
* `oddLam10_rows02`: the same for every row `l` with `100 ≤ l < 150`.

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

/-- The stored row `100` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row100 :
    slotLookup (224 * 601) 0 8 oddLam10 100 = oddAngRow 224 10 100 := by
  cega

/-- The stored row `101` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row101 :
    slotLookup (224 * 601) 0 8 oddLam10 101 = oddAngRow 224 10 101 := by
  cega

/-- The stored row `102` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row102 :
    slotLookup (224 * 601) 0 8 oddLam10 102 = oddAngRow 224 10 102 := by
  cega

/-- The stored row `103` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row103 :
    slotLookup (224 * 601) 0 8 oddLam10 103 = oddAngRow 224 10 103 := by
  cega

/-- The stored row `104` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row104 :
    slotLookup (224 * 601) 0 8 oddLam10 104 = oddAngRow 224 10 104 := by
  cega

/-- The stored row `105` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row105 :
    slotLookup (224 * 601) 0 8 oddLam10 105 = oddAngRow 224 10 105 := by
  cega

/-- The stored row `106` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row106 :
    slotLookup (224 * 601) 0 8 oddLam10 106 = oddAngRow 224 10 106 := by
  cega

/-- The stored row `107` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row107 :
    slotLookup (224 * 601) 0 8 oddLam10 107 = oddAngRow 224 10 107 := by
  cega

/-- The stored row `108` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row108 :
    slotLookup (224 * 601) 0 8 oddLam10 108 = oddAngRow 224 10 108 := by
  cega

/-- The stored row `109` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row109 :
    slotLookup (224 * 601) 0 8 oddLam10 109 = oddAngRow 224 10 109 := by
  cega

/-- The stored row `110` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row110 :
    slotLookup (224 * 601) 0 8 oddLam10 110 = oddAngRow 224 10 110 := by
  cega

/-- The stored row `111` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row111 :
    slotLookup (224 * 601) 0 8 oddLam10 111 = oddAngRow 224 10 111 := by
  cega

/-- The stored row `112` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row112 :
    slotLookup (224 * 601) 0 8 oddLam10 112 = oddAngRow 224 10 112 := by
  cega

/-- The stored row `113` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row113 :
    slotLookup (224 * 601) 0 8 oddLam10 113 = oddAngRow 224 10 113 := by
  cega

/-- The stored row `114` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row114 :
    slotLookup (224 * 601) 0 8 oddLam10 114 = oddAngRow 224 10 114 := by
  cega

/-- The stored row `115` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row115 :
    slotLookup (224 * 601) 0 8 oddLam10 115 = oddAngRow 224 10 115 := by
  cega

/-- The stored row `116` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row116 :
    slotLookup (224 * 601) 0 8 oddLam10 116 = oddAngRow 224 10 116 := by
  cega

/-- The stored row `117` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row117 :
    slotLookup (224 * 601) 0 8 oddLam10 117 = oddAngRow 224 10 117 := by
  cega

/-- The stored row `118` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row118 :
    slotLookup (224 * 601) 0 8 oddLam10 118 = oddAngRow 224 10 118 := by
  cega

/-- The stored row `119` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row119 :
    slotLookup (224 * 601) 0 8 oddLam10 119 = oddAngRow 224 10 119 := by
  cega

/-- The stored row `120` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row120 :
    slotLookup (224 * 601) 0 8 oddLam10 120 = oddAngRow 224 10 120 := by
  cega

/-- The stored row `121` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row121 :
    slotLookup (224 * 601) 0 8 oddLam10 121 = oddAngRow 224 10 121 := by
  cega

/-- The stored row `122` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row122 :
    slotLookup (224 * 601) 0 8 oddLam10 122 = oddAngRow 224 10 122 := by
  cega

/-- The stored row `123` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row123 :
    slotLookup (224 * 601) 0 8 oddLam10 123 = oddAngRow 224 10 123 := by
  cega

/-- The stored row `124` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row124 :
    slotLookup (224 * 601) 0 8 oddLam10 124 = oddAngRow 224 10 124 := by
  cega

/-- The stored row `125` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row125 :
    slotLookup (224 * 601) 0 8 oddLam10 125 = oddAngRow 224 10 125 := by
  cega

/-- The stored row `126` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row126 :
    slotLookup (224 * 601) 0 8 oddLam10 126 = oddAngRow 224 10 126 := by
  cega

/-- The stored row `127` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row127 :
    slotLookup (224 * 601) 0 8 oddLam10 127 = oddAngRow 224 10 127 := by
  cega

/-- The stored row `128` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row128 :
    slotLookup (224 * 601) 0 8 oddLam10 128 = oddAngRow 224 10 128 := by
  cega

/-- The stored row `129` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row129 :
    slotLookup (224 * 601) 0 8 oddLam10 129 = oddAngRow 224 10 129 := by
  cega

/-- The stored row `130` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row130 :
    slotLookup (224 * 601) 0 8 oddLam10 130 = oddAngRow 224 10 130 := by
  cega

/-- The stored row `131` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row131 :
    slotLookup (224 * 601) 0 8 oddLam10 131 = oddAngRow 224 10 131 := by
  cega

/-- The stored row `132` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row132 :
    slotLookup (224 * 601) 0 8 oddLam10 132 = oddAngRow 224 10 132 := by
  cega

/-- The stored row `133` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row133 :
    slotLookup (224 * 601) 0 8 oddLam10 133 = oddAngRow 224 10 133 := by
  cega

/-- The stored row `134` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row134 :
    slotLookup (224 * 601) 0 8 oddLam10 134 = oddAngRow 224 10 134 := by
  cega

/-- The stored row `135` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row135 :
    slotLookup (224 * 601) 0 8 oddLam10 135 = oddAngRow 224 10 135 := by
  cega

/-- The stored row `136` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row136 :
    slotLookup (224 * 601) 0 8 oddLam10 136 = oddAngRow 224 10 136 := by
  cega

/-- The stored row `137` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row137 :
    slotLookup (224 * 601) 0 8 oddLam10 137 = oddAngRow 224 10 137 := by
  cega

/-- The stored row `138` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row138 :
    slotLookup (224 * 601) 0 8 oddLam10 138 = oddAngRow 224 10 138 := by
  cega

/-- The stored row `139` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row139 :
    slotLookup (224 * 601) 0 8 oddLam10 139 = oddAngRow 224 10 139 := by
  cega

/-- The stored row `140` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row140 :
    slotLookup (224 * 601) 0 8 oddLam10 140 = oddAngRow 224 10 140 := by
  cega

/-- The stored row `141` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row141 :
    slotLookup (224 * 601) 0 8 oddLam10 141 = oddAngRow 224 10 141 := by
  cega

/-- The stored row `142` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row142 :
    slotLookup (224 * 601) 0 8 oddLam10 142 = oddAngRow 224 10 142 := by
  cega

/-- The stored row `143` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row143 :
    slotLookup (224 * 601) 0 8 oddLam10 143 = oddAngRow 224 10 143 := by
  cega

/-- The stored row `144` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row144 :
    slotLookup (224 * 601) 0 8 oddLam10 144 = oddAngRow 224 10 144 := by
  cega

/-- The stored row `145` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row145 :
    slotLookup (224 * 601) 0 8 oddLam10 145 = oddAngRow 224 10 145 := by
  cega

/-- The stored row `146` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row146 :
    slotLookup (224 * 601) 0 8 oddLam10 146 = oddAngRow 224 10 146 := by
  cega

/-- The stored row `147` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row147 :
    slotLookup (224 * 601) 0 8 oddLam10 147 = oddAngRow 224 10 147 := by
  cega

/-- The stored row `148` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row148 :
    slotLookup (224 * 601) 0 8 oddLam10 148 = oddAngRow 224 10 148 := by
  cega

/-- The stored row `149` of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row149 :
    slotLookup (224 * 601) 0 8 oddLam10 149 = oddAngRow 224 10 149 := by
  cega

/-- The stored rows `100` to `149` of the family `10` of the odd fields are the rows of the
program. -/
theorem oddLam10_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam10 l = oddAngRow 224 10 l := by
  interval_cases l
  exacts [oddLam10_row100, oddLam10_row101, oddLam10_row102, oddLam10_row103, oddLam10_row104,
    oddLam10_row105, oddLam10_row106, oddLam10_row107, oddLam10_row108, oddLam10_row109,
    oddLam10_row110, oddLam10_row111, oddLam10_row112, oddLam10_row113, oddLam10_row114,
    oddLam10_row115, oddLam10_row116, oddLam10_row117, oddLam10_row118, oddLam10_row119,
    oddLam10_row120, oddLam10_row121, oddLam10_row122, oddLam10_row123, oddLam10_row124,
    oddLam10_row125, oddLam10_row126, oddLam10_row127, oddLam10_row128, oddLam10_row129,
    oddLam10_row130, oddLam10_row131, oddLam10_row132, oddLam10_row133, oddLam10_row134,
    oddLam10_row135, oddLam10_row136, oddLam10_row137, oddLam10_row138, oddLam10_row139,
    oddLam10_row140, oddLam10_row141, oddLam10_row142, oddLam10_row143, oddLam10_row144,
    oddLam10_row145, oddLam10_row146, oddLam10_row147, oddLam10_row148, oddLam10_row149]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
