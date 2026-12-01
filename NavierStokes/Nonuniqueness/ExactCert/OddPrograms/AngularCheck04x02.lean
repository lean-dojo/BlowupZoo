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
# The stored angular rows `100` to `149` of the family `4` of the odd fields

## Motivation

The literal `oddLam4` (`AngularRows.lean`) was computed when its module was elaborated. Are its
rows `100` to `149` the rows `oddAngRow 224 4 l` of the program?

## The idea

The kernel forms each row of the program and compares it with the stored row: one theorem a row,
so that the kernel never holds more than one row of the program.

## Main results

* `oddLam4_row100` to `oddLam4_row149` (one example each): one stored row is the row of the
  program.
* `oddLam4_rows02`: the same for every row `l` with `100 ≤ l < 150`.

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

/-- The stored row `100` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row100 :
    slotLookup (224 * 601) 0 8 oddLam4 100 = oddAngRow 224 4 100 := by
  cega

/-- The stored row `101` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row101 :
    slotLookup (224 * 601) 0 8 oddLam4 101 = oddAngRow 224 4 101 := by
  cega

/-- The stored row `102` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row102 :
    slotLookup (224 * 601) 0 8 oddLam4 102 = oddAngRow 224 4 102 := by
  cega

/-- The stored row `103` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row103 :
    slotLookup (224 * 601) 0 8 oddLam4 103 = oddAngRow 224 4 103 := by
  cega

/-- The stored row `104` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row104 :
    slotLookup (224 * 601) 0 8 oddLam4 104 = oddAngRow 224 4 104 := by
  cega

/-- The stored row `105` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row105 :
    slotLookup (224 * 601) 0 8 oddLam4 105 = oddAngRow 224 4 105 := by
  cega

/-- The stored row `106` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row106 :
    slotLookup (224 * 601) 0 8 oddLam4 106 = oddAngRow 224 4 106 := by
  cega

/-- The stored row `107` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row107 :
    slotLookup (224 * 601) 0 8 oddLam4 107 = oddAngRow 224 4 107 := by
  cega

/-- The stored row `108` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row108 :
    slotLookup (224 * 601) 0 8 oddLam4 108 = oddAngRow 224 4 108 := by
  cega

/-- The stored row `109` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row109 :
    slotLookup (224 * 601) 0 8 oddLam4 109 = oddAngRow 224 4 109 := by
  cega

/-- The stored row `110` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row110 :
    slotLookup (224 * 601) 0 8 oddLam4 110 = oddAngRow 224 4 110 := by
  cega

/-- The stored row `111` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row111 :
    slotLookup (224 * 601) 0 8 oddLam4 111 = oddAngRow 224 4 111 := by
  cega

/-- The stored row `112` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row112 :
    slotLookup (224 * 601) 0 8 oddLam4 112 = oddAngRow 224 4 112 := by
  cega

/-- The stored row `113` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row113 :
    slotLookup (224 * 601) 0 8 oddLam4 113 = oddAngRow 224 4 113 := by
  cega

/-- The stored row `114` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row114 :
    slotLookup (224 * 601) 0 8 oddLam4 114 = oddAngRow 224 4 114 := by
  cega

/-- The stored row `115` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row115 :
    slotLookup (224 * 601) 0 8 oddLam4 115 = oddAngRow 224 4 115 := by
  cega

/-- The stored row `116` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row116 :
    slotLookup (224 * 601) 0 8 oddLam4 116 = oddAngRow 224 4 116 := by
  cega

/-- The stored row `117` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row117 :
    slotLookup (224 * 601) 0 8 oddLam4 117 = oddAngRow 224 4 117 := by
  cega

/-- The stored row `118` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row118 :
    slotLookup (224 * 601) 0 8 oddLam4 118 = oddAngRow 224 4 118 := by
  cega

/-- The stored row `119` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row119 :
    slotLookup (224 * 601) 0 8 oddLam4 119 = oddAngRow 224 4 119 := by
  cega

/-- The stored row `120` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row120 :
    slotLookup (224 * 601) 0 8 oddLam4 120 = oddAngRow 224 4 120 := by
  cega

/-- The stored row `121` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row121 :
    slotLookup (224 * 601) 0 8 oddLam4 121 = oddAngRow 224 4 121 := by
  cega

/-- The stored row `122` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row122 :
    slotLookup (224 * 601) 0 8 oddLam4 122 = oddAngRow 224 4 122 := by
  cega

/-- The stored row `123` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row123 :
    slotLookup (224 * 601) 0 8 oddLam4 123 = oddAngRow 224 4 123 := by
  cega

/-- The stored row `124` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row124 :
    slotLookup (224 * 601) 0 8 oddLam4 124 = oddAngRow 224 4 124 := by
  cega

/-- The stored row `125` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row125 :
    slotLookup (224 * 601) 0 8 oddLam4 125 = oddAngRow 224 4 125 := by
  cega

/-- The stored row `126` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row126 :
    slotLookup (224 * 601) 0 8 oddLam4 126 = oddAngRow 224 4 126 := by
  cega

/-- The stored row `127` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row127 :
    slotLookup (224 * 601) 0 8 oddLam4 127 = oddAngRow 224 4 127 := by
  cega

/-- The stored row `128` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row128 :
    slotLookup (224 * 601) 0 8 oddLam4 128 = oddAngRow 224 4 128 := by
  cega

/-- The stored row `129` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row129 :
    slotLookup (224 * 601) 0 8 oddLam4 129 = oddAngRow 224 4 129 := by
  cega

/-- The stored row `130` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row130 :
    slotLookup (224 * 601) 0 8 oddLam4 130 = oddAngRow 224 4 130 := by
  cega

/-- The stored row `131` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row131 :
    slotLookup (224 * 601) 0 8 oddLam4 131 = oddAngRow 224 4 131 := by
  cega

/-- The stored row `132` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row132 :
    slotLookup (224 * 601) 0 8 oddLam4 132 = oddAngRow 224 4 132 := by
  cega

/-- The stored row `133` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row133 :
    slotLookup (224 * 601) 0 8 oddLam4 133 = oddAngRow 224 4 133 := by
  cega

/-- The stored row `134` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row134 :
    slotLookup (224 * 601) 0 8 oddLam4 134 = oddAngRow 224 4 134 := by
  cega

/-- The stored row `135` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row135 :
    slotLookup (224 * 601) 0 8 oddLam4 135 = oddAngRow 224 4 135 := by
  cega

/-- The stored row `136` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row136 :
    slotLookup (224 * 601) 0 8 oddLam4 136 = oddAngRow 224 4 136 := by
  cega

/-- The stored row `137` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row137 :
    slotLookup (224 * 601) 0 8 oddLam4 137 = oddAngRow 224 4 137 := by
  cega

/-- The stored row `138` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row138 :
    slotLookup (224 * 601) 0 8 oddLam4 138 = oddAngRow 224 4 138 := by
  cega

/-- The stored row `139` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row139 :
    slotLookup (224 * 601) 0 8 oddLam4 139 = oddAngRow 224 4 139 := by
  cega

/-- The stored row `140` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row140 :
    slotLookup (224 * 601) 0 8 oddLam4 140 = oddAngRow 224 4 140 := by
  cega

/-- The stored row `141` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row141 :
    slotLookup (224 * 601) 0 8 oddLam4 141 = oddAngRow 224 4 141 := by
  cega

/-- The stored row `142` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row142 :
    slotLookup (224 * 601) 0 8 oddLam4 142 = oddAngRow 224 4 142 := by
  cega

/-- The stored row `143` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row143 :
    slotLookup (224 * 601) 0 8 oddLam4 143 = oddAngRow 224 4 143 := by
  cega

/-- The stored row `144` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row144 :
    slotLookup (224 * 601) 0 8 oddLam4 144 = oddAngRow 224 4 144 := by
  cega

/-- The stored row `145` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row145 :
    slotLookup (224 * 601) 0 8 oddLam4 145 = oddAngRow 224 4 145 := by
  cega

/-- The stored row `146` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row146 :
    slotLookup (224 * 601) 0 8 oddLam4 146 = oddAngRow 224 4 146 := by
  cega

/-- The stored row `147` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row147 :
    slotLookup (224 * 601) 0 8 oddLam4 147 = oddAngRow 224 4 147 := by
  cega

/-- The stored row `148` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row148 :
    slotLookup (224 * 601) 0 8 oddLam4 148 = oddAngRow 224 4 148 := by
  cega

/-- The stored row `149` of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row149 :
    slotLookup (224 * 601) 0 8 oddLam4 149 = oddAngRow 224 4 149 := by
  cega

/-- The stored rows `100` to `149` of the family `4` of the odd fields are the rows of the
program. -/
theorem oddLam4_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam4 l = oddAngRow 224 4 l := by
  interval_cases l
  exacts [oddLam4_row100, oddLam4_row101, oddLam4_row102, oddLam4_row103, oddLam4_row104,
    oddLam4_row105, oddLam4_row106, oddLam4_row107, oddLam4_row108, oddLam4_row109,
    oddLam4_row110, oddLam4_row111, oddLam4_row112, oddLam4_row113, oddLam4_row114,
    oddLam4_row115, oddLam4_row116, oddLam4_row117, oddLam4_row118, oddLam4_row119,
    oddLam4_row120, oddLam4_row121, oddLam4_row122, oddLam4_row123, oddLam4_row124,
    oddLam4_row125, oddLam4_row126, oddLam4_row127, oddLam4_row128, oddLam4_row129,
    oddLam4_row130, oddLam4_row131, oddLam4_row132, oddLam4_row133, oddLam4_row134,
    oddLam4_row135, oddLam4_row136, oddLam4_row137, oddLam4_row138, oddLam4_row139,
    oddLam4_row140, oddLam4_row141, oddLam4_row142, oddLam4_row143, oddLam4_row144,
    oddLam4_row145, oddLam4_row146, oddLam4_row147, oddLam4_row148, oddLam4_row149]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
