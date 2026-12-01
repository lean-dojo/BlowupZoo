/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `100` to `149` of the family `5` of the fields

## Motivation

The literal `opLamF5` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `100` to `149` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 5 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF5_row100` to `opLamF5_row149`: one stored row each is the
  row of the program.
* `opLamF5_rows02`: the same for every row from `100` to `149`.

## Relations

`opLamF5` (`LamField.lean`); `opLamFieldRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `100` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row100 :
    slotLookup (224 * 601) 0 8 opLamF5 100 = opLamFieldRow 5 100 := by
  cega

/-- The stored row `101` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row101 :
    slotLookup (224 * 601) 0 8 opLamF5 101 = opLamFieldRow 5 101 := by
  cega

/-- The stored row `102` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row102 :
    slotLookup (224 * 601) 0 8 opLamF5 102 = opLamFieldRow 5 102 := by
  cega

/-- The stored row `103` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row103 :
    slotLookup (224 * 601) 0 8 opLamF5 103 = opLamFieldRow 5 103 := by
  cega

/-- The stored row `104` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row104 :
    slotLookup (224 * 601) 0 8 opLamF5 104 = opLamFieldRow 5 104 := by
  cega

/-- The stored row `105` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row105 :
    slotLookup (224 * 601) 0 8 opLamF5 105 = opLamFieldRow 5 105 := by
  cega

/-- The stored row `106` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row106 :
    slotLookup (224 * 601) 0 8 opLamF5 106 = opLamFieldRow 5 106 := by
  cega

/-- The stored row `107` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row107 :
    slotLookup (224 * 601) 0 8 opLamF5 107 = opLamFieldRow 5 107 := by
  cega

/-- The stored row `108` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row108 :
    slotLookup (224 * 601) 0 8 opLamF5 108 = opLamFieldRow 5 108 := by
  cega

/-- The stored row `109` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row109 :
    slotLookup (224 * 601) 0 8 opLamF5 109 = opLamFieldRow 5 109 := by
  cega

/-- The stored row `110` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row110 :
    slotLookup (224 * 601) 0 8 opLamF5 110 = opLamFieldRow 5 110 := by
  cega

/-- The stored row `111` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row111 :
    slotLookup (224 * 601) 0 8 opLamF5 111 = opLamFieldRow 5 111 := by
  cega

/-- The stored row `112` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row112 :
    slotLookup (224 * 601) 0 8 opLamF5 112 = opLamFieldRow 5 112 := by
  cega

/-- The stored row `113` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row113 :
    slotLookup (224 * 601) 0 8 opLamF5 113 = opLamFieldRow 5 113 := by
  cega

/-- The stored row `114` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row114 :
    slotLookup (224 * 601) 0 8 opLamF5 114 = opLamFieldRow 5 114 := by
  cega

/-- The stored row `115` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row115 :
    slotLookup (224 * 601) 0 8 opLamF5 115 = opLamFieldRow 5 115 := by
  cega

/-- The stored row `116` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row116 :
    slotLookup (224 * 601) 0 8 opLamF5 116 = opLamFieldRow 5 116 := by
  cega

/-- The stored row `117` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row117 :
    slotLookup (224 * 601) 0 8 opLamF5 117 = opLamFieldRow 5 117 := by
  cega

/-- The stored row `118` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row118 :
    slotLookup (224 * 601) 0 8 opLamF5 118 = opLamFieldRow 5 118 := by
  cega

/-- The stored row `119` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row119 :
    slotLookup (224 * 601) 0 8 opLamF5 119 = opLamFieldRow 5 119 := by
  cega

/-- The stored row `120` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row120 :
    slotLookup (224 * 601) 0 8 opLamF5 120 = opLamFieldRow 5 120 := by
  cega

/-- The stored row `121` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row121 :
    slotLookup (224 * 601) 0 8 opLamF5 121 = opLamFieldRow 5 121 := by
  cega

/-- The stored row `122` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row122 :
    slotLookup (224 * 601) 0 8 opLamF5 122 = opLamFieldRow 5 122 := by
  cega

/-- The stored row `123` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row123 :
    slotLookup (224 * 601) 0 8 opLamF5 123 = opLamFieldRow 5 123 := by
  cega

/-- The stored row `124` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row124 :
    slotLookup (224 * 601) 0 8 opLamF5 124 = opLamFieldRow 5 124 := by
  cega

/-- The stored row `125` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row125 :
    slotLookup (224 * 601) 0 8 opLamF5 125 = opLamFieldRow 5 125 := by
  cega

/-- The stored row `126` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row126 :
    slotLookup (224 * 601) 0 8 opLamF5 126 = opLamFieldRow 5 126 := by
  cega

/-- The stored row `127` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row127 :
    slotLookup (224 * 601) 0 8 opLamF5 127 = opLamFieldRow 5 127 := by
  cega

/-- The stored row `128` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row128 :
    slotLookup (224 * 601) 0 8 opLamF5 128 = opLamFieldRow 5 128 := by
  cega

/-- The stored row `129` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row129 :
    slotLookup (224 * 601) 0 8 opLamF5 129 = opLamFieldRow 5 129 := by
  cega

/-- The stored row `130` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row130 :
    slotLookup (224 * 601) 0 8 opLamF5 130 = opLamFieldRow 5 130 := by
  cega

/-- The stored row `131` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row131 :
    slotLookup (224 * 601) 0 8 opLamF5 131 = opLamFieldRow 5 131 := by
  cega

/-- The stored row `132` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row132 :
    slotLookup (224 * 601) 0 8 opLamF5 132 = opLamFieldRow 5 132 := by
  cega

/-- The stored row `133` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row133 :
    slotLookup (224 * 601) 0 8 opLamF5 133 = opLamFieldRow 5 133 := by
  cega

/-- The stored row `134` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row134 :
    slotLookup (224 * 601) 0 8 opLamF5 134 = opLamFieldRow 5 134 := by
  cega

/-- The stored row `135` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row135 :
    slotLookup (224 * 601) 0 8 opLamF5 135 = opLamFieldRow 5 135 := by
  cega

/-- The stored row `136` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row136 :
    slotLookup (224 * 601) 0 8 opLamF5 136 = opLamFieldRow 5 136 := by
  cega

/-- The stored row `137` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row137 :
    slotLookup (224 * 601) 0 8 opLamF5 137 = opLamFieldRow 5 137 := by
  cega

/-- The stored row `138` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row138 :
    slotLookup (224 * 601) 0 8 opLamF5 138 = opLamFieldRow 5 138 := by
  cega

/-- The stored row `139` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row139 :
    slotLookup (224 * 601) 0 8 opLamF5 139 = opLamFieldRow 5 139 := by
  cega

/-- The stored row `140` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row140 :
    slotLookup (224 * 601) 0 8 opLamF5 140 = opLamFieldRow 5 140 := by
  cega

/-- The stored row `141` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row141 :
    slotLookup (224 * 601) 0 8 opLamF5 141 = opLamFieldRow 5 141 := by
  cega

/-- The stored row `142` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row142 :
    slotLookup (224 * 601) 0 8 opLamF5 142 = opLamFieldRow 5 142 := by
  cega

/-- The stored row `143` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row143 :
    slotLookup (224 * 601) 0 8 opLamF5 143 = opLamFieldRow 5 143 := by
  cega

/-- The stored row `144` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row144 :
    slotLookup (224 * 601) 0 8 opLamF5 144 = opLamFieldRow 5 144 := by
  cega

/-- The stored row `145` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row145 :
    slotLookup (224 * 601) 0 8 opLamF5 145 = opLamFieldRow 5 145 := by
  cega

/-- The stored row `146` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row146 :
    slotLookup (224 * 601) 0 8 opLamF5 146 = opLamFieldRow 5 146 := by
  cega

/-- The stored row `147` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row147 :
    slotLookup (224 * 601) 0 8 opLamF5 147 = opLamFieldRow 5 147 := by
  cega

/-- The stored row `148` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row148 :
    slotLookup (224 * 601) 0 8 opLamF5 148 = opLamFieldRow 5 148 := by
  cega

/-- The stored row `149` of the family `5` of the fields is the row of the program. -/
theorem opLamF5_row149 :
    slotLookup (224 * 601) 0 8 opLamF5 149 = opLamFieldRow 5 149 := by
  cega

/-- The stored rows `100` to `149` of the family `5` of the fields are the rows of the
program. -/
theorem opLamF5_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 opLamF5 l = opLamFieldRow 5 l := by
  interval_cases l
  exacts [opLamF5_row100, opLamF5_row101, opLamF5_row102, opLamF5_row103, opLamF5_row104,
    opLamF5_row105, opLamF5_row106, opLamF5_row107, opLamF5_row108, opLamF5_row109,
    opLamF5_row110, opLamF5_row111, opLamF5_row112, opLamF5_row113, opLamF5_row114,
    opLamF5_row115, opLamF5_row116, opLamF5_row117, opLamF5_row118, opLamF5_row119,
    opLamF5_row120, opLamF5_row121, opLamF5_row122, opLamF5_row123, opLamF5_row124,
    opLamF5_row125, opLamF5_row126, opLamF5_row127, opLamF5_row128, opLamF5_row129,
    opLamF5_row130, opLamF5_row131, opLamF5_row132, opLamF5_row133, opLamF5_row134,
    opLamF5_row135, opLamF5_row136, opLamF5_row137, opLamF5_row138, opLamF5_row139,
    opLamF5_row140, opLamF5_row141, opLamF5_row142, opLamF5_row143, opLamF5_row144,
    opLamF5_row145, opLamF5_row146, opLamF5_row147, opLamF5_row148, opLamF5_row149]

end NavierStokes.Nonuniqueness.Exact.November
