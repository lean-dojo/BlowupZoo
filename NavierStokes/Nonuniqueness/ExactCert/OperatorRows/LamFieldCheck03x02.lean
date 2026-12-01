/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `100` to `149` of the family `3` of the fields

## Motivation

The literal `opLamF3` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `100` to `149` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 3 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF3_row100` to `opLamF3_row149`: one stored row each is the
  row of the program.
* `opLamF3_rows02`: the same for every row from `100` to `149`.

## Relations

`opLamF3` (`LamField.lean`); `opLamFieldRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `100` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row100 :
    slotLookup (224 * 601) 0 8 opLamF3 100 = opLamFieldRow 3 100 := by
  cega

/-- The stored row `101` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row101 :
    slotLookup (224 * 601) 0 8 opLamF3 101 = opLamFieldRow 3 101 := by
  cega

/-- The stored row `102` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row102 :
    slotLookup (224 * 601) 0 8 opLamF3 102 = opLamFieldRow 3 102 := by
  cega

/-- The stored row `103` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row103 :
    slotLookup (224 * 601) 0 8 opLamF3 103 = opLamFieldRow 3 103 := by
  cega

/-- The stored row `104` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row104 :
    slotLookup (224 * 601) 0 8 opLamF3 104 = opLamFieldRow 3 104 := by
  cega

/-- The stored row `105` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row105 :
    slotLookup (224 * 601) 0 8 opLamF3 105 = opLamFieldRow 3 105 := by
  cega

/-- The stored row `106` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row106 :
    slotLookup (224 * 601) 0 8 opLamF3 106 = opLamFieldRow 3 106 := by
  cega

/-- The stored row `107` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row107 :
    slotLookup (224 * 601) 0 8 opLamF3 107 = opLamFieldRow 3 107 := by
  cega

/-- The stored row `108` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row108 :
    slotLookup (224 * 601) 0 8 opLamF3 108 = opLamFieldRow 3 108 := by
  cega

/-- The stored row `109` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row109 :
    slotLookup (224 * 601) 0 8 opLamF3 109 = opLamFieldRow 3 109 := by
  cega

/-- The stored row `110` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row110 :
    slotLookup (224 * 601) 0 8 opLamF3 110 = opLamFieldRow 3 110 := by
  cega

/-- The stored row `111` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row111 :
    slotLookup (224 * 601) 0 8 opLamF3 111 = opLamFieldRow 3 111 := by
  cega

/-- The stored row `112` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row112 :
    slotLookup (224 * 601) 0 8 opLamF3 112 = opLamFieldRow 3 112 := by
  cega

/-- The stored row `113` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row113 :
    slotLookup (224 * 601) 0 8 opLamF3 113 = opLamFieldRow 3 113 := by
  cega

/-- The stored row `114` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row114 :
    slotLookup (224 * 601) 0 8 opLamF3 114 = opLamFieldRow 3 114 := by
  cega

/-- The stored row `115` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row115 :
    slotLookup (224 * 601) 0 8 opLamF3 115 = opLamFieldRow 3 115 := by
  cega

/-- The stored row `116` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row116 :
    slotLookup (224 * 601) 0 8 opLamF3 116 = opLamFieldRow 3 116 := by
  cega

/-- The stored row `117` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row117 :
    slotLookup (224 * 601) 0 8 opLamF3 117 = opLamFieldRow 3 117 := by
  cega

/-- The stored row `118` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row118 :
    slotLookup (224 * 601) 0 8 opLamF3 118 = opLamFieldRow 3 118 := by
  cega

/-- The stored row `119` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row119 :
    slotLookup (224 * 601) 0 8 opLamF3 119 = opLamFieldRow 3 119 := by
  cega

/-- The stored row `120` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row120 :
    slotLookup (224 * 601) 0 8 opLamF3 120 = opLamFieldRow 3 120 := by
  cega

/-- The stored row `121` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row121 :
    slotLookup (224 * 601) 0 8 opLamF3 121 = opLamFieldRow 3 121 := by
  cega

/-- The stored row `122` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row122 :
    slotLookup (224 * 601) 0 8 opLamF3 122 = opLamFieldRow 3 122 := by
  cega

/-- The stored row `123` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row123 :
    slotLookup (224 * 601) 0 8 opLamF3 123 = opLamFieldRow 3 123 := by
  cega

/-- The stored row `124` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row124 :
    slotLookup (224 * 601) 0 8 opLamF3 124 = opLamFieldRow 3 124 := by
  cega

/-- The stored row `125` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row125 :
    slotLookup (224 * 601) 0 8 opLamF3 125 = opLamFieldRow 3 125 := by
  cega

/-- The stored row `126` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row126 :
    slotLookup (224 * 601) 0 8 opLamF3 126 = opLamFieldRow 3 126 := by
  cega

/-- The stored row `127` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row127 :
    slotLookup (224 * 601) 0 8 opLamF3 127 = opLamFieldRow 3 127 := by
  cega

/-- The stored row `128` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row128 :
    slotLookup (224 * 601) 0 8 opLamF3 128 = opLamFieldRow 3 128 := by
  cega

/-- The stored row `129` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row129 :
    slotLookup (224 * 601) 0 8 opLamF3 129 = opLamFieldRow 3 129 := by
  cega

/-- The stored row `130` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row130 :
    slotLookup (224 * 601) 0 8 opLamF3 130 = opLamFieldRow 3 130 := by
  cega

/-- The stored row `131` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row131 :
    slotLookup (224 * 601) 0 8 opLamF3 131 = opLamFieldRow 3 131 := by
  cega

/-- The stored row `132` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row132 :
    slotLookup (224 * 601) 0 8 opLamF3 132 = opLamFieldRow 3 132 := by
  cega

/-- The stored row `133` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row133 :
    slotLookup (224 * 601) 0 8 opLamF3 133 = opLamFieldRow 3 133 := by
  cega

/-- The stored row `134` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row134 :
    slotLookup (224 * 601) 0 8 opLamF3 134 = opLamFieldRow 3 134 := by
  cega

/-- The stored row `135` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row135 :
    slotLookup (224 * 601) 0 8 opLamF3 135 = opLamFieldRow 3 135 := by
  cega

/-- The stored row `136` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row136 :
    slotLookup (224 * 601) 0 8 opLamF3 136 = opLamFieldRow 3 136 := by
  cega

/-- The stored row `137` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row137 :
    slotLookup (224 * 601) 0 8 opLamF3 137 = opLamFieldRow 3 137 := by
  cega

/-- The stored row `138` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row138 :
    slotLookup (224 * 601) 0 8 opLamF3 138 = opLamFieldRow 3 138 := by
  cega

/-- The stored row `139` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row139 :
    slotLookup (224 * 601) 0 8 opLamF3 139 = opLamFieldRow 3 139 := by
  cega

/-- The stored row `140` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row140 :
    slotLookup (224 * 601) 0 8 opLamF3 140 = opLamFieldRow 3 140 := by
  cega

/-- The stored row `141` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row141 :
    slotLookup (224 * 601) 0 8 opLamF3 141 = opLamFieldRow 3 141 := by
  cega

/-- The stored row `142` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row142 :
    slotLookup (224 * 601) 0 8 opLamF3 142 = opLamFieldRow 3 142 := by
  cega

/-- The stored row `143` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row143 :
    slotLookup (224 * 601) 0 8 opLamF3 143 = opLamFieldRow 3 143 := by
  cega

/-- The stored row `144` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row144 :
    slotLookup (224 * 601) 0 8 opLamF3 144 = opLamFieldRow 3 144 := by
  cega

/-- The stored row `145` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row145 :
    slotLookup (224 * 601) 0 8 opLamF3 145 = opLamFieldRow 3 145 := by
  cega

/-- The stored row `146` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row146 :
    slotLookup (224 * 601) 0 8 opLamF3 146 = opLamFieldRow 3 146 := by
  cega

/-- The stored row `147` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row147 :
    slotLookup (224 * 601) 0 8 opLamF3 147 = opLamFieldRow 3 147 := by
  cega

/-- The stored row `148` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row148 :
    slotLookup (224 * 601) 0 8 opLamF3 148 = opLamFieldRow 3 148 := by
  cega

/-- The stored row `149` of the family `3` of the fields is the row of the program. -/
theorem opLamF3_row149 :
    slotLookup (224 * 601) 0 8 opLamF3 149 = opLamFieldRow 3 149 := by
  cega

/-- The stored rows `100` to `149` of the family `3` of the fields are the rows of the
program. -/
theorem opLamF3_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 opLamF3 l = opLamFieldRow 3 l := by
  interval_cases l
  exacts [opLamF3_row100, opLamF3_row101, opLamF3_row102, opLamF3_row103, opLamF3_row104,
    opLamF3_row105, opLamF3_row106, opLamF3_row107, opLamF3_row108, opLamF3_row109,
    opLamF3_row110, opLamF3_row111, opLamF3_row112, opLamF3_row113, opLamF3_row114,
    opLamF3_row115, opLamF3_row116, opLamF3_row117, opLamF3_row118, opLamF3_row119,
    opLamF3_row120, opLamF3_row121, opLamF3_row122, opLamF3_row123, opLamF3_row124,
    opLamF3_row125, opLamF3_row126, opLamF3_row127, opLamF3_row128, opLamF3_row129,
    opLamF3_row130, opLamF3_row131, opLamF3_row132, opLamF3_row133, opLamF3_row134,
    opLamF3_row135, opLamF3_row136, opLamF3_row137, opLamF3_row138, opLamF3_row139,
    opLamF3_row140, opLamF3_row141, opLamF3_row142, opLamF3_row143, opLamF3_row144,
    opLamF3_row145, opLamF3_row146, opLamF3_row147, opLamF3_row148, opLamF3_row149]

end NavierStokes.Nonuniqueness.Exact.November
