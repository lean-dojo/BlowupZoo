/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `100` to `149` of the family `0` of the fields

## Motivation

The literal `opLamF0` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `100` to `149` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 0 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF0_row100` to `opLamF0_row149`: one stored row each is the
  row of the program.
* `opLamF0_rows02`: the same for every row from `100` to `149`.

## Relations

`opLamF0` (`LamField.lean`); `opLamFieldRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `100` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row100 :
    slotLookup (224 * 601) 0 8 opLamF0 100 = opLamFieldRow 0 100 := by
  cega

/-- The stored row `101` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row101 :
    slotLookup (224 * 601) 0 8 opLamF0 101 = opLamFieldRow 0 101 := by
  cega

/-- The stored row `102` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row102 :
    slotLookup (224 * 601) 0 8 opLamF0 102 = opLamFieldRow 0 102 := by
  cega

/-- The stored row `103` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row103 :
    slotLookup (224 * 601) 0 8 opLamF0 103 = opLamFieldRow 0 103 := by
  cega

/-- The stored row `104` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row104 :
    slotLookup (224 * 601) 0 8 opLamF0 104 = opLamFieldRow 0 104 := by
  cega

/-- The stored row `105` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row105 :
    slotLookup (224 * 601) 0 8 opLamF0 105 = opLamFieldRow 0 105 := by
  cega

/-- The stored row `106` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row106 :
    slotLookup (224 * 601) 0 8 opLamF0 106 = opLamFieldRow 0 106 := by
  cega

/-- The stored row `107` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row107 :
    slotLookup (224 * 601) 0 8 opLamF0 107 = opLamFieldRow 0 107 := by
  cega

/-- The stored row `108` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row108 :
    slotLookup (224 * 601) 0 8 opLamF0 108 = opLamFieldRow 0 108 := by
  cega

/-- The stored row `109` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row109 :
    slotLookup (224 * 601) 0 8 opLamF0 109 = opLamFieldRow 0 109 := by
  cega

/-- The stored row `110` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row110 :
    slotLookup (224 * 601) 0 8 opLamF0 110 = opLamFieldRow 0 110 := by
  cega

/-- The stored row `111` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row111 :
    slotLookup (224 * 601) 0 8 opLamF0 111 = opLamFieldRow 0 111 := by
  cega

/-- The stored row `112` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row112 :
    slotLookup (224 * 601) 0 8 opLamF0 112 = opLamFieldRow 0 112 := by
  cega

/-- The stored row `113` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row113 :
    slotLookup (224 * 601) 0 8 opLamF0 113 = opLamFieldRow 0 113 := by
  cega

/-- The stored row `114` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row114 :
    slotLookup (224 * 601) 0 8 opLamF0 114 = opLamFieldRow 0 114 := by
  cega

/-- The stored row `115` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row115 :
    slotLookup (224 * 601) 0 8 opLamF0 115 = opLamFieldRow 0 115 := by
  cega

/-- The stored row `116` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row116 :
    slotLookup (224 * 601) 0 8 opLamF0 116 = opLamFieldRow 0 116 := by
  cega

/-- The stored row `117` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row117 :
    slotLookup (224 * 601) 0 8 opLamF0 117 = opLamFieldRow 0 117 := by
  cega

/-- The stored row `118` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row118 :
    slotLookup (224 * 601) 0 8 opLamF0 118 = opLamFieldRow 0 118 := by
  cega

/-- The stored row `119` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row119 :
    slotLookup (224 * 601) 0 8 opLamF0 119 = opLamFieldRow 0 119 := by
  cega

/-- The stored row `120` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row120 :
    slotLookup (224 * 601) 0 8 opLamF0 120 = opLamFieldRow 0 120 := by
  cega

/-- The stored row `121` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row121 :
    slotLookup (224 * 601) 0 8 opLamF0 121 = opLamFieldRow 0 121 := by
  cega

/-- The stored row `122` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row122 :
    slotLookup (224 * 601) 0 8 opLamF0 122 = opLamFieldRow 0 122 := by
  cega

/-- The stored row `123` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row123 :
    slotLookup (224 * 601) 0 8 opLamF0 123 = opLamFieldRow 0 123 := by
  cega

/-- The stored row `124` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row124 :
    slotLookup (224 * 601) 0 8 opLamF0 124 = opLamFieldRow 0 124 := by
  cega

/-- The stored row `125` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row125 :
    slotLookup (224 * 601) 0 8 opLamF0 125 = opLamFieldRow 0 125 := by
  cega

/-- The stored row `126` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row126 :
    slotLookup (224 * 601) 0 8 opLamF0 126 = opLamFieldRow 0 126 := by
  cega

/-- The stored row `127` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row127 :
    slotLookup (224 * 601) 0 8 opLamF0 127 = opLamFieldRow 0 127 := by
  cega

/-- The stored row `128` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row128 :
    slotLookup (224 * 601) 0 8 opLamF0 128 = opLamFieldRow 0 128 := by
  cega

/-- The stored row `129` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row129 :
    slotLookup (224 * 601) 0 8 opLamF0 129 = opLamFieldRow 0 129 := by
  cega

/-- The stored row `130` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row130 :
    slotLookup (224 * 601) 0 8 opLamF0 130 = opLamFieldRow 0 130 := by
  cega

/-- The stored row `131` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row131 :
    slotLookup (224 * 601) 0 8 opLamF0 131 = opLamFieldRow 0 131 := by
  cega

/-- The stored row `132` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row132 :
    slotLookup (224 * 601) 0 8 opLamF0 132 = opLamFieldRow 0 132 := by
  cega

/-- The stored row `133` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row133 :
    slotLookup (224 * 601) 0 8 opLamF0 133 = opLamFieldRow 0 133 := by
  cega

/-- The stored row `134` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row134 :
    slotLookup (224 * 601) 0 8 opLamF0 134 = opLamFieldRow 0 134 := by
  cega

/-- The stored row `135` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row135 :
    slotLookup (224 * 601) 0 8 opLamF0 135 = opLamFieldRow 0 135 := by
  cega

/-- The stored row `136` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row136 :
    slotLookup (224 * 601) 0 8 opLamF0 136 = opLamFieldRow 0 136 := by
  cega

/-- The stored row `137` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row137 :
    slotLookup (224 * 601) 0 8 opLamF0 137 = opLamFieldRow 0 137 := by
  cega

/-- The stored row `138` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row138 :
    slotLookup (224 * 601) 0 8 opLamF0 138 = opLamFieldRow 0 138 := by
  cega

/-- The stored row `139` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row139 :
    slotLookup (224 * 601) 0 8 opLamF0 139 = opLamFieldRow 0 139 := by
  cega

/-- The stored row `140` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row140 :
    slotLookup (224 * 601) 0 8 opLamF0 140 = opLamFieldRow 0 140 := by
  cega

/-- The stored row `141` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row141 :
    slotLookup (224 * 601) 0 8 opLamF0 141 = opLamFieldRow 0 141 := by
  cega

/-- The stored row `142` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row142 :
    slotLookup (224 * 601) 0 8 opLamF0 142 = opLamFieldRow 0 142 := by
  cega

/-- The stored row `143` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row143 :
    slotLookup (224 * 601) 0 8 opLamF0 143 = opLamFieldRow 0 143 := by
  cega

/-- The stored row `144` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row144 :
    slotLookup (224 * 601) 0 8 opLamF0 144 = opLamFieldRow 0 144 := by
  cega

/-- The stored row `145` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row145 :
    slotLookup (224 * 601) 0 8 opLamF0 145 = opLamFieldRow 0 145 := by
  cega

/-- The stored row `146` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row146 :
    slotLookup (224 * 601) 0 8 opLamF0 146 = opLamFieldRow 0 146 := by
  cega

/-- The stored row `147` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row147 :
    slotLookup (224 * 601) 0 8 opLamF0 147 = opLamFieldRow 0 147 := by
  cega

/-- The stored row `148` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row148 :
    slotLookup (224 * 601) 0 8 opLamF0 148 = opLamFieldRow 0 148 := by
  cega

/-- The stored row `149` of the family `0` of the fields is the row of the program. -/
theorem opLamF0_row149 :
    slotLookup (224 * 601) 0 8 opLamF0 149 = opLamFieldRow 0 149 := by
  cega

/-- The stored rows `100` to `149` of the family `0` of the fields are the rows of the
program. -/
theorem opLamF0_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 opLamF0 l = opLamFieldRow 0 l := by
  interval_cases l
  exacts [opLamF0_row100, opLamF0_row101, opLamF0_row102, opLamF0_row103, opLamF0_row104,
    opLamF0_row105, opLamF0_row106, opLamF0_row107, opLamF0_row108, opLamF0_row109,
    opLamF0_row110, opLamF0_row111, opLamF0_row112, opLamF0_row113, opLamF0_row114,
    opLamF0_row115, opLamF0_row116, opLamF0_row117, opLamF0_row118, opLamF0_row119,
    opLamF0_row120, opLamF0_row121, opLamF0_row122, opLamF0_row123, opLamF0_row124,
    opLamF0_row125, opLamF0_row126, opLamF0_row127, opLamF0_row128, opLamF0_row129,
    opLamF0_row130, opLamF0_row131, opLamF0_row132, opLamF0_row133, opLamF0_row134,
    opLamF0_row135, opLamF0_row136, opLamF0_row137, opLamF0_row138, opLamF0_row139,
    opLamF0_row140, opLamF0_row141, opLamF0_row142, opLamF0_row143, opLamF0_row144,
    opLamF0_row145, opLamF0_row146, opLamF0_row147, opLamF0_row148, opLamF0_row149]

end NavierStokes.Nonuniqueness.Exact.November
