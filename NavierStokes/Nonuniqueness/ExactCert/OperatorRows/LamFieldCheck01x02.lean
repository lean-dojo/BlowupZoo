/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `100` to `149` of the family `1` of the fields

## Motivation

The literal `opLamF1` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `100` to `149` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 1 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF1_row100` to `opLamF1_row149`: one stored row each is the
  row of the program.
* `opLamF1_rows02`: the same for every row from `100` to `149`.

## Relations

`opLamF1` (`LamField.lean`); `opLamFieldRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `100` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row100 :
    slotLookup (224 * 601) 0 8 opLamF1 100 = opLamFieldRow 1 100 := by
  cega

/-- The stored row `101` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row101 :
    slotLookup (224 * 601) 0 8 opLamF1 101 = opLamFieldRow 1 101 := by
  cega

/-- The stored row `102` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row102 :
    slotLookup (224 * 601) 0 8 opLamF1 102 = opLamFieldRow 1 102 := by
  cega

/-- The stored row `103` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row103 :
    slotLookup (224 * 601) 0 8 opLamF1 103 = opLamFieldRow 1 103 := by
  cega

/-- The stored row `104` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row104 :
    slotLookup (224 * 601) 0 8 opLamF1 104 = opLamFieldRow 1 104 := by
  cega

/-- The stored row `105` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row105 :
    slotLookup (224 * 601) 0 8 opLamF1 105 = opLamFieldRow 1 105 := by
  cega

/-- The stored row `106` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row106 :
    slotLookup (224 * 601) 0 8 opLamF1 106 = opLamFieldRow 1 106 := by
  cega

/-- The stored row `107` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row107 :
    slotLookup (224 * 601) 0 8 opLamF1 107 = opLamFieldRow 1 107 := by
  cega

/-- The stored row `108` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row108 :
    slotLookup (224 * 601) 0 8 opLamF1 108 = opLamFieldRow 1 108 := by
  cega

/-- The stored row `109` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row109 :
    slotLookup (224 * 601) 0 8 opLamF1 109 = opLamFieldRow 1 109 := by
  cega

/-- The stored row `110` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row110 :
    slotLookup (224 * 601) 0 8 opLamF1 110 = opLamFieldRow 1 110 := by
  cega

/-- The stored row `111` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row111 :
    slotLookup (224 * 601) 0 8 opLamF1 111 = opLamFieldRow 1 111 := by
  cega

/-- The stored row `112` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row112 :
    slotLookup (224 * 601) 0 8 opLamF1 112 = opLamFieldRow 1 112 := by
  cega

/-- The stored row `113` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row113 :
    slotLookup (224 * 601) 0 8 opLamF1 113 = opLamFieldRow 1 113 := by
  cega

/-- The stored row `114` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row114 :
    slotLookup (224 * 601) 0 8 opLamF1 114 = opLamFieldRow 1 114 := by
  cega

/-- The stored row `115` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row115 :
    slotLookup (224 * 601) 0 8 opLamF1 115 = opLamFieldRow 1 115 := by
  cega

/-- The stored row `116` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row116 :
    slotLookup (224 * 601) 0 8 opLamF1 116 = opLamFieldRow 1 116 := by
  cega

/-- The stored row `117` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row117 :
    slotLookup (224 * 601) 0 8 opLamF1 117 = opLamFieldRow 1 117 := by
  cega

/-- The stored row `118` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row118 :
    slotLookup (224 * 601) 0 8 opLamF1 118 = opLamFieldRow 1 118 := by
  cega

/-- The stored row `119` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row119 :
    slotLookup (224 * 601) 0 8 opLamF1 119 = opLamFieldRow 1 119 := by
  cega

/-- The stored row `120` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row120 :
    slotLookup (224 * 601) 0 8 opLamF1 120 = opLamFieldRow 1 120 := by
  cega

/-- The stored row `121` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row121 :
    slotLookup (224 * 601) 0 8 opLamF1 121 = opLamFieldRow 1 121 := by
  cega

/-- The stored row `122` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row122 :
    slotLookup (224 * 601) 0 8 opLamF1 122 = opLamFieldRow 1 122 := by
  cega

/-- The stored row `123` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row123 :
    slotLookup (224 * 601) 0 8 opLamF1 123 = opLamFieldRow 1 123 := by
  cega

/-- The stored row `124` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row124 :
    slotLookup (224 * 601) 0 8 opLamF1 124 = opLamFieldRow 1 124 := by
  cega

/-- The stored row `125` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row125 :
    slotLookup (224 * 601) 0 8 opLamF1 125 = opLamFieldRow 1 125 := by
  cega

/-- The stored row `126` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row126 :
    slotLookup (224 * 601) 0 8 opLamF1 126 = opLamFieldRow 1 126 := by
  cega

/-- The stored row `127` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row127 :
    slotLookup (224 * 601) 0 8 opLamF1 127 = opLamFieldRow 1 127 := by
  cega

/-- The stored row `128` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row128 :
    slotLookup (224 * 601) 0 8 opLamF1 128 = opLamFieldRow 1 128 := by
  cega

/-- The stored row `129` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row129 :
    slotLookup (224 * 601) 0 8 opLamF1 129 = opLamFieldRow 1 129 := by
  cega

/-- The stored row `130` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row130 :
    slotLookup (224 * 601) 0 8 opLamF1 130 = opLamFieldRow 1 130 := by
  cega

/-- The stored row `131` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row131 :
    slotLookup (224 * 601) 0 8 opLamF1 131 = opLamFieldRow 1 131 := by
  cega

/-- The stored row `132` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row132 :
    slotLookup (224 * 601) 0 8 opLamF1 132 = opLamFieldRow 1 132 := by
  cega

/-- The stored row `133` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row133 :
    slotLookup (224 * 601) 0 8 opLamF1 133 = opLamFieldRow 1 133 := by
  cega

/-- The stored row `134` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row134 :
    slotLookup (224 * 601) 0 8 opLamF1 134 = opLamFieldRow 1 134 := by
  cega

/-- The stored row `135` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row135 :
    slotLookup (224 * 601) 0 8 opLamF1 135 = opLamFieldRow 1 135 := by
  cega

/-- The stored row `136` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row136 :
    slotLookup (224 * 601) 0 8 opLamF1 136 = opLamFieldRow 1 136 := by
  cega

/-- The stored row `137` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row137 :
    slotLookup (224 * 601) 0 8 opLamF1 137 = opLamFieldRow 1 137 := by
  cega

/-- The stored row `138` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row138 :
    slotLookup (224 * 601) 0 8 opLamF1 138 = opLamFieldRow 1 138 := by
  cega

/-- The stored row `139` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row139 :
    slotLookup (224 * 601) 0 8 opLamF1 139 = opLamFieldRow 1 139 := by
  cega

/-- The stored row `140` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row140 :
    slotLookup (224 * 601) 0 8 opLamF1 140 = opLamFieldRow 1 140 := by
  cega

/-- The stored row `141` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row141 :
    slotLookup (224 * 601) 0 8 opLamF1 141 = opLamFieldRow 1 141 := by
  cega

/-- The stored row `142` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row142 :
    slotLookup (224 * 601) 0 8 opLamF1 142 = opLamFieldRow 1 142 := by
  cega

/-- The stored row `143` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row143 :
    slotLookup (224 * 601) 0 8 opLamF1 143 = opLamFieldRow 1 143 := by
  cega

/-- The stored row `144` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row144 :
    slotLookup (224 * 601) 0 8 opLamF1 144 = opLamFieldRow 1 144 := by
  cega

/-- The stored row `145` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row145 :
    slotLookup (224 * 601) 0 8 opLamF1 145 = opLamFieldRow 1 145 := by
  cega

/-- The stored row `146` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row146 :
    slotLookup (224 * 601) 0 8 opLamF1 146 = opLamFieldRow 1 146 := by
  cega

/-- The stored row `147` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row147 :
    slotLookup (224 * 601) 0 8 opLamF1 147 = opLamFieldRow 1 147 := by
  cega

/-- The stored row `148` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row148 :
    slotLookup (224 * 601) 0 8 opLamF1 148 = opLamFieldRow 1 148 := by
  cega

/-- The stored row `149` of the family `1` of the fields is the row of the program. -/
theorem opLamF1_row149 :
    slotLookup (224 * 601) 0 8 opLamF1 149 = opLamFieldRow 1 149 := by
  cega

/-- The stored rows `100` to `149` of the family `1` of the fields are the rows of the
program. -/
theorem opLamF1_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 opLamF1 l = opLamFieldRow 1 l := by
  interval_cases l
  exacts [opLamF1_row100, opLamF1_row101, opLamF1_row102, opLamF1_row103, opLamF1_row104,
    opLamF1_row105, opLamF1_row106, opLamF1_row107, opLamF1_row108, opLamF1_row109,
    opLamF1_row110, opLamF1_row111, opLamF1_row112, opLamF1_row113, opLamF1_row114,
    opLamF1_row115, opLamF1_row116, opLamF1_row117, opLamF1_row118, opLamF1_row119,
    opLamF1_row120, opLamF1_row121, opLamF1_row122, opLamF1_row123, opLamF1_row124,
    opLamF1_row125, opLamF1_row126, opLamF1_row127, opLamF1_row128, opLamF1_row129,
    opLamF1_row130, opLamF1_row131, opLamF1_row132, opLamF1_row133, opLamF1_row134,
    opLamF1_row135, opLamF1_row136, opLamF1_row137, opLamF1_row138, opLamF1_row139,
    opLamF1_row140, opLamF1_row141, opLamF1_row142, opLamF1_row143, opLamF1_row144,
    opLamF1_row145, opLamF1_row146, opLamF1_row147, opLamF1_row148, opLamF1_row149]

end NavierStokes.Nonuniqueness.Exact.November
