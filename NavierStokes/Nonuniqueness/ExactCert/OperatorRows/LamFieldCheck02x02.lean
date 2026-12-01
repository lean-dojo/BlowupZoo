/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `100` to `149` of the family `2` of the fields

## Motivation

The literal `opLamF2` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `100` to `149` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 2 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF2_row100` to `opLamF2_row149`: one stored row each is the
  row of the program.
* `opLamF2_rows02`: the same for every row from `100` to `149`.

## Relations

`opLamF2` (`LamField.lean`); `opLamFieldRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `100` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row100 :
    slotLookup (224 * 601) 0 8 opLamF2 100 = opLamFieldRow 2 100 := by
  cega

/-- The stored row `101` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row101 :
    slotLookup (224 * 601) 0 8 opLamF2 101 = opLamFieldRow 2 101 := by
  cega

/-- The stored row `102` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row102 :
    slotLookup (224 * 601) 0 8 opLamF2 102 = opLamFieldRow 2 102 := by
  cega

/-- The stored row `103` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row103 :
    slotLookup (224 * 601) 0 8 opLamF2 103 = opLamFieldRow 2 103 := by
  cega

/-- The stored row `104` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row104 :
    slotLookup (224 * 601) 0 8 opLamF2 104 = opLamFieldRow 2 104 := by
  cega

/-- The stored row `105` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row105 :
    slotLookup (224 * 601) 0 8 opLamF2 105 = opLamFieldRow 2 105 := by
  cega

/-- The stored row `106` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row106 :
    slotLookup (224 * 601) 0 8 opLamF2 106 = opLamFieldRow 2 106 := by
  cega

/-- The stored row `107` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row107 :
    slotLookup (224 * 601) 0 8 opLamF2 107 = opLamFieldRow 2 107 := by
  cega

/-- The stored row `108` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row108 :
    slotLookup (224 * 601) 0 8 opLamF2 108 = opLamFieldRow 2 108 := by
  cega

/-- The stored row `109` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row109 :
    slotLookup (224 * 601) 0 8 opLamF2 109 = opLamFieldRow 2 109 := by
  cega

/-- The stored row `110` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row110 :
    slotLookup (224 * 601) 0 8 opLamF2 110 = opLamFieldRow 2 110 := by
  cega

/-- The stored row `111` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row111 :
    slotLookup (224 * 601) 0 8 opLamF2 111 = opLamFieldRow 2 111 := by
  cega

/-- The stored row `112` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row112 :
    slotLookup (224 * 601) 0 8 opLamF2 112 = opLamFieldRow 2 112 := by
  cega

/-- The stored row `113` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row113 :
    slotLookup (224 * 601) 0 8 opLamF2 113 = opLamFieldRow 2 113 := by
  cega

/-- The stored row `114` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row114 :
    slotLookup (224 * 601) 0 8 opLamF2 114 = opLamFieldRow 2 114 := by
  cega

/-- The stored row `115` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row115 :
    slotLookup (224 * 601) 0 8 opLamF2 115 = opLamFieldRow 2 115 := by
  cega

/-- The stored row `116` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row116 :
    slotLookup (224 * 601) 0 8 opLamF2 116 = opLamFieldRow 2 116 := by
  cega

/-- The stored row `117` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row117 :
    slotLookup (224 * 601) 0 8 opLamF2 117 = opLamFieldRow 2 117 := by
  cega

/-- The stored row `118` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row118 :
    slotLookup (224 * 601) 0 8 opLamF2 118 = opLamFieldRow 2 118 := by
  cega

/-- The stored row `119` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row119 :
    slotLookup (224 * 601) 0 8 opLamF2 119 = opLamFieldRow 2 119 := by
  cega

/-- The stored row `120` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row120 :
    slotLookup (224 * 601) 0 8 opLamF2 120 = opLamFieldRow 2 120 := by
  cega

/-- The stored row `121` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row121 :
    slotLookup (224 * 601) 0 8 opLamF2 121 = opLamFieldRow 2 121 := by
  cega

/-- The stored row `122` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row122 :
    slotLookup (224 * 601) 0 8 opLamF2 122 = opLamFieldRow 2 122 := by
  cega

/-- The stored row `123` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row123 :
    slotLookup (224 * 601) 0 8 opLamF2 123 = opLamFieldRow 2 123 := by
  cega

/-- The stored row `124` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row124 :
    slotLookup (224 * 601) 0 8 opLamF2 124 = opLamFieldRow 2 124 := by
  cega

/-- The stored row `125` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row125 :
    slotLookup (224 * 601) 0 8 opLamF2 125 = opLamFieldRow 2 125 := by
  cega

/-- The stored row `126` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row126 :
    slotLookup (224 * 601) 0 8 opLamF2 126 = opLamFieldRow 2 126 := by
  cega

/-- The stored row `127` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row127 :
    slotLookup (224 * 601) 0 8 opLamF2 127 = opLamFieldRow 2 127 := by
  cega

/-- The stored row `128` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row128 :
    slotLookup (224 * 601) 0 8 opLamF2 128 = opLamFieldRow 2 128 := by
  cega

/-- The stored row `129` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row129 :
    slotLookup (224 * 601) 0 8 opLamF2 129 = opLamFieldRow 2 129 := by
  cega

/-- The stored row `130` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row130 :
    slotLookup (224 * 601) 0 8 opLamF2 130 = opLamFieldRow 2 130 := by
  cega

/-- The stored row `131` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row131 :
    slotLookup (224 * 601) 0 8 opLamF2 131 = opLamFieldRow 2 131 := by
  cega

/-- The stored row `132` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row132 :
    slotLookup (224 * 601) 0 8 opLamF2 132 = opLamFieldRow 2 132 := by
  cega

/-- The stored row `133` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row133 :
    slotLookup (224 * 601) 0 8 opLamF2 133 = opLamFieldRow 2 133 := by
  cega

/-- The stored row `134` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row134 :
    slotLookup (224 * 601) 0 8 opLamF2 134 = opLamFieldRow 2 134 := by
  cega

/-- The stored row `135` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row135 :
    slotLookup (224 * 601) 0 8 opLamF2 135 = opLamFieldRow 2 135 := by
  cega

/-- The stored row `136` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row136 :
    slotLookup (224 * 601) 0 8 opLamF2 136 = opLamFieldRow 2 136 := by
  cega

/-- The stored row `137` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row137 :
    slotLookup (224 * 601) 0 8 opLamF2 137 = opLamFieldRow 2 137 := by
  cega

/-- The stored row `138` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row138 :
    slotLookup (224 * 601) 0 8 opLamF2 138 = opLamFieldRow 2 138 := by
  cega

/-- The stored row `139` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row139 :
    slotLookup (224 * 601) 0 8 opLamF2 139 = opLamFieldRow 2 139 := by
  cega

/-- The stored row `140` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row140 :
    slotLookup (224 * 601) 0 8 opLamF2 140 = opLamFieldRow 2 140 := by
  cega

/-- The stored row `141` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row141 :
    slotLookup (224 * 601) 0 8 opLamF2 141 = opLamFieldRow 2 141 := by
  cega

/-- The stored row `142` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row142 :
    slotLookup (224 * 601) 0 8 opLamF2 142 = opLamFieldRow 2 142 := by
  cega

/-- The stored row `143` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row143 :
    slotLookup (224 * 601) 0 8 opLamF2 143 = opLamFieldRow 2 143 := by
  cega

/-- The stored row `144` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row144 :
    slotLookup (224 * 601) 0 8 opLamF2 144 = opLamFieldRow 2 144 := by
  cega

/-- The stored row `145` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row145 :
    slotLookup (224 * 601) 0 8 opLamF2 145 = opLamFieldRow 2 145 := by
  cega

/-- The stored row `146` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row146 :
    slotLookup (224 * 601) 0 8 opLamF2 146 = opLamFieldRow 2 146 := by
  cega

/-- The stored row `147` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row147 :
    slotLookup (224 * 601) 0 8 opLamF2 147 = opLamFieldRow 2 147 := by
  cega

/-- The stored row `148` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row148 :
    slotLookup (224 * 601) 0 8 opLamF2 148 = opLamFieldRow 2 148 := by
  cega

/-- The stored row `149` of the family `2` of the fields is the row of the program. -/
theorem opLamF2_row149 :
    slotLookup (224 * 601) 0 8 opLamF2 149 = opLamFieldRow 2 149 := by
  cega

/-- The stored rows `100` to `149` of the family `2` of the fields are the rows of the
program. -/
theorem opLamF2_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 opLamF2 l = opLamFieldRow 2 l := by
  interval_cases l
  exacts [opLamF2_row100, opLamF2_row101, opLamF2_row102, opLamF2_row103, opLamF2_row104,
    opLamF2_row105, opLamF2_row106, opLamF2_row107, opLamF2_row108, opLamF2_row109,
    opLamF2_row110, opLamF2_row111, opLamF2_row112, opLamF2_row113, opLamF2_row114,
    opLamF2_row115, opLamF2_row116, opLamF2_row117, opLamF2_row118, opLamF2_row119,
    opLamF2_row120, opLamF2_row121, opLamF2_row122, opLamF2_row123, opLamF2_row124,
    opLamF2_row125, opLamF2_row126, opLamF2_row127, opLamF2_row128, opLamF2_row129,
    opLamF2_row130, opLamF2_row131, opLamF2_row132, opLamF2_row133, opLamF2_row134,
    opLamF2_row135, opLamF2_row136, opLamF2_row137, opLamF2_row138, opLamF2_row139,
    opLamF2_row140, opLamF2_row141, opLamF2_row142, opLamF2_row143, opLamF2_row144,
    opLamF2_row145, opLamF2_row146, opLamF2_row147, opLamF2_row148, opLamF2_row149]

end NavierStokes.Nonuniqueness.Exact.November
