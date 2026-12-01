/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamField

/-!
# The stored angular rows `100` to `149` of the family `4` of the fields

## Motivation

The literal `opLamF4` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `100` to `149` the rows of the program?

## The idea

The kernel computes each row `opLamFieldRow 4 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamF4_row100` to `opLamF4_row149`: one stored row each is the
  row of the program.
* `opLamF4_rows02`: the same for every row from `100` to `149`.

## Relations

`opLamF4` (`LamField.lean`); `opLamFieldRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `100` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row100 :
    slotLookup (224 * 601) 0 8 opLamF4 100 = opLamFieldRow 4 100 := by
  cega

/-- The stored row `101` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row101 :
    slotLookup (224 * 601) 0 8 opLamF4 101 = opLamFieldRow 4 101 := by
  cega

/-- The stored row `102` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row102 :
    slotLookup (224 * 601) 0 8 opLamF4 102 = opLamFieldRow 4 102 := by
  cega

/-- The stored row `103` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row103 :
    slotLookup (224 * 601) 0 8 opLamF4 103 = opLamFieldRow 4 103 := by
  cega

/-- The stored row `104` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row104 :
    slotLookup (224 * 601) 0 8 opLamF4 104 = opLamFieldRow 4 104 := by
  cega

/-- The stored row `105` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row105 :
    slotLookup (224 * 601) 0 8 opLamF4 105 = opLamFieldRow 4 105 := by
  cega

/-- The stored row `106` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row106 :
    slotLookup (224 * 601) 0 8 opLamF4 106 = opLamFieldRow 4 106 := by
  cega

/-- The stored row `107` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row107 :
    slotLookup (224 * 601) 0 8 opLamF4 107 = opLamFieldRow 4 107 := by
  cega

/-- The stored row `108` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row108 :
    slotLookup (224 * 601) 0 8 opLamF4 108 = opLamFieldRow 4 108 := by
  cega

/-- The stored row `109` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row109 :
    slotLookup (224 * 601) 0 8 opLamF4 109 = opLamFieldRow 4 109 := by
  cega

/-- The stored row `110` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row110 :
    slotLookup (224 * 601) 0 8 opLamF4 110 = opLamFieldRow 4 110 := by
  cega

/-- The stored row `111` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row111 :
    slotLookup (224 * 601) 0 8 opLamF4 111 = opLamFieldRow 4 111 := by
  cega

/-- The stored row `112` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row112 :
    slotLookup (224 * 601) 0 8 opLamF4 112 = opLamFieldRow 4 112 := by
  cega

/-- The stored row `113` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row113 :
    slotLookup (224 * 601) 0 8 opLamF4 113 = opLamFieldRow 4 113 := by
  cega

/-- The stored row `114` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row114 :
    slotLookup (224 * 601) 0 8 opLamF4 114 = opLamFieldRow 4 114 := by
  cega

/-- The stored row `115` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row115 :
    slotLookup (224 * 601) 0 8 opLamF4 115 = opLamFieldRow 4 115 := by
  cega

/-- The stored row `116` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row116 :
    slotLookup (224 * 601) 0 8 opLamF4 116 = opLamFieldRow 4 116 := by
  cega

/-- The stored row `117` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row117 :
    slotLookup (224 * 601) 0 8 opLamF4 117 = opLamFieldRow 4 117 := by
  cega

/-- The stored row `118` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row118 :
    slotLookup (224 * 601) 0 8 opLamF4 118 = opLamFieldRow 4 118 := by
  cega

/-- The stored row `119` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row119 :
    slotLookup (224 * 601) 0 8 opLamF4 119 = opLamFieldRow 4 119 := by
  cega

/-- The stored row `120` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row120 :
    slotLookup (224 * 601) 0 8 opLamF4 120 = opLamFieldRow 4 120 := by
  cega

/-- The stored row `121` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row121 :
    slotLookup (224 * 601) 0 8 opLamF4 121 = opLamFieldRow 4 121 := by
  cega

/-- The stored row `122` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row122 :
    slotLookup (224 * 601) 0 8 opLamF4 122 = opLamFieldRow 4 122 := by
  cega

/-- The stored row `123` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row123 :
    slotLookup (224 * 601) 0 8 opLamF4 123 = opLamFieldRow 4 123 := by
  cega

/-- The stored row `124` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row124 :
    slotLookup (224 * 601) 0 8 opLamF4 124 = opLamFieldRow 4 124 := by
  cega

/-- The stored row `125` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row125 :
    slotLookup (224 * 601) 0 8 opLamF4 125 = opLamFieldRow 4 125 := by
  cega

/-- The stored row `126` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row126 :
    slotLookup (224 * 601) 0 8 opLamF4 126 = opLamFieldRow 4 126 := by
  cega

/-- The stored row `127` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row127 :
    slotLookup (224 * 601) 0 8 opLamF4 127 = opLamFieldRow 4 127 := by
  cega

/-- The stored row `128` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row128 :
    slotLookup (224 * 601) 0 8 opLamF4 128 = opLamFieldRow 4 128 := by
  cega

/-- The stored row `129` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row129 :
    slotLookup (224 * 601) 0 8 opLamF4 129 = opLamFieldRow 4 129 := by
  cega

/-- The stored row `130` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row130 :
    slotLookup (224 * 601) 0 8 opLamF4 130 = opLamFieldRow 4 130 := by
  cega

/-- The stored row `131` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row131 :
    slotLookup (224 * 601) 0 8 opLamF4 131 = opLamFieldRow 4 131 := by
  cega

/-- The stored row `132` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row132 :
    slotLookup (224 * 601) 0 8 opLamF4 132 = opLamFieldRow 4 132 := by
  cega

/-- The stored row `133` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row133 :
    slotLookup (224 * 601) 0 8 opLamF4 133 = opLamFieldRow 4 133 := by
  cega

/-- The stored row `134` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row134 :
    slotLookup (224 * 601) 0 8 opLamF4 134 = opLamFieldRow 4 134 := by
  cega

/-- The stored row `135` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row135 :
    slotLookup (224 * 601) 0 8 opLamF4 135 = opLamFieldRow 4 135 := by
  cega

/-- The stored row `136` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row136 :
    slotLookup (224 * 601) 0 8 opLamF4 136 = opLamFieldRow 4 136 := by
  cega

/-- The stored row `137` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row137 :
    slotLookup (224 * 601) 0 8 opLamF4 137 = opLamFieldRow 4 137 := by
  cega

/-- The stored row `138` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row138 :
    slotLookup (224 * 601) 0 8 opLamF4 138 = opLamFieldRow 4 138 := by
  cega

/-- The stored row `139` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row139 :
    slotLookup (224 * 601) 0 8 opLamF4 139 = opLamFieldRow 4 139 := by
  cega

/-- The stored row `140` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row140 :
    slotLookup (224 * 601) 0 8 opLamF4 140 = opLamFieldRow 4 140 := by
  cega

/-- The stored row `141` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row141 :
    slotLookup (224 * 601) 0 8 opLamF4 141 = opLamFieldRow 4 141 := by
  cega

/-- The stored row `142` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row142 :
    slotLookup (224 * 601) 0 8 opLamF4 142 = opLamFieldRow 4 142 := by
  cega

/-- The stored row `143` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row143 :
    slotLookup (224 * 601) 0 8 opLamF4 143 = opLamFieldRow 4 143 := by
  cega

/-- The stored row `144` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row144 :
    slotLookup (224 * 601) 0 8 opLamF4 144 = opLamFieldRow 4 144 := by
  cega

/-- The stored row `145` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row145 :
    slotLookup (224 * 601) 0 8 opLamF4 145 = opLamFieldRow 4 145 := by
  cega

/-- The stored row `146` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row146 :
    slotLookup (224 * 601) 0 8 opLamF4 146 = opLamFieldRow 4 146 := by
  cega

/-- The stored row `147` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row147 :
    slotLookup (224 * 601) 0 8 opLamF4 147 = opLamFieldRow 4 147 := by
  cega

/-- The stored row `148` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row148 :
    slotLookup (224 * 601) 0 8 opLamF4 148 = opLamFieldRow 4 148 := by
  cega

/-- The stored row `149` of the family `4` of the fields is the row of the program. -/
theorem opLamF4_row149 :
    slotLookup (224 * 601) 0 8 opLamF4 149 = opLamFieldRow 4 149 := by
  cega

/-- The stored rows `100` to `149` of the family `4` of the fields are the rows of the
program. -/
theorem opLamF4_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 601) 0 8 opLamF4 l = opLamFieldRow 4 l := by
  interval_cases l
  exacts [opLamF4_row100, opLamF4_row101, opLamF4_row102, opLamF4_row103, opLamF4_row104,
    opLamF4_row105, opLamF4_row106, opLamF4_row107, opLamF4_row108, opLamF4_row109,
    opLamF4_row110, opLamF4_row111, opLamF4_row112, opLamF4_row113, opLamF4_row114,
    opLamF4_row115, opLamF4_row116, opLamF4_row117, opLamF4_row118, opLamF4_row119,
    opLamF4_row120, opLamF4_row121, opLamF4_row122, opLamF4_row123, opLamF4_row124,
    opLamF4_row125, opLamF4_row126, opLamF4_row127, opLamF4_row128, opLamF4_row129,
    opLamF4_row130, opLamF4_row131, opLamF4_row132, opLamF4_row133, opLamF4_row134,
    opLamF4_row135, opLamF4_row136, opLamF4_row137, opLamF4_row138, opLamF4_row139,
    opLamF4_row140, opLamF4_row141, opLamF4_row142, opLamF4_row143, opLamF4_row144,
    opLamF4_row145, opLamF4_row146, opLamF4_row147, opLamF4_row148, opLamF4_row149]

end NavierStokes.Nonuniqueness.Exact.November
