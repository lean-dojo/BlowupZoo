/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile1

/-!
# The stored angular rows `100` to `149` of the family `1` of the profile

## Motivation

The literal `opLamP1` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `100` to `149` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 1 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP1_row100` to `opLamP1_row149`: one stored row each is the
  row of the program.
* `opLamP1_rows02`: the same for every row from `100` to `149`.

## Relations

`opLamP1` (`LamProfile1.lean`); `opLamProfileRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `100` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row100 :
    slotLookup (224 * 1401) 0 9 opLamP1 100 = opLamProfileRow 1 100 := by
  cega

/-- The stored row `101` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row101 :
    slotLookup (224 * 1401) 0 9 opLamP1 101 = opLamProfileRow 1 101 := by
  cega

/-- The stored row `102` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row102 :
    slotLookup (224 * 1401) 0 9 opLamP1 102 = opLamProfileRow 1 102 := by
  cega

/-- The stored row `103` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row103 :
    slotLookup (224 * 1401) 0 9 opLamP1 103 = opLamProfileRow 1 103 := by
  cega

/-- The stored row `104` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row104 :
    slotLookup (224 * 1401) 0 9 opLamP1 104 = opLamProfileRow 1 104 := by
  cega

/-- The stored row `105` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row105 :
    slotLookup (224 * 1401) 0 9 opLamP1 105 = opLamProfileRow 1 105 := by
  cega

/-- The stored row `106` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row106 :
    slotLookup (224 * 1401) 0 9 opLamP1 106 = opLamProfileRow 1 106 := by
  cega

/-- The stored row `107` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row107 :
    slotLookup (224 * 1401) 0 9 opLamP1 107 = opLamProfileRow 1 107 := by
  cega

/-- The stored row `108` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row108 :
    slotLookup (224 * 1401) 0 9 opLamP1 108 = opLamProfileRow 1 108 := by
  cega

/-- The stored row `109` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row109 :
    slotLookup (224 * 1401) 0 9 opLamP1 109 = opLamProfileRow 1 109 := by
  cega

/-- The stored row `110` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row110 :
    slotLookup (224 * 1401) 0 9 opLamP1 110 = opLamProfileRow 1 110 := by
  cega

/-- The stored row `111` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row111 :
    slotLookup (224 * 1401) 0 9 opLamP1 111 = opLamProfileRow 1 111 := by
  cega

/-- The stored row `112` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row112 :
    slotLookup (224 * 1401) 0 9 opLamP1 112 = opLamProfileRow 1 112 := by
  cega

/-- The stored row `113` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row113 :
    slotLookup (224 * 1401) 0 9 opLamP1 113 = opLamProfileRow 1 113 := by
  cega

/-- The stored row `114` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row114 :
    slotLookup (224 * 1401) 0 9 opLamP1 114 = opLamProfileRow 1 114 := by
  cega

/-- The stored row `115` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row115 :
    slotLookup (224 * 1401) 0 9 opLamP1 115 = opLamProfileRow 1 115 := by
  cega

/-- The stored row `116` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row116 :
    slotLookup (224 * 1401) 0 9 opLamP1 116 = opLamProfileRow 1 116 := by
  cega

/-- The stored row `117` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row117 :
    slotLookup (224 * 1401) 0 9 opLamP1 117 = opLamProfileRow 1 117 := by
  cega

/-- The stored row `118` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row118 :
    slotLookup (224 * 1401) 0 9 opLamP1 118 = opLamProfileRow 1 118 := by
  cega

/-- The stored row `119` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row119 :
    slotLookup (224 * 1401) 0 9 opLamP1 119 = opLamProfileRow 1 119 := by
  cega

/-- The stored row `120` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row120 :
    slotLookup (224 * 1401) 0 9 opLamP1 120 = opLamProfileRow 1 120 := by
  cega

/-- The stored row `121` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row121 :
    slotLookup (224 * 1401) 0 9 opLamP1 121 = opLamProfileRow 1 121 := by
  cega

/-- The stored row `122` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row122 :
    slotLookup (224 * 1401) 0 9 opLamP1 122 = opLamProfileRow 1 122 := by
  cega

/-- The stored row `123` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row123 :
    slotLookup (224 * 1401) 0 9 opLamP1 123 = opLamProfileRow 1 123 := by
  cega

/-- The stored row `124` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row124 :
    slotLookup (224 * 1401) 0 9 opLamP1 124 = opLamProfileRow 1 124 := by
  cega

/-- The stored row `125` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row125 :
    slotLookup (224 * 1401) 0 9 opLamP1 125 = opLamProfileRow 1 125 := by
  cega

/-- The stored row `126` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row126 :
    slotLookup (224 * 1401) 0 9 opLamP1 126 = opLamProfileRow 1 126 := by
  cega

/-- The stored row `127` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row127 :
    slotLookup (224 * 1401) 0 9 opLamP1 127 = opLamProfileRow 1 127 := by
  cega

/-- The stored row `128` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row128 :
    slotLookup (224 * 1401) 0 9 opLamP1 128 = opLamProfileRow 1 128 := by
  cega

/-- The stored row `129` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row129 :
    slotLookup (224 * 1401) 0 9 opLamP1 129 = opLamProfileRow 1 129 := by
  cega

/-- The stored row `130` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row130 :
    slotLookup (224 * 1401) 0 9 opLamP1 130 = opLamProfileRow 1 130 := by
  cega

/-- The stored row `131` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row131 :
    slotLookup (224 * 1401) 0 9 opLamP1 131 = opLamProfileRow 1 131 := by
  cega

/-- The stored row `132` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row132 :
    slotLookup (224 * 1401) 0 9 opLamP1 132 = opLamProfileRow 1 132 := by
  cega

/-- The stored row `133` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row133 :
    slotLookup (224 * 1401) 0 9 opLamP1 133 = opLamProfileRow 1 133 := by
  cega

/-- The stored row `134` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row134 :
    slotLookup (224 * 1401) 0 9 opLamP1 134 = opLamProfileRow 1 134 := by
  cega

/-- The stored row `135` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row135 :
    slotLookup (224 * 1401) 0 9 opLamP1 135 = opLamProfileRow 1 135 := by
  cega

/-- The stored row `136` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row136 :
    slotLookup (224 * 1401) 0 9 opLamP1 136 = opLamProfileRow 1 136 := by
  cega

/-- The stored row `137` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row137 :
    slotLookup (224 * 1401) 0 9 opLamP1 137 = opLamProfileRow 1 137 := by
  cega

/-- The stored row `138` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row138 :
    slotLookup (224 * 1401) 0 9 opLamP1 138 = opLamProfileRow 1 138 := by
  cega

/-- The stored row `139` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row139 :
    slotLookup (224 * 1401) 0 9 opLamP1 139 = opLamProfileRow 1 139 := by
  cega

/-- The stored row `140` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row140 :
    slotLookup (224 * 1401) 0 9 opLamP1 140 = opLamProfileRow 1 140 := by
  cega

/-- The stored row `141` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row141 :
    slotLookup (224 * 1401) 0 9 opLamP1 141 = opLamProfileRow 1 141 := by
  cega

/-- The stored row `142` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row142 :
    slotLookup (224 * 1401) 0 9 opLamP1 142 = opLamProfileRow 1 142 := by
  cega

/-- The stored row `143` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row143 :
    slotLookup (224 * 1401) 0 9 opLamP1 143 = opLamProfileRow 1 143 := by
  cega

/-- The stored row `144` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row144 :
    slotLookup (224 * 1401) 0 9 opLamP1 144 = opLamProfileRow 1 144 := by
  cega

/-- The stored row `145` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row145 :
    slotLookup (224 * 1401) 0 9 opLamP1 145 = opLamProfileRow 1 145 := by
  cega

/-- The stored row `146` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row146 :
    slotLookup (224 * 1401) 0 9 opLamP1 146 = opLamProfileRow 1 146 := by
  cega

/-- The stored row `147` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row147 :
    slotLookup (224 * 1401) 0 9 opLamP1 147 = opLamProfileRow 1 147 := by
  cega

/-- The stored row `148` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row148 :
    slotLookup (224 * 1401) 0 9 opLamP1 148 = opLamProfileRow 1 148 := by
  cega

/-- The stored row `149` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row149 :
    slotLookup (224 * 1401) 0 9 opLamP1 149 = opLamProfileRow 1 149 := by
  cega

/-- The stored rows `100` to `149` of the family `1` of the profile are the rows of the
program. -/
theorem opLamP1_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 1401) 0 9 opLamP1 l = opLamProfileRow 1 l := by
  interval_cases l
  exacts [opLamP1_row100, opLamP1_row101, opLamP1_row102, opLamP1_row103, opLamP1_row104,
    opLamP1_row105, opLamP1_row106, opLamP1_row107, opLamP1_row108, opLamP1_row109,
    opLamP1_row110, opLamP1_row111, opLamP1_row112, opLamP1_row113, opLamP1_row114,
    opLamP1_row115, opLamP1_row116, opLamP1_row117, opLamP1_row118, opLamP1_row119,
    opLamP1_row120, opLamP1_row121, opLamP1_row122, opLamP1_row123, opLamP1_row124,
    opLamP1_row125, opLamP1_row126, opLamP1_row127, opLamP1_row128, opLamP1_row129,
    opLamP1_row130, opLamP1_row131, opLamP1_row132, opLamP1_row133, opLamP1_row134,
    opLamP1_row135, opLamP1_row136, opLamP1_row137, opLamP1_row138, opLamP1_row139,
    opLamP1_row140, opLamP1_row141, opLamP1_row142, opLamP1_row143, opLamP1_row144,
    opLamP1_row145, opLamP1_row146, opLamP1_row147, opLamP1_row148, opLamP1_row149]

end NavierStokes.Nonuniqueness.Exact.November
