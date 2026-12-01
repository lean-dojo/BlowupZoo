/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile2

/-!
# The stored angular rows `100` to `149` of the family `2` of the profile

## Motivation

The literal `opLamP2` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `100` to `149` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 2 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP2_row100` to `opLamP2_row149`: one stored row each is the
  row of the program.
* `opLamP2_rows02`: the same for every row from `100` to `149`.

## Relations

`opLamP2` (`LamProfile2.lean`); `opLamProfileRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `100` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row100 :
    slotLookup (224 * 1401) 0 9 opLamP2 100 = opLamProfileRow 2 100 := by
  cega

/-- The stored row `101` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row101 :
    slotLookup (224 * 1401) 0 9 opLamP2 101 = opLamProfileRow 2 101 := by
  cega

/-- The stored row `102` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row102 :
    slotLookup (224 * 1401) 0 9 opLamP2 102 = opLamProfileRow 2 102 := by
  cega

/-- The stored row `103` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row103 :
    slotLookup (224 * 1401) 0 9 opLamP2 103 = opLamProfileRow 2 103 := by
  cega

/-- The stored row `104` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row104 :
    slotLookup (224 * 1401) 0 9 opLamP2 104 = opLamProfileRow 2 104 := by
  cega

/-- The stored row `105` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row105 :
    slotLookup (224 * 1401) 0 9 opLamP2 105 = opLamProfileRow 2 105 := by
  cega

/-- The stored row `106` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row106 :
    slotLookup (224 * 1401) 0 9 opLamP2 106 = opLamProfileRow 2 106 := by
  cega

/-- The stored row `107` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row107 :
    slotLookup (224 * 1401) 0 9 opLamP2 107 = opLamProfileRow 2 107 := by
  cega

/-- The stored row `108` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row108 :
    slotLookup (224 * 1401) 0 9 opLamP2 108 = opLamProfileRow 2 108 := by
  cega

/-- The stored row `109` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row109 :
    slotLookup (224 * 1401) 0 9 opLamP2 109 = opLamProfileRow 2 109 := by
  cega

/-- The stored row `110` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row110 :
    slotLookup (224 * 1401) 0 9 opLamP2 110 = opLamProfileRow 2 110 := by
  cega

/-- The stored row `111` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row111 :
    slotLookup (224 * 1401) 0 9 opLamP2 111 = opLamProfileRow 2 111 := by
  cega

/-- The stored row `112` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row112 :
    slotLookup (224 * 1401) 0 9 opLamP2 112 = opLamProfileRow 2 112 := by
  cega

/-- The stored row `113` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row113 :
    slotLookup (224 * 1401) 0 9 opLamP2 113 = opLamProfileRow 2 113 := by
  cega

/-- The stored row `114` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row114 :
    slotLookup (224 * 1401) 0 9 opLamP2 114 = opLamProfileRow 2 114 := by
  cega

/-- The stored row `115` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row115 :
    slotLookup (224 * 1401) 0 9 opLamP2 115 = opLamProfileRow 2 115 := by
  cega

/-- The stored row `116` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row116 :
    slotLookup (224 * 1401) 0 9 opLamP2 116 = opLamProfileRow 2 116 := by
  cega

/-- The stored row `117` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row117 :
    slotLookup (224 * 1401) 0 9 opLamP2 117 = opLamProfileRow 2 117 := by
  cega

/-- The stored row `118` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row118 :
    slotLookup (224 * 1401) 0 9 opLamP2 118 = opLamProfileRow 2 118 := by
  cega

/-- The stored row `119` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row119 :
    slotLookup (224 * 1401) 0 9 opLamP2 119 = opLamProfileRow 2 119 := by
  cega

/-- The stored row `120` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row120 :
    slotLookup (224 * 1401) 0 9 opLamP2 120 = opLamProfileRow 2 120 := by
  cega

/-- The stored row `121` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row121 :
    slotLookup (224 * 1401) 0 9 opLamP2 121 = opLamProfileRow 2 121 := by
  cega

/-- The stored row `122` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row122 :
    slotLookup (224 * 1401) 0 9 opLamP2 122 = opLamProfileRow 2 122 := by
  cega

/-- The stored row `123` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row123 :
    slotLookup (224 * 1401) 0 9 opLamP2 123 = opLamProfileRow 2 123 := by
  cega

/-- The stored row `124` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row124 :
    slotLookup (224 * 1401) 0 9 opLamP2 124 = opLamProfileRow 2 124 := by
  cega

/-- The stored row `125` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row125 :
    slotLookup (224 * 1401) 0 9 opLamP2 125 = opLamProfileRow 2 125 := by
  cega

/-- The stored row `126` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row126 :
    slotLookup (224 * 1401) 0 9 opLamP2 126 = opLamProfileRow 2 126 := by
  cega

/-- The stored row `127` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row127 :
    slotLookup (224 * 1401) 0 9 opLamP2 127 = opLamProfileRow 2 127 := by
  cega

/-- The stored row `128` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row128 :
    slotLookup (224 * 1401) 0 9 opLamP2 128 = opLamProfileRow 2 128 := by
  cega

/-- The stored row `129` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row129 :
    slotLookup (224 * 1401) 0 9 opLamP2 129 = opLamProfileRow 2 129 := by
  cega

/-- The stored row `130` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row130 :
    slotLookup (224 * 1401) 0 9 opLamP2 130 = opLamProfileRow 2 130 := by
  cega

/-- The stored row `131` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row131 :
    slotLookup (224 * 1401) 0 9 opLamP2 131 = opLamProfileRow 2 131 := by
  cega

/-- The stored row `132` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row132 :
    slotLookup (224 * 1401) 0 9 opLamP2 132 = opLamProfileRow 2 132 := by
  cega

/-- The stored row `133` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row133 :
    slotLookup (224 * 1401) 0 9 opLamP2 133 = opLamProfileRow 2 133 := by
  cega

/-- The stored row `134` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row134 :
    slotLookup (224 * 1401) 0 9 opLamP2 134 = opLamProfileRow 2 134 := by
  cega

/-- The stored row `135` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row135 :
    slotLookup (224 * 1401) 0 9 opLamP2 135 = opLamProfileRow 2 135 := by
  cega

/-- The stored row `136` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row136 :
    slotLookup (224 * 1401) 0 9 opLamP2 136 = opLamProfileRow 2 136 := by
  cega

/-- The stored row `137` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row137 :
    slotLookup (224 * 1401) 0 9 opLamP2 137 = opLamProfileRow 2 137 := by
  cega

/-- The stored row `138` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row138 :
    slotLookup (224 * 1401) 0 9 opLamP2 138 = opLamProfileRow 2 138 := by
  cega

/-- The stored row `139` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row139 :
    slotLookup (224 * 1401) 0 9 opLamP2 139 = opLamProfileRow 2 139 := by
  cega

/-- The stored row `140` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row140 :
    slotLookup (224 * 1401) 0 9 opLamP2 140 = opLamProfileRow 2 140 := by
  cega

/-- The stored row `141` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row141 :
    slotLookup (224 * 1401) 0 9 opLamP2 141 = opLamProfileRow 2 141 := by
  cega

/-- The stored row `142` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row142 :
    slotLookup (224 * 1401) 0 9 opLamP2 142 = opLamProfileRow 2 142 := by
  cega

/-- The stored row `143` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row143 :
    slotLookup (224 * 1401) 0 9 opLamP2 143 = opLamProfileRow 2 143 := by
  cega

/-- The stored row `144` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row144 :
    slotLookup (224 * 1401) 0 9 opLamP2 144 = opLamProfileRow 2 144 := by
  cega

/-- The stored row `145` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row145 :
    slotLookup (224 * 1401) 0 9 opLamP2 145 = opLamProfileRow 2 145 := by
  cega

/-- The stored row `146` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row146 :
    slotLookup (224 * 1401) 0 9 opLamP2 146 = opLamProfileRow 2 146 := by
  cega

/-- The stored row `147` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row147 :
    slotLookup (224 * 1401) 0 9 opLamP2 147 = opLamProfileRow 2 147 := by
  cega

/-- The stored row `148` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row148 :
    slotLookup (224 * 1401) 0 9 opLamP2 148 = opLamProfileRow 2 148 := by
  cega

/-- The stored row `149` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row149 :
    slotLookup (224 * 1401) 0 9 opLamP2 149 = opLamProfileRow 2 149 := by
  cega

/-- The stored rows `100` to `149` of the family `2` of the profile are the rows of the
program. -/
theorem opLamP2_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 1401) 0 9 opLamP2 l = opLamProfileRow 2 l := by
  interval_cases l
  exacts [opLamP2_row100, opLamP2_row101, opLamP2_row102, opLamP2_row103, opLamP2_row104,
    opLamP2_row105, opLamP2_row106, opLamP2_row107, opLamP2_row108, opLamP2_row109,
    opLamP2_row110, opLamP2_row111, opLamP2_row112, opLamP2_row113, opLamP2_row114,
    opLamP2_row115, opLamP2_row116, opLamP2_row117, opLamP2_row118, opLamP2_row119,
    opLamP2_row120, opLamP2_row121, opLamP2_row122, opLamP2_row123, opLamP2_row124,
    opLamP2_row125, opLamP2_row126, opLamP2_row127, opLamP2_row128, opLamP2_row129,
    opLamP2_row130, opLamP2_row131, opLamP2_row132, opLamP2_row133, opLamP2_row134,
    opLamP2_row135, opLamP2_row136, opLamP2_row137, opLamP2_row138, opLamP2_row139,
    opLamP2_row140, opLamP2_row141, opLamP2_row142, opLamP2_row143, opLamP2_row144,
    opLamP2_row145, opLamP2_row146, opLamP2_row147, opLamP2_row148, opLamP2_row149]

end NavierStokes.Nonuniqueness.Exact.November
