/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile3

/-!
# The stored angular rows `100` to `149` of the family `3` of the profile

## Motivation

The literal `opLamP3` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `100` to `149` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 3 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP3_row100` to `opLamP3_row149`: one stored row each is the
  row of the program.
* `opLamP3_rows02`: the same for every row from `100` to `149`.

## Relations

`opLamP3` (`LamProfile3.lean`); `opLamProfileRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `100` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row100 :
    slotLookup (224 * 1401) 0 9 opLamP3 100 = opLamProfileRow 3 100 := by
  cega

/-- The stored row `101` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row101 :
    slotLookup (224 * 1401) 0 9 opLamP3 101 = opLamProfileRow 3 101 := by
  cega

/-- The stored row `102` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row102 :
    slotLookup (224 * 1401) 0 9 opLamP3 102 = opLamProfileRow 3 102 := by
  cega

/-- The stored row `103` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row103 :
    slotLookup (224 * 1401) 0 9 opLamP3 103 = opLamProfileRow 3 103 := by
  cega

/-- The stored row `104` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row104 :
    slotLookup (224 * 1401) 0 9 opLamP3 104 = opLamProfileRow 3 104 := by
  cega

/-- The stored row `105` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row105 :
    slotLookup (224 * 1401) 0 9 opLamP3 105 = opLamProfileRow 3 105 := by
  cega

/-- The stored row `106` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row106 :
    slotLookup (224 * 1401) 0 9 opLamP3 106 = opLamProfileRow 3 106 := by
  cega

/-- The stored row `107` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row107 :
    slotLookup (224 * 1401) 0 9 opLamP3 107 = opLamProfileRow 3 107 := by
  cega

/-- The stored row `108` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row108 :
    slotLookup (224 * 1401) 0 9 opLamP3 108 = opLamProfileRow 3 108 := by
  cega

/-- The stored row `109` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row109 :
    slotLookup (224 * 1401) 0 9 opLamP3 109 = opLamProfileRow 3 109 := by
  cega

/-- The stored row `110` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row110 :
    slotLookup (224 * 1401) 0 9 opLamP3 110 = opLamProfileRow 3 110 := by
  cega

/-- The stored row `111` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row111 :
    slotLookup (224 * 1401) 0 9 opLamP3 111 = opLamProfileRow 3 111 := by
  cega

/-- The stored row `112` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row112 :
    slotLookup (224 * 1401) 0 9 opLamP3 112 = opLamProfileRow 3 112 := by
  cega

/-- The stored row `113` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row113 :
    slotLookup (224 * 1401) 0 9 opLamP3 113 = opLamProfileRow 3 113 := by
  cega

/-- The stored row `114` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row114 :
    slotLookup (224 * 1401) 0 9 opLamP3 114 = opLamProfileRow 3 114 := by
  cega

/-- The stored row `115` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row115 :
    slotLookup (224 * 1401) 0 9 opLamP3 115 = opLamProfileRow 3 115 := by
  cega

/-- The stored row `116` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row116 :
    slotLookup (224 * 1401) 0 9 opLamP3 116 = opLamProfileRow 3 116 := by
  cega

/-- The stored row `117` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row117 :
    slotLookup (224 * 1401) 0 9 opLamP3 117 = opLamProfileRow 3 117 := by
  cega

/-- The stored row `118` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row118 :
    slotLookup (224 * 1401) 0 9 opLamP3 118 = opLamProfileRow 3 118 := by
  cega

/-- The stored row `119` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row119 :
    slotLookup (224 * 1401) 0 9 opLamP3 119 = opLamProfileRow 3 119 := by
  cega

/-- The stored row `120` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row120 :
    slotLookup (224 * 1401) 0 9 opLamP3 120 = opLamProfileRow 3 120 := by
  cega

/-- The stored row `121` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row121 :
    slotLookup (224 * 1401) 0 9 opLamP3 121 = opLamProfileRow 3 121 := by
  cega

/-- The stored row `122` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row122 :
    slotLookup (224 * 1401) 0 9 opLamP3 122 = opLamProfileRow 3 122 := by
  cega

/-- The stored row `123` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row123 :
    slotLookup (224 * 1401) 0 9 opLamP3 123 = opLamProfileRow 3 123 := by
  cega

/-- The stored row `124` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row124 :
    slotLookup (224 * 1401) 0 9 opLamP3 124 = opLamProfileRow 3 124 := by
  cega

/-- The stored row `125` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row125 :
    slotLookup (224 * 1401) 0 9 opLamP3 125 = opLamProfileRow 3 125 := by
  cega

/-- The stored row `126` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row126 :
    slotLookup (224 * 1401) 0 9 opLamP3 126 = opLamProfileRow 3 126 := by
  cega

/-- The stored row `127` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row127 :
    slotLookup (224 * 1401) 0 9 opLamP3 127 = opLamProfileRow 3 127 := by
  cega

/-- The stored row `128` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row128 :
    slotLookup (224 * 1401) 0 9 opLamP3 128 = opLamProfileRow 3 128 := by
  cega

/-- The stored row `129` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row129 :
    slotLookup (224 * 1401) 0 9 opLamP3 129 = opLamProfileRow 3 129 := by
  cega

/-- The stored row `130` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row130 :
    slotLookup (224 * 1401) 0 9 opLamP3 130 = opLamProfileRow 3 130 := by
  cega

/-- The stored row `131` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row131 :
    slotLookup (224 * 1401) 0 9 opLamP3 131 = opLamProfileRow 3 131 := by
  cega

/-- The stored row `132` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row132 :
    slotLookup (224 * 1401) 0 9 opLamP3 132 = opLamProfileRow 3 132 := by
  cega

/-- The stored row `133` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row133 :
    slotLookup (224 * 1401) 0 9 opLamP3 133 = opLamProfileRow 3 133 := by
  cega

/-- The stored row `134` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row134 :
    slotLookup (224 * 1401) 0 9 opLamP3 134 = opLamProfileRow 3 134 := by
  cega

/-- The stored row `135` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row135 :
    slotLookup (224 * 1401) 0 9 opLamP3 135 = opLamProfileRow 3 135 := by
  cega

/-- The stored row `136` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row136 :
    slotLookup (224 * 1401) 0 9 opLamP3 136 = opLamProfileRow 3 136 := by
  cega

/-- The stored row `137` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row137 :
    slotLookup (224 * 1401) 0 9 opLamP3 137 = opLamProfileRow 3 137 := by
  cega

/-- The stored row `138` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row138 :
    slotLookup (224 * 1401) 0 9 opLamP3 138 = opLamProfileRow 3 138 := by
  cega

/-- The stored row `139` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row139 :
    slotLookup (224 * 1401) 0 9 opLamP3 139 = opLamProfileRow 3 139 := by
  cega

/-- The stored row `140` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row140 :
    slotLookup (224 * 1401) 0 9 opLamP3 140 = opLamProfileRow 3 140 := by
  cega

/-- The stored row `141` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row141 :
    slotLookup (224 * 1401) 0 9 opLamP3 141 = opLamProfileRow 3 141 := by
  cega

/-- The stored row `142` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row142 :
    slotLookup (224 * 1401) 0 9 opLamP3 142 = opLamProfileRow 3 142 := by
  cega

/-- The stored row `143` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row143 :
    slotLookup (224 * 1401) 0 9 opLamP3 143 = opLamProfileRow 3 143 := by
  cega

/-- The stored row `144` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row144 :
    slotLookup (224 * 1401) 0 9 opLamP3 144 = opLamProfileRow 3 144 := by
  cega

/-- The stored row `145` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row145 :
    slotLookup (224 * 1401) 0 9 opLamP3 145 = opLamProfileRow 3 145 := by
  cega

/-- The stored row `146` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row146 :
    slotLookup (224 * 1401) 0 9 opLamP3 146 = opLamProfileRow 3 146 := by
  cega

/-- The stored row `147` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row147 :
    slotLookup (224 * 1401) 0 9 opLamP3 147 = opLamProfileRow 3 147 := by
  cega

/-- The stored row `148` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row148 :
    slotLookup (224 * 1401) 0 9 opLamP3 148 = opLamProfileRow 3 148 := by
  cega

/-- The stored row `149` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row149 :
    slotLookup (224 * 1401) 0 9 opLamP3 149 = opLamProfileRow 3 149 := by
  cega

/-- The stored rows `100` to `149` of the family `3` of the profile are the rows of the
program. -/
theorem opLamP3_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 1401) 0 9 opLamP3 l = opLamProfileRow 3 l := by
  interval_cases l
  exacts [opLamP3_row100, opLamP3_row101, opLamP3_row102, opLamP3_row103, opLamP3_row104,
    opLamP3_row105, opLamP3_row106, opLamP3_row107, opLamP3_row108, opLamP3_row109,
    opLamP3_row110, opLamP3_row111, opLamP3_row112, opLamP3_row113, opLamP3_row114,
    opLamP3_row115, opLamP3_row116, opLamP3_row117, opLamP3_row118, opLamP3_row119,
    opLamP3_row120, opLamP3_row121, opLamP3_row122, opLamP3_row123, opLamP3_row124,
    opLamP3_row125, opLamP3_row126, opLamP3_row127, opLamP3_row128, opLamP3_row129,
    opLamP3_row130, opLamP3_row131, opLamP3_row132, opLamP3_row133, opLamP3_row134,
    opLamP3_row135, opLamP3_row136, opLamP3_row137, opLamP3_row138, opLamP3_row139,
    opLamP3_row140, opLamP3_row141, opLamP3_row142, opLamP3_row143, opLamP3_row144,
    opLamP3_row145, opLamP3_row146, opLamP3_row147, opLamP3_row148, opLamP3_row149]

end NavierStokes.Nonuniqueness.Exact.November
