/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile0

/-!
# The stored angular rows `100` to `149` of the family `0` of the profile

## Motivation

The literal `opLamP0` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `100` to `149` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 0 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP0_row100` to `opLamP0_row149`: one stored row each is the
  row of the program.
* `opLamP0_rows02`: the same for every row from `100` to `149`.

## Relations

`opLamP0` (`LamProfile0.lean`); `opLamProfileRow`
(`Exact/InverseResidual/NovemberOperator.lean`). `LamRows.lean` collects the blocks.

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part
of this family.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The stored row `100` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row100 :
    slotLookup (224 * 1401) 0 9 opLamP0 100 = opLamProfileRow 0 100 := by
  cega

/-- The stored row `101` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row101 :
    slotLookup (224 * 1401) 0 9 opLamP0 101 = opLamProfileRow 0 101 := by
  cega

/-- The stored row `102` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row102 :
    slotLookup (224 * 1401) 0 9 opLamP0 102 = opLamProfileRow 0 102 := by
  cega

/-- The stored row `103` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row103 :
    slotLookup (224 * 1401) 0 9 opLamP0 103 = opLamProfileRow 0 103 := by
  cega

/-- The stored row `104` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row104 :
    slotLookup (224 * 1401) 0 9 opLamP0 104 = opLamProfileRow 0 104 := by
  cega

/-- The stored row `105` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row105 :
    slotLookup (224 * 1401) 0 9 opLamP0 105 = opLamProfileRow 0 105 := by
  cega

/-- The stored row `106` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row106 :
    slotLookup (224 * 1401) 0 9 opLamP0 106 = opLamProfileRow 0 106 := by
  cega

/-- The stored row `107` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row107 :
    slotLookup (224 * 1401) 0 9 opLamP0 107 = opLamProfileRow 0 107 := by
  cega

/-- The stored row `108` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row108 :
    slotLookup (224 * 1401) 0 9 opLamP0 108 = opLamProfileRow 0 108 := by
  cega

/-- The stored row `109` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row109 :
    slotLookup (224 * 1401) 0 9 opLamP0 109 = opLamProfileRow 0 109 := by
  cega

/-- The stored row `110` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row110 :
    slotLookup (224 * 1401) 0 9 opLamP0 110 = opLamProfileRow 0 110 := by
  cega

/-- The stored row `111` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row111 :
    slotLookup (224 * 1401) 0 9 opLamP0 111 = opLamProfileRow 0 111 := by
  cega

/-- The stored row `112` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row112 :
    slotLookup (224 * 1401) 0 9 opLamP0 112 = opLamProfileRow 0 112 := by
  cega

/-- The stored row `113` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row113 :
    slotLookup (224 * 1401) 0 9 opLamP0 113 = opLamProfileRow 0 113 := by
  cega

/-- The stored row `114` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row114 :
    slotLookup (224 * 1401) 0 9 opLamP0 114 = opLamProfileRow 0 114 := by
  cega

/-- The stored row `115` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row115 :
    slotLookup (224 * 1401) 0 9 opLamP0 115 = opLamProfileRow 0 115 := by
  cega

/-- The stored row `116` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row116 :
    slotLookup (224 * 1401) 0 9 opLamP0 116 = opLamProfileRow 0 116 := by
  cega

/-- The stored row `117` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row117 :
    slotLookup (224 * 1401) 0 9 opLamP0 117 = opLamProfileRow 0 117 := by
  cega

/-- The stored row `118` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row118 :
    slotLookup (224 * 1401) 0 9 opLamP0 118 = opLamProfileRow 0 118 := by
  cega

/-- The stored row `119` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row119 :
    slotLookup (224 * 1401) 0 9 opLamP0 119 = opLamProfileRow 0 119 := by
  cega

/-- The stored row `120` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row120 :
    slotLookup (224 * 1401) 0 9 opLamP0 120 = opLamProfileRow 0 120 := by
  cega

/-- The stored row `121` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row121 :
    slotLookup (224 * 1401) 0 9 opLamP0 121 = opLamProfileRow 0 121 := by
  cega

/-- The stored row `122` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row122 :
    slotLookup (224 * 1401) 0 9 opLamP0 122 = opLamProfileRow 0 122 := by
  cega

/-- The stored row `123` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row123 :
    slotLookup (224 * 1401) 0 9 opLamP0 123 = opLamProfileRow 0 123 := by
  cega

/-- The stored row `124` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row124 :
    slotLookup (224 * 1401) 0 9 opLamP0 124 = opLamProfileRow 0 124 := by
  cega

/-- The stored row `125` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row125 :
    slotLookup (224 * 1401) 0 9 opLamP0 125 = opLamProfileRow 0 125 := by
  cega

/-- The stored row `126` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row126 :
    slotLookup (224 * 1401) 0 9 opLamP0 126 = opLamProfileRow 0 126 := by
  cega

/-- The stored row `127` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row127 :
    slotLookup (224 * 1401) 0 9 opLamP0 127 = opLamProfileRow 0 127 := by
  cega

/-- The stored row `128` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row128 :
    slotLookup (224 * 1401) 0 9 opLamP0 128 = opLamProfileRow 0 128 := by
  cega

/-- The stored row `129` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row129 :
    slotLookup (224 * 1401) 0 9 opLamP0 129 = opLamProfileRow 0 129 := by
  cega

/-- The stored row `130` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row130 :
    slotLookup (224 * 1401) 0 9 opLamP0 130 = opLamProfileRow 0 130 := by
  cega

/-- The stored row `131` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row131 :
    slotLookup (224 * 1401) 0 9 opLamP0 131 = opLamProfileRow 0 131 := by
  cega

/-- The stored row `132` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row132 :
    slotLookup (224 * 1401) 0 9 opLamP0 132 = opLamProfileRow 0 132 := by
  cega

/-- The stored row `133` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row133 :
    slotLookup (224 * 1401) 0 9 opLamP0 133 = opLamProfileRow 0 133 := by
  cega

/-- The stored row `134` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row134 :
    slotLookup (224 * 1401) 0 9 opLamP0 134 = opLamProfileRow 0 134 := by
  cega

/-- The stored row `135` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row135 :
    slotLookup (224 * 1401) 0 9 opLamP0 135 = opLamProfileRow 0 135 := by
  cega

/-- The stored row `136` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row136 :
    slotLookup (224 * 1401) 0 9 opLamP0 136 = opLamProfileRow 0 136 := by
  cega

/-- The stored row `137` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row137 :
    slotLookup (224 * 1401) 0 9 opLamP0 137 = opLamProfileRow 0 137 := by
  cega

/-- The stored row `138` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row138 :
    slotLookup (224 * 1401) 0 9 opLamP0 138 = opLamProfileRow 0 138 := by
  cega

/-- The stored row `139` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row139 :
    slotLookup (224 * 1401) 0 9 opLamP0 139 = opLamProfileRow 0 139 := by
  cega

/-- The stored row `140` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row140 :
    slotLookup (224 * 1401) 0 9 opLamP0 140 = opLamProfileRow 0 140 := by
  cega

/-- The stored row `141` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row141 :
    slotLookup (224 * 1401) 0 9 opLamP0 141 = opLamProfileRow 0 141 := by
  cega

/-- The stored row `142` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row142 :
    slotLookup (224 * 1401) 0 9 opLamP0 142 = opLamProfileRow 0 142 := by
  cega

/-- The stored row `143` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row143 :
    slotLookup (224 * 1401) 0 9 opLamP0 143 = opLamProfileRow 0 143 := by
  cega

/-- The stored row `144` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row144 :
    slotLookup (224 * 1401) 0 9 opLamP0 144 = opLamProfileRow 0 144 := by
  cega

/-- The stored row `145` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row145 :
    slotLookup (224 * 1401) 0 9 opLamP0 145 = opLamProfileRow 0 145 := by
  cega

/-- The stored row `146` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row146 :
    slotLookup (224 * 1401) 0 9 opLamP0 146 = opLamProfileRow 0 146 := by
  cega

/-- The stored row `147` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row147 :
    slotLookup (224 * 1401) 0 9 opLamP0 147 = opLamProfileRow 0 147 := by
  cega

/-- The stored row `148` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row148 :
    slotLookup (224 * 1401) 0 9 opLamP0 148 = opLamProfileRow 0 148 := by
  cega

/-- The stored row `149` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row149 :
    slotLookup (224 * 1401) 0 9 opLamP0 149 = opLamProfileRow 0 149 := by
  cega

/-- The stored rows `100` to `149` of the family `0` of the profile are the rows of the
program. -/
theorem opLamP0_rows02 {l : ℕ} (h0 : 100 ≤ l) (h1 : l < 150) :
    slotLookup (224 * 1401) 0 9 opLamP0 l = opLamProfileRow 0 l := by
  interval_cases l
  exacts [opLamP0_row100, opLamP0_row101, opLamP0_row102, opLamP0_row103, opLamP0_row104,
    opLamP0_row105, opLamP0_row106, opLamP0_row107, opLamP0_row108, opLamP0_row109,
    opLamP0_row110, opLamP0_row111, opLamP0_row112, opLamP0_row113, opLamP0_row114,
    opLamP0_row115, opLamP0_row116, opLamP0_row117, opLamP0_row118, opLamP0_row119,
    opLamP0_row120, opLamP0_row121, opLamP0_row122, opLamP0_row123, opLamP0_row124,
    opLamP0_row125, opLamP0_row126, opLamP0_row127, opLamP0_row128, opLamP0_row129,
    opLamP0_row130, opLamP0_row131, opLamP0_row132, opLamP0_row133, opLamP0_row134,
    opLamP0_row135, opLamP0_row136, opLamP0_row137, opLamP0_row138, opLamP0_row139,
    opLamP0_row140, opLamP0_row141, opLamP0_row142, opLamP0_row143, opLamP0_row144,
    opLamP0_row145, opLamP0_row146, opLamP0_row147, opLamP0_row148, opLamP0_row149]

end NavierStokes.Nonuniqueness.Exact.November
