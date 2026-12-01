/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile2

/-!
# The stored angular rows `200` to `249` of the family `2` of the profile

## Motivation

The literal `opLamP2` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `200` to `249` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 2 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP2_row200` to `opLamP2_row249`: one stored row each is the
  row of the program.
* `opLamP2_rows04`: the same for every row from `200` to `249`.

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

/-- The stored row `200` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row200 :
    slotLookup (224 * 1401) 0 9 opLamP2 200 = opLamProfileRow 2 200 := by
  cega

/-- The stored row `201` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row201 :
    slotLookup (224 * 1401) 0 9 opLamP2 201 = opLamProfileRow 2 201 := by
  cega

/-- The stored row `202` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row202 :
    slotLookup (224 * 1401) 0 9 opLamP2 202 = opLamProfileRow 2 202 := by
  cega

/-- The stored row `203` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row203 :
    slotLookup (224 * 1401) 0 9 opLamP2 203 = opLamProfileRow 2 203 := by
  cega

/-- The stored row `204` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row204 :
    slotLookup (224 * 1401) 0 9 opLamP2 204 = opLamProfileRow 2 204 := by
  cega

/-- The stored row `205` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row205 :
    slotLookup (224 * 1401) 0 9 opLamP2 205 = opLamProfileRow 2 205 := by
  cega

/-- The stored row `206` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row206 :
    slotLookup (224 * 1401) 0 9 opLamP2 206 = opLamProfileRow 2 206 := by
  cega

/-- The stored row `207` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row207 :
    slotLookup (224 * 1401) 0 9 opLamP2 207 = opLamProfileRow 2 207 := by
  cega

/-- The stored row `208` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row208 :
    slotLookup (224 * 1401) 0 9 opLamP2 208 = opLamProfileRow 2 208 := by
  cega

/-- The stored row `209` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row209 :
    slotLookup (224 * 1401) 0 9 opLamP2 209 = opLamProfileRow 2 209 := by
  cega

/-- The stored row `210` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row210 :
    slotLookup (224 * 1401) 0 9 opLamP2 210 = opLamProfileRow 2 210 := by
  cega

/-- The stored row `211` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row211 :
    slotLookup (224 * 1401) 0 9 opLamP2 211 = opLamProfileRow 2 211 := by
  cega

/-- The stored row `212` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row212 :
    slotLookup (224 * 1401) 0 9 opLamP2 212 = opLamProfileRow 2 212 := by
  cega

/-- The stored row `213` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row213 :
    slotLookup (224 * 1401) 0 9 opLamP2 213 = opLamProfileRow 2 213 := by
  cega

/-- The stored row `214` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row214 :
    slotLookup (224 * 1401) 0 9 opLamP2 214 = opLamProfileRow 2 214 := by
  cega

/-- The stored row `215` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row215 :
    slotLookup (224 * 1401) 0 9 opLamP2 215 = opLamProfileRow 2 215 := by
  cega

/-- The stored row `216` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row216 :
    slotLookup (224 * 1401) 0 9 opLamP2 216 = opLamProfileRow 2 216 := by
  cega

/-- The stored row `217` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row217 :
    slotLookup (224 * 1401) 0 9 opLamP2 217 = opLamProfileRow 2 217 := by
  cega

/-- The stored row `218` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row218 :
    slotLookup (224 * 1401) 0 9 opLamP2 218 = opLamProfileRow 2 218 := by
  cega

/-- The stored row `219` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row219 :
    slotLookup (224 * 1401) 0 9 opLamP2 219 = opLamProfileRow 2 219 := by
  cega

/-- The stored row `220` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row220 :
    slotLookup (224 * 1401) 0 9 opLamP2 220 = opLamProfileRow 2 220 := by
  cega

/-- The stored row `221` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row221 :
    slotLookup (224 * 1401) 0 9 opLamP2 221 = opLamProfileRow 2 221 := by
  cega

/-- The stored row `222` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row222 :
    slotLookup (224 * 1401) 0 9 opLamP2 222 = opLamProfileRow 2 222 := by
  cega

/-- The stored row `223` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row223 :
    slotLookup (224 * 1401) 0 9 opLamP2 223 = opLamProfileRow 2 223 := by
  cega

/-- The stored row `224` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row224 :
    slotLookup (224 * 1401) 0 9 opLamP2 224 = opLamProfileRow 2 224 := by
  cega

/-- The stored row `225` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row225 :
    slotLookup (224 * 1401) 0 9 opLamP2 225 = opLamProfileRow 2 225 := by
  cega

/-- The stored row `226` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row226 :
    slotLookup (224 * 1401) 0 9 opLamP2 226 = opLamProfileRow 2 226 := by
  cega

/-- The stored row `227` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row227 :
    slotLookup (224 * 1401) 0 9 opLamP2 227 = opLamProfileRow 2 227 := by
  cega

/-- The stored row `228` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row228 :
    slotLookup (224 * 1401) 0 9 opLamP2 228 = opLamProfileRow 2 228 := by
  cega

/-- The stored row `229` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row229 :
    slotLookup (224 * 1401) 0 9 opLamP2 229 = opLamProfileRow 2 229 := by
  cega

/-- The stored row `230` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row230 :
    slotLookup (224 * 1401) 0 9 opLamP2 230 = opLamProfileRow 2 230 := by
  cega

/-- The stored row `231` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row231 :
    slotLookup (224 * 1401) 0 9 opLamP2 231 = opLamProfileRow 2 231 := by
  cega

/-- The stored row `232` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row232 :
    slotLookup (224 * 1401) 0 9 opLamP2 232 = opLamProfileRow 2 232 := by
  cega

/-- The stored row `233` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row233 :
    slotLookup (224 * 1401) 0 9 opLamP2 233 = opLamProfileRow 2 233 := by
  cega

/-- The stored row `234` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row234 :
    slotLookup (224 * 1401) 0 9 opLamP2 234 = opLamProfileRow 2 234 := by
  cega

/-- The stored row `235` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row235 :
    slotLookup (224 * 1401) 0 9 opLamP2 235 = opLamProfileRow 2 235 := by
  cega

/-- The stored row `236` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row236 :
    slotLookup (224 * 1401) 0 9 opLamP2 236 = opLamProfileRow 2 236 := by
  cega

/-- The stored row `237` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row237 :
    slotLookup (224 * 1401) 0 9 opLamP2 237 = opLamProfileRow 2 237 := by
  cega

/-- The stored row `238` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row238 :
    slotLookup (224 * 1401) 0 9 opLamP2 238 = opLamProfileRow 2 238 := by
  cega

/-- The stored row `239` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row239 :
    slotLookup (224 * 1401) 0 9 opLamP2 239 = opLamProfileRow 2 239 := by
  cega

/-- The stored row `240` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row240 :
    slotLookup (224 * 1401) 0 9 opLamP2 240 = opLamProfileRow 2 240 := by
  cega

/-- The stored row `241` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row241 :
    slotLookup (224 * 1401) 0 9 opLamP2 241 = opLamProfileRow 2 241 := by
  cega

/-- The stored row `242` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row242 :
    slotLookup (224 * 1401) 0 9 opLamP2 242 = opLamProfileRow 2 242 := by
  cega

/-- The stored row `243` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row243 :
    slotLookup (224 * 1401) 0 9 opLamP2 243 = opLamProfileRow 2 243 := by
  cega

/-- The stored row `244` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row244 :
    slotLookup (224 * 1401) 0 9 opLamP2 244 = opLamProfileRow 2 244 := by
  cega

/-- The stored row `245` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row245 :
    slotLookup (224 * 1401) 0 9 opLamP2 245 = opLamProfileRow 2 245 := by
  cega

/-- The stored row `246` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row246 :
    slotLookup (224 * 1401) 0 9 opLamP2 246 = opLamProfileRow 2 246 := by
  cega

/-- The stored row `247` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row247 :
    slotLookup (224 * 1401) 0 9 opLamP2 247 = opLamProfileRow 2 247 := by
  cega

/-- The stored row `248` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row248 :
    slotLookup (224 * 1401) 0 9 opLamP2 248 = opLamProfileRow 2 248 := by
  cega

/-- The stored row `249` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row249 :
    slotLookup (224 * 1401) 0 9 opLamP2 249 = opLamProfileRow 2 249 := by
  cega

/-- The stored rows `200` to `249` of the family `2` of the profile are the rows of the
program. -/
theorem opLamP2_rows04 {l : ℕ} (h0 : 200 ≤ l) (h1 : l < 250) :
    slotLookup (224 * 1401) 0 9 opLamP2 l = opLamProfileRow 2 l := by
  interval_cases l
  exacts [opLamP2_row200, opLamP2_row201, opLamP2_row202, opLamP2_row203, opLamP2_row204,
    opLamP2_row205, opLamP2_row206, opLamP2_row207, opLamP2_row208, opLamP2_row209,
    opLamP2_row210, opLamP2_row211, opLamP2_row212, opLamP2_row213, opLamP2_row214,
    opLamP2_row215, opLamP2_row216, opLamP2_row217, opLamP2_row218, opLamP2_row219,
    opLamP2_row220, opLamP2_row221, opLamP2_row222, opLamP2_row223, opLamP2_row224,
    opLamP2_row225, opLamP2_row226, opLamP2_row227, opLamP2_row228, opLamP2_row229,
    opLamP2_row230, opLamP2_row231, opLamP2_row232, opLamP2_row233, opLamP2_row234,
    opLamP2_row235, opLamP2_row236, opLamP2_row237, opLamP2_row238, opLamP2_row239,
    opLamP2_row240, opLamP2_row241, opLamP2_row242, opLamP2_row243, opLamP2_row244,
    opLamP2_row245, opLamP2_row246, opLamP2_row247, opLamP2_row248, opLamP2_row249]

end NavierStokes.Nonuniqueness.Exact.November
