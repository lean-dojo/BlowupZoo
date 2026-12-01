/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile0

/-!
# The stored angular rows `200` to `249` of the family `0` of the profile

## Motivation

The literal `opLamP0` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `200` to `249` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 0 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP0_row200` to `opLamP0_row249`: one stored row each is the
  row of the program.
* `opLamP0_rows04`: the same for every row from `200` to `249`.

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

/-- The stored row `200` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row200 :
    slotLookup (224 * 1401) 0 9 opLamP0 200 = opLamProfileRow 0 200 := by
  cega

/-- The stored row `201` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row201 :
    slotLookup (224 * 1401) 0 9 opLamP0 201 = opLamProfileRow 0 201 := by
  cega

/-- The stored row `202` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row202 :
    slotLookup (224 * 1401) 0 9 opLamP0 202 = opLamProfileRow 0 202 := by
  cega

/-- The stored row `203` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row203 :
    slotLookup (224 * 1401) 0 9 opLamP0 203 = opLamProfileRow 0 203 := by
  cega

/-- The stored row `204` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row204 :
    slotLookup (224 * 1401) 0 9 opLamP0 204 = opLamProfileRow 0 204 := by
  cega

/-- The stored row `205` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row205 :
    slotLookup (224 * 1401) 0 9 opLamP0 205 = opLamProfileRow 0 205 := by
  cega

/-- The stored row `206` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row206 :
    slotLookup (224 * 1401) 0 9 opLamP0 206 = opLamProfileRow 0 206 := by
  cega

/-- The stored row `207` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row207 :
    slotLookup (224 * 1401) 0 9 opLamP0 207 = opLamProfileRow 0 207 := by
  cega

/-- The stored row `208` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row208 :
    slotLookup (224 * 1401) 0 9 opLamP0 208 = opLamProfileRow 0 208 := by
  cega

/-- The stored row `209` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row209 :
    slotLookup (224 * 1401) 0 9 opLamP0 209 = opLamProfileRow 0 209 := by
  cega

/-- The stored row `210` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row210 :
    slotLookup (224 * 1401) 0 9 opLamP0 210 = opLamProfileRow 0 210 := by
  cega

/-- The stored row `211` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row211 :
    slotLookup (224 * 1401) 0 9 opLamP0 211 = opLamProfileRow 0 211 := by
  cega

/-- The stored row `212` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row212 :
    slotLookup (224 * 1401) 0 9 opLamP0 212 = opLamProfileRow 0 212 := by
  cega

/-- The stored row `213` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row213 :
    slotLookup (224 * 1401) 0 9 opLamP0 213 = opLamProfileRow 0 213 := by
  cega

/-- The stored row `214` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row214 :
    slotLookup (224 * 1401) 0 9 opLamP0 214 = opLamProfileRow 0 214 := by
  cega

/-- The stored row `215` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row215 :
    slotLookup (224 * 1401) 0 9 opLamP0 215 = opLamProfileRow 0 215 := by
  cega

/-- The stored row `216` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row216 :
    slotLookup (224 * 1401) 0 9 opLamP0 216 = opLamProfileRow 0 216 := by
  cega

/-- The stored row `217` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row217 :
    slotLookup (224 * 1401) 0 9 opLamP0 217 = opLamProfileRow 0 217 := by
  cega

/-- The stored row `218` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row218 :
    slotLookup (224 * 1401) 0 9 opLamP0 218 = opLamProfileRow 0 218 := by
  cega

/-- The stored row `219` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row219 :
    slotLookup (224 * 1401) 0 9 opLamP0 219 = opLamProfileRow 0 219 := by
  cega

/-- The stored row `220` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row220 :
    slotLookup (224 * 1401) 0 9 opLamP0 220 = opLamProfileRow 0 220 := by
  cega

/-- The stored row `221` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row221 :
    slotLookup (224 * 1401) 0 9 opLamP0 221 = opLamProfileRow 0 221 := by
  cega

/-- The stored row `222` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row222 :
    slotLookup (224 * 1401) 0 9 opLamP0 222 = opLamProfileRow 0 222 := by
  cega

/-- The stored row `223` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row223 :
    slotLookup (224 * 1401) 0 9 opLamP0 223 = opLamProfileRow 0 223 := by
  cega

/-- The stored row `224` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row224 :
    slotLookup (224 * 1401) 0 9 opLamP0 224 = opLamProfileRow 0 224 := by
  cega

/-- The stored row `225` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row225 :
    slotLookup (224 * 1401) 0 9 opLamP0 225 = opLamProfileRow 0 225 := by
  cega

/-- The stored row `226` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row226 :
    slotLookup (224 * 1401) 0 9 opLamP0 226 = opLamProfileRow 0 226 := by
  cega

/-- The stored row `227` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row227 :
    slotLookup (224 * 1401) 0 9 opLamP0 227 = opLamProfileRow 0 227 := by
  cega

/-- The stored row `228` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row228 :
    slotLookup (224 * 1401) 0 9 opLamP0 228 = opLamProfileRow 0 228 := by
  cega

/-- The stored row `229` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row229 :
    slotLookup (224 * 1401) 0 9 opLamP0 229 = opLamProfileRow 0 229 := by
  cega

/-- The stored row `230` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row230 :
    slotLookup (224 * 1401) 0 9 opLamP0 230 = opLamProfileRow 0 230 := by
  cega

/-- The stored row `231` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row231 :
    slotLookup (224 * 1401) 0 9 opLamP0 231 = opLamProfileRow 0 231 := by
  cega

/-- The stored row `232` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row232 :
    slotLookup (224 * 1401) 0 9 opLamP0 232 = opLamProfileRow 0 232 := by
  cega

/-- The stored row `233` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row233 :
    slotLookup (224 * 1401) 0 9 opLamP0 233 = opLamProfileRow 0 233 := by
  cega

/-- The stored row `234` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row234 :
    slotLookup (224 * 1401) 0 9 opLamP0 234 = opLamProfileRow 0 234 := by
  cega

/-- The stored row `235` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row235 :
    slotLookup (224 * 1401) 0 9 opLamP0 235 = opLamProfileRow 0 235 := by
  cega

/-- The stored row `236` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row236 :
    slotLookup (224 * 1401) 0 9 opLamP0 236 = opLamProfileRow 0 236 := by
  cega

/-- The stored row `237` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row237 :
    slotLookup (224 * 1401) 0 9 opLamP0 237 = opLamProfileRow 0 237 := by
  cega

/-- The stored row `238` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row238 :
    slotLookup (224 * 1401) 0 9 opLamP0 238 = opLamProfileRow 0 238 := by
  cega

/-- The stored row `239` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row239 :
    slotLookup (224 * 1401) 0 9 opLamP0 239 = opLamProfileRow 0 239 := by
  cega

/-- The stored row `240` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row240 :
    slotLookup (224 * 1401) 0 9 opLamP0 240 = opLamProfileRow 0 240 := by
  cega

/-- The stored row `241` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row241 :
    slotLookup (224 * 1401) 0 9 opLamP0 241 = opLamProfileRow 0 241 := by
  cega

/-- The stored row `242` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row242 :
    slotLookup (224 * 1401) 0 9 opLamP0 242 = opLamProfileRow 0 242 := by
  cega

/-- The stored row `243` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row243 :
    slotLookup (224 * 1401) 0 9 opLamP0 243 = opLamProfileRow 0 243 := by
  cega

/-- The stored row `244` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row244 :
    slotLookup (224 * 1401) 0 9 opLamP0 244 = opLamProfileRow 0 244 := by
  cega

/-- The stored row `245` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row245 :
    slotLookup (224 * 1401) 0 9 opLamP0 245 = opLamProfileRow 0 245 := by
  cega

/-- The stored row `246` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row246 :
    slotLookup (224 * 1401) 0 9 opLamP0 246 = opLamProfileRow 0 246 := by
  cega

/-- The stored row `247` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row247 :
    slotLookup (224 * 1401) 0 9 opLamP0 247 = opLamProfileRow 0 247 := by
  cega

/-- The stored row `248` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row248 :
    slotLookup (224 * 1401) 0 9 opLamP0 248 = opLamProfileRow 0 248 := by
  cega

/-- The stored row `249` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row249 :
    slotLookup (224 * 1401) 0 9 opLamP0 249 = opLamProfileRow 0 249 := by
  cega

/-- The stored rows `200` to `249` of the family `0` of the profile are the rows of the
program. -/
theorem opLamP0_rows04 {l : ℕ} (h0 : 200 ≤ l) (h1 : l < 250) :
    slotLookup (224 * 1401) 0 9 opLamP0 l = opLamProfileRow 0 l := by
  interval_cases l
  exacts [opLamP0_row200, opLamP0_row201, opLamP0_row202, opLamP0_row203, opLamP0_row204,
    opLamP0_row205, opLamP0_row206, opLamP0_row207, opLamP0_row208, opLamP0_row209,
    opLamP0_row210, opLamP0_row211, opLamP0_row212, opLamP0_row213, opLamP0_row214,
    opLamP0_row215, opLamP0_row216, opLamP0_row217, opLamP0_row218, opLamP0_row219,
    opLamP0_row220, opLamP0_row221, opLamP0_row222, opLamP0_row223, opLamP0_row224,
    opLamP0_row225, opLamP0_row226, opLamP0_row227, opLamP0_row228, opLamP0_row229,
    opLamP0_row230, opLamP0_row231, opLamP0_row232, opLamP0_row233, opLamP0_row234,
    opLamP0_row235, opLamP0_row236, opLamP0_row237, opLamP0_row238, opLamP0_row239,
    opLamP0_row240, opLamP0_row241, opLamP0_row242, opLamP0_row243, opLamP0_row244,
    opLamP0_row245, opLamP0_row246, opLamP0_row247, opLamP0_row248, opLamP0_row249]

end NavierStokes.Nonuniqueness.Exact.November
