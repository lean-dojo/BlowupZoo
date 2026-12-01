/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile3

/-!
# The stored angular rows `200` to `249` of the family `3` of the profile

## Motivation

The literal `opLamP3` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `200` to `249` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 3 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP3_row200` to `opLamP3_row249`: one stored row each is the
  row of the program.
* `opLamP3_rows04`: the same for every row from `200` to `249`.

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

/-- The stored row `200` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row200 :
    slotLookup (224 * 1401) 0 9 opLamP3 200 = opLamProfileRow 3 200 := by
  cega

/-- The stored row `201` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row201 :
    slotLookup (224 * 1401) 0 9 opLamP3 201 = opLamProfileRow 3 201 := by
  cega

/-- The stored row `202` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row202 :
    slotLookup (224 * 1401) 0 9 opLamP3 202 = opLamProfileRow 3 202 := by
  cega

/-- The stored row `203` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row203 :
    slotLookup (224 * 1401) 0 9 opLamP3 203 = opLamProfileRow 3 203 := by
  cega

/-- The stored row `204` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row204 :
    slotLookup (224 * 1401) 0 9 opLamP3 204 = opLamProfileRow 3 204 := by
  cega

/-- The stored row `205` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row205 :
    slotLookup (224 * 1401) 0 9 opLamP3 205 = opLamProfileRow 3 205 := by
  cega

/-- The stored row `206` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row206 :
    slotLookup (224 * 1401) 0 9 opLamP3 206 = opLamProfileRow 3 206 := by
  cega

/-- The stored row `207` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row207 :
    slotLookup (224 * 1401) 0 9 opLamP3 207 = opLamProfileRow 3 207 := by
  cega

/-- The stored row `208` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row208 :
    slotLookup (224 * 1401) 0 9 opLamP3 208 = opLamProfileRow 3 208 := by
  cega

/-- The stored row `209` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row209 :
    slotLookup (224 * 1401) 0 9 opLamP3 209 = opLamProfileRow 3 209 := by
  cega

/-- The stored row `210` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row210 :
    slotLookup (224 * 1401) 0 9 opLamP3 210 = opLamProfileRow 3 210 := by
  cega

/-- The stored row `211` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row211 :
    slotLookup (224 * 1401) 0 9 opLamP3 211 = opLamProfileRow 3 211 := by
  cega

/-- The stored row `212` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row212 :
    slotLookup (224 * 1401) 0 9 opLamP3 212 = opLamProfileRow 3 212 := by
  cega

/-- The stored row `213` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row213 :
    slotLookup (224 * 1401) 0 9 opLamP3 213 = opLamProfileRow 3 213 := by
  cega

/-- The stored row `214` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row214 :
    slotLookup (224 * 1401) 0 9 opLamP3 214 = opLamProfileRow 3 214 := by
  cega

/-- The stored row `215` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row215 :
    slotLookup (224 * 1401) 0 9 opLamP3 215 = opLamProfileRow 3 215 := by
  cega

/-- The stored row `216` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row216 :
    slotLookup (224 * 1401) 0 9 opLamP3 216 = opLamProfileRow 3 216 := by
  cega

/-- The stored row `217` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row217 :
    slotLookup (224 * 1401) 0 9 opLamP3 217 = opLamProfileRow 3 217 := by
  cega

/-- The stored row `218` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row218 :
    slotLookup (224 * 1401) 0 9 opLamP3 218 = opLamProfileRow 3 218 := by
  cega

/-- The stored row `219` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row219 :
    slotLookup (224 * 1401) 0 9 opLamP3 219 = opLamProfileRow 3 219 := by
  cega

/-- The stored row `220` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row220 :
    slotLookup (224 * 1401) 0 9 opLamP3 220 = opLamProfileRow 3 220 := by
  cega

/-- The stored row `221` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row221 :
    slotLookup (224 * 1401) 0 9 opLamP3 221 = opLamProfileRow 3 221 := by
  cega

/-- The stored row `222` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row222 :
    slotLookup (224 * 1401) 0 9 opLamP3 222 = opLamProfileRow 3 222 := by
  cega

/-- The stored row `223` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row223 :
    slotLookup (224 * 1401) 0 9 opLamP3 223 = opLamProfileRow 3 223 := by
  cega

/-- The stored row `224` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row224 :
    slotLookup (224 * 1401) 0 9 opLamP3 224 = opLamProfileRow 3 224 := by
  cega

/-- The stored row `225` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row225 :
    slotLookup (224 * 1401) 0 9 opLamP3 225 = opLamProfileRow 3 225 := by
  cega

/-- The stored row `226` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row226 :
    slotLookup (224 * 1401) 0 9 opLamP3 226 = opLamProfileRow 3 226 := by
  cega

/-- The stored row `227` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row227 :
    slotLookup (224 * 1401) 0 9 opLamP3 227 = opLamProfileRow 3 227 := by
  cega

/-- The stored row `228` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row228 :
    slotLookup (224 * 1401) 0 9 opLamP3 228 = opLamProfileRow 3 228 := by
  cega

/-- The stored row `229` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row229 :
    slotLookup (224 * 1401) 0 9 opLamP3 229 = opLamProfileRow 3 229 := by
  cega

/-- The stored row `230` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row230 :
    slotLookup (224 * 1401) 0 9 opLamP3 230 = opLamProfileRow 3 230 := by
  cega

/-- The stored row `231` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row231 :
    slotLookup (224 * 1401) 0 9 opLamP3 231 = opLamProfileRow 3 231 := by
  cega

/-- The stored row `232` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row232 :
    slotLookup (224 * 1401) 0 9 opLamP3 232 = opLamProfileRow 3 232 := by
  cega

/-- The stored row `233` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row233 :
    slotLookup (224 * 1401) 0 9 opLamP3 233 = opLamProfileRow 3 233 := by
  cega

/-- The stored row `234` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row234 :
    slotLookup (224 * 1401) 0 9 opLamP3 234 = opLamProfileRow 3 234 := by
  cega

/-- The stored row `235` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row235 :
    slotLookup (224 * 1401) 0 9 opLamP3 235 = opLamProfileRow 3 235 := by
  cega

/-- The stored row `236` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row236 :
    slotLookup (224 * 1401) 0 9 opLamP3 236 = opLamProfileRow 3 236 := by
  cega

/-- The stored row `237` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row237 :
    slotLookup (224 * 1401) 0 9 opLamP3 237 = opLamProfileRow 3 237 := by
  cega

/-- The stored row `238` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row238 :
    slotLookup (224 * 1401) 0 9 opLamP3 238 = opLamProfileRow 3 238 := by
  cega

/-- The stored row `239` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row239 :
    slotLookup (224 * 1401) 0 9 opLamP3 239 = opLamProfileRow 3 239 := by
  cega

/-- The stored row `240` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row240 :
    slotLookup (224 * 1401) 0 9 opLamP3 240 = opLamProfileRow 3 240 := by
  cega

/-- The stored row `241` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row241 :
    slotLookup (224 * 1401) 0 9 opLamP3 241 = opLamProfileRow 3 241 := by
  cega

/-- The stored row `242` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row242 :
    slotLookup (224 * 1401) 0 9 opLamP3 242 = opLamProfileRow 3 242 := by
  cega

/-- The stored row `243` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row243 :
    slotLookup (224 * 1401) 0 9 opLamP3 243 = opLamProfileRow 3 243 := by
  cega

/-- The stored row `244` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row244 :
    slotLookup (224 * 1401) 0 9 opLamP3 244 = opLamProfileRow 3 244 := by
  cega

/-- The stored row `245` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row245 :
    slotLookup (224 * 1401) 0 9 opLamP3 245 = opLamProfileRow 3 245 := by
  cega

/-- The stored row `246` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row246 :
    slotLookup (224 * 1401) 0 9 opLamP3 246 = opLamProfileRow 3 246 := by
  cega

/-- The stored row `247` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row247 :
    slotLookup (224 * 1401) 0 9 opLamP3 247 = opLamProfileRow 3 247 := by
  cega

/-- The stored row `248` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row248 :
    slotLookup (224 * 1401) 0 9 opLamP3 248 = opLamProfileRow 3 248 := by
  cega

/-- The stored row `249` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row249 :
    slotLookup (224 * 1401) 0 9 opLamP3 249 = opLamProfileRow 3 249 := by
  cega

/-- The stored rows `200` to `249` of the family `3` of the profile are the rows of the
program. -/
theorem opLamP3_rows04 {l : ℕ} (h0 : 200 ≤ l) (h1 : l < 250) :
    slotLookup (224 * 1401) 0 9 opLamP3 l = opLamProfileRow 3 l := by
  interval_cases l
  exacts [opLamP3_row200, opLamP3_row201, opLamP3_row202, opLamP3_row203, opLamP3_row204,
    opLamP3_row205, opLamP3_row206, opLamP3_row207, opLamP3_row208, opLamP3_row209,
    opLamP3_row210, opLamP3_row211, opLamP3_row212, opLamP3_row213, opLamP3_row214,
    opLamP3_row215, opLamP3_row216, opLamP3_row217, opLamP3_row218, opLamP3_row219,
    opLamP3_row220, opLamP3_row221, opLamP3_row222, opLamP3_row223, opLamP3_row224,
    opLamP3_row225, opLamP3_row226, opLamP3_row227, opLamP3_row228, opLamP3_row229,
    opLamP3_row230, opLamP3_row231, opLamP3_row232, opLamP3_row233, opLamP3_row234,
    opLamP3_row235, opLamP3_row236, opLamP3_row237, opLamP3_row238, opLamP3_row239,
    opLamP3_row240, opLamP3_row241, opLamP3_row242, opLamP3_row243, opLamP3_row244,
    opLamP3_row245, opLamP3_row246, opLamP3_row247, opLamP3_row248, opLamP3_row249]

end NavierStokes.Nonuniqueness.Exact.November
