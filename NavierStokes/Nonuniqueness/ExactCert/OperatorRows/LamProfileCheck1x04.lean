/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile1

/-!
# The stored angular rows `200` to `249` of the family `1` of the profile

## Motivation

The literal `opLamP1` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `200` to `249` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 1 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP1_row200` to `opLamP1_row249`: one stored row each is the
  row of the program.
* `opLamP1_rows04`: the same for every row from `200` to `249`.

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

/-- The stored row `200` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row200 :
    slotLookup (224 * 1401) 0 9 opLamP1 200 = opLamProfileRow 1 200 := by
  cega

/-- The stored row `201` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row201 :
    slotLookup (224 * 1401) 0 9 opLamP1 201 = opLamProfileRow 1 201 := by
  cega

/-- The stored row `202` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row202 :
    slotLookup (224 * 1401) 0 9 opLamP1 202 = opLamProfileRow 1 202 := by
  cega

/-- The stored row `203` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row203 :
    slotLookup (224 * 1401) 0 9 opLamP1 203 = opLamProfileRow 1 203 := by
  cega

/-- The stored row `204` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row204 :
    slotLookup (224 * 1401) 0 9 opLamP1 204 = opLamProfileRow 1 204 := by
  cega

/-- The stored row `205` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row205 :
    slotLookup (224 * 1401) 0 9 opLamP1 205 = opLamProfileRow 1 205 := by
  cega

/-- The stored row `206` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row206 :
    slotLookup (224 * 1401) 0 9 opLamP1 206 = opLamProfileRow 1 206 := by
  cega

/-- The stored row `207` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row207 :
    slotLookup (224 * 1401) 0 9 opLamP1 207 = opLamProfileRow 1 207 := by
  cega

/-- The stored row `208` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row208 :
    slotLookup (224 * 1401) 0 9 opLamP1 208 = opLamProfileRow 1 208 := by
  cega

/-- The stored row `209` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row209 :
    slotLookup (224 * 1401) 0 9 opLamP1 209 = opLamProfileRow 1 209 := by
  cega

/-- The stored row `210` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row210 :
    slotLookup (224 * 1401) 0 9 opLamP1 210 = opLamProfileRow 1 210 := by
  cega

/-- The stored row `211` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row211 :
    slotLookup (224 * 1401) 0 9 opLamP1 211 = opLamProfileRow 1 211 := by
  cega

/-- The stored row `212` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row212 :
    slotLookup (224 * 1401) 0 9 opLamP1 212 = opLamProfileRow 1 212 := by
  cega

/-- The stored row `213` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row213 :
    slotLookup (224 * 1401) 0 9 opLamP1 213 = opLamProfileRow 1 213 := by
  cega

/-- The stored row `214` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row214 :
    slotLookup (224 * 1401) 0 9 opLamP1 214 = opLamProfileRow 1 214 := by
  cega

/-- The stored row `215` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row215 :
    slotLookup (224 * 1401) 0 9 opLamP1 215 = opLamProfileRow 1 215 := by
  cega

/-- The stored row `216` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row216 :
    slotLookup (224 * 1401) 0 9 opLamP1 216 = opLamProfileRow 1 216 := by
  cega

/-- The stored row `217` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row217 :
    slotLookup (224 * 1401) 0 9 opLamP1 217 = opLamProfileRow 1 217 := by
  cega

/-- The stored row `218` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row218 :
    slotLookup (224 * 1401) 0 9 opLamP1 218 = opLamProfileRow 1 218 := by
  cega

/-- The stored row `219` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row219 :
    slotLookup (224 * 1401) 0 9 opLamP1 219 = opLamProfileRow 1 219 := by
  cega

/-- The stored row `220` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row220 :
    slotLookup (224 * 1401) 0 9 opLamP1 220 = opLamProfileRow 1 220 := by
  cega

/-- The stored row `221` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row221 :
    slotLookup (224 * 1401) 0 9 opLamP1 221 = opLamProfileRow 1 221 := by
  cega

/-- The stored row `222` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row222 :
    slotLookup (224 * 1401) 0 9 opLamP1 222 = opLamProfileRow 1 222 := by
  cega

/-- The stored row `223` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row223 :
    slotLookup (224 * 1401) 0 9 opLamP1 223 = opLamProfileRow 1 223 := by
  cega

/-- The stored row `224` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row224 :
    slotLookup (224 * 1401) 0 9 opLamP1 224 = opLamProfileRow 1 224 := by
  cega

/-- The stored row `225` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row225 :
    slotLookup (224 * 1401) 0 9 opLamP1 225 = opLamProfileRow 1 225 := by
  cega

/-- The stored row `226` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row226 :
    slotLookup (224 * 1401) 0 9 opLamP1 226 = opLamProfileRow 1 226 := by
  cega

/-- The stored row `227` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row227 :
    slotLookup (224 * 1401) 0 9 opLamP1 227 = opLamProfileRow 1 227 := by
  cega

/-- The stored row `228` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row228 :
    slotLookup (224 * 1401) 0 9 opLamP1 228 = opLamProfileRow 1 228 := by
  cega

/-- The stored row `229` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row229 :
    slotLookup (224 * 1401) 0 9 opLamP1 229 = opLamProfileRow 1 229 := by
  cega

/-- The stored row `230` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row230 :
    slotLookup (224 * 1401) 0 9 opLamP1 230 = opLamProfileRow 1 230 := by
  cega

/-- The stored row `231` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row231 :
    slotLookup (224 * 1401) 0 9 opLamP1 231 = opLamProfileRow 1 231 := by
  cega

/-- The stored row `232` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row232 :
    slotLookup (224 * 1401) 0 9 opLamP1 232 = opLamProfileRow 1 232 := by
  cega

/-- The stored row `233` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row233 :
    slotLookup (224 * 1401) 0 9 opLamP1 233 = opLamProfileRow 1 233 := by
  cega

/-- The stored row `234` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row234 :
    slotLookup (224 * 1401) 0 9 opLamP1 234 = opLamProfileRow 1 234 := by
  cega

/-- The stored row `235` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row235 :
    slotLookup (224 * 1401) 0 9 opLamP1 235 = opLamProfileRow 1 235 := by
  cega

/-- The stored row `236` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row236 :
    slotLookup (224 * 1401) 0 9 opLamP1 236 = opLamProfileRow 1 236 := by
  cega

/-- The stored row `237` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row237 :
    slotLookup (224 * 1401) 0 9 opLamP1 237 = opLamProfileRow 1 237 := by
  cega

/-- The stored row `238` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row238 :
    slotLookup (224 * 1401) 0 9 opLamP1 238 = opLamProfileRow 1 238 := by
  cega

/-- The stored row `239` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row239 :
    slotLookup (224 * 1401) 0 9 opLamP1 239 = opLamProfileRow 1 239 := by
  cega

/-- The stored row `240` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row240 :
    slotLookup (224 * 1401) 0 9 opLamP1 240 = opLamProfileRow 1 240 := by
  cega

/-- The stored row `241` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row241 :
    slotLookup (224 * 1401) 0 9 opLamP1 241 = opLamProfileRow 1 241 := by
  cega

/-- The stored row `242` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row242 :
    slotLookup (224 * 1401) 0 9 opLamP1 242 = opLamProfileRow 1 242 := by
  cega

/-- The stored row `243` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row243 :
    slotLookup (224 * 1401) 0 9 opLamP1 243 = opLamProfileRow 1 243 := by
  cega

/-- The stored row `244` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row244 :
    slotLookup (224 * 1401) 0 9 opLamP1 244 = opLamProfileRow 1 244 := by
  cega

/-- The stored row `245` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row245 :
    slotLookup (224 * 1401) 0 9 opLamP1 245 = opLamProfileRow 1 245 := by
  cega

/-- The stored row `246` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row246 :
    slotLookup (224 * 1401) 0 9 opLamP1 246 = opLamProfileRow 1 246 := by
  cega

/-- The stored row `247` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row247 :
    slotLookup (224 * 1401) 0 9 opLamP1 247 = opLamProfileRow 1 247 := by
  cega

/-- The stored row `248` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row248 :
    slotLookup (224 * 1401) 0 9 opLamP1 248 = opLamProfileRow 1 248 := by
  cega

/-- The stored row `249` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row249 :
    slotLookup (224 * 1401) 0 9 opLamP1 249 = opLamProfileRow 1 249 := by
  cega

/-- The stored rows `200` to `249` of the family `1` of the profile are the rows of the
program. -/
theorem opLamP1_rows04 {l : ℕ} (h0 : 200 ≤ l) (h1 : l < 250) :
    slotLookup (224 * 1401) 0 9 opLamP1 l = opLamProfileRow 1 l := by
  interval_cases l
  exacts [opLamP1_row200, opLamP1_row201, opLamP1_row202, opLamP1_row203, opLamP1_row204,
    opLamP1_row205, opLamP1_row206, opLamP1_row207, opLamP1_row208, opLamP1_row209,
    opLamP1_row210, opLamP1_row211, opLamP1_row212, opLamP1_row213, opLamP1_row214,
    opLamP1_row215, opLamP1_row216, opLamP1_row217, opLamP1_row218, opLamP1_row219,
    opLamP1_row220, opLamP1_row221, opLamP1_row222, opLamP1_row223, opLamP1_row224,
    opLamP1_row225, opLamP1_row226, opLamP1_row227, opLamP1_row228, opLamP1_row229,
    opLamP1_row230, opLamP1_row231, opLamP1_row232, opLamP1_row233, opLamP1_row234,
    opLamP1_row235, opLamP1_row236, opLamP1_row237, opLamP1_row238, opLamP1_row239,
    opLamP1_row240, opLamP1_row241, opLamP1_row242, opLamP1_row243, opLamP1_row244,
    opLamP1_row245, opLamP1_row246, opLamP1_row247, opLamP1_row248, opLamP1_row249]

end NavierStokes.Nonuniqueness.Exact.November
