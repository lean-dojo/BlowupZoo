/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile3

/-!
# The stored angular rows `250` to `299` of the family `3` of the profile

## Motivation

The literal `opLamP3` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `250` to `299` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 3 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP3_row250` to `opLamP3_row299`: one stored row each is the
  row of the program.
* `opLamP3_rows05`: the same for every row from `250` to `299`.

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

/-- The stored row `250` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row250 :
    slotLookup (224 * 1401) 0 9 opLamP3 250 = opLamProfileRow 3 250 := by
  cega

/-- The stored row `251` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row251 :
    slotLookup (224 * 1401) 0 9 opLamP3 251 = opLamProfileRow 3 251 := by
  cega

/-- The stored row `252` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row252 :
    slotLookup (224 * 1401) 0 9 opLamP3 252 = opLamProfileRow 3 252 := by
  cega

/-- The stored row `253` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row253 :
    slotLookup (224 * 1401) 0 9 opLamP3 253 = opLamProfileRow 3 253 := by
  cega

/-- The stored row `254` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row254 :
    slotLookup (224 * 1401) 0 9 opLamP3 254 = opLamProfileRow 3 254 := by
  cega

/-- The stored row `255` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row255 :
    slotLookup (224 * 1401) 0 9 opLamP3 255 = opLamProfileRow 3 255 := by
  cega

/-- The stored row `256` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row256 :
    slotLookup (224 * 1401) 0 9 opLamP3 256 = opLamProfileRow 3 256 := by
  cega

/-- The stored row `257` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row257 :
    slotLookup (224 * 1401) 0 9 opLamP3 257 = opLamProfileRow 3 257 := by
  cega

/-- The stored row `258` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row258 :
    slotLookup (224 * 1401) 0 9 opLamP3 258 = opLamProfileRow 3 258 := by
  cega

/-- The stored row `259` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row259 :
    slotLookup (224 * 1401) 0 9 opLamP3 259 = opLamProfileRow 3 259 := by
  cega

/-- The stored row `260` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row260 :
    slotLookup (224 * 1401) 0 9 opLamP3 260 = opLamProfileRow 3 260 := by
  cega

/-- The stored row `261` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row261 :
    slotLookup (224 * 1401) 0 9 opLamP3 261 = opLamProfileRow 3 261 := by
  cega

/-- The stored row `262` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row262 :
    slotLookup (224 * 1401) 0 9 opLamP3 262 = opLamProfileRow 3 262 := by
  cega

/-- The stored row `263` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row263 :
    slotLookup (224 * 1401) 0 9 opLamP3 263 = opLamProfileRow 3 263 := by
  cega

/-- The stored row `264` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row264 :
    slotLookup (224 * 1401) 0 9 opLamP3 264 = opLamProfileRow 3 264 := by
  cega

/-- The stored row `265` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row265 :
    slotLookup (224 * 1401) 0 9 opLamP3 265 = opLamProfileRow 3 265 := by
  cega

/-- The stored row `266` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row266 :
    slotLookup (224 * 1401) 0 9 opLamP3 266 = opLamProfileRow 3 266 := by
  cega

/-- The stored row `267` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row267 :
    slotLookup (224 * 1401) 0 9 opLamP3 267 = opLamProfileRow 3 267 := by
  cega

/-- The stored row `268` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row268 :
    slotLookup (224 * 1401) 0 9 opLamP3 268 = opLamProfileRow 3 268 := by
  cega

/-- The stored row `269` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row269 :
    slotLookup (224 * 1401) 0 9 opLamP3 269 = opLamProfileRow 3 269 := by
  cega

/-- The stored row `270` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row270 :
    slotLookup (224 * 1401) 0 9 opLamP3 270 = opLamProfileRow 3 270 := by
  cega

/-- The stored row `271` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row271 :
    slotLookup (224 * 1401) 0 9 opLamP3 271 = opLamProfileRow 3 271 := by
  cega

/-- The stored row `272` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row272 :
    slotLookup (224 * 1401) 0 9 opLamP3 272 = opLamProfileRow 3 272 := by
  cega

/-- The stored row `273` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row273 :
    slotLookup (224 * 1401) 0 9 opLamP3 273 = opLamProfileRow 3 273 := by
  cega

/-- The stored row `274` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row274 :
    slotLookup (224 * 1401) 0 9 opLamP3 274 = opLamProfileRow 3 274 := by
  cega

/-- The stored row `275` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row275 :
    slotLookup (224 * 1401) 0 9 opLamP3 275 = opLamProfileRow 3 275 := by
  cega

/-- The stored row `276` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row276 :
    slotLookup (224 * 1401) 0 9 opLamP3 276 = opLamProfileRow 3 276 := by
  cega

/-- The stored row `277` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row277 :
    slotLookup (224 * 1401) 0 9 opLamP3 277 = opLamProfileRow 3 277 := by
  cega

/-- The stored row `278` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row278 :
    slotLookup (224 * 1401) 0 9 opLamP3 278 = opLamProfileRow 3 278 := by
  cega

/-- The stored row `279` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row279 :
    slotLookup (224 * 1401) 0 9 opLamP3 279 = opLamProfileRow 3 279 := by
  cega

/-- The stored row `280` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row280 :
    slotLookup (224 * 1401) 0 9 opLamP3 280 = opLamProfileRow 3 280 := by
  cega

/-- The stored row `281` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row281 :
    slotLookup (224 * 1401) 0 9 opLamP3 281 = opLamProfileRow 3 281 := by
  cega

/-- The stored row `282` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row282 :
    slotLookup (224 * 1401) 0 9 opLamP3 282 = opLamProfileRow 3 282 := by
  cega

/-- The stored row `283` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row283 :
    slotLookup (224 * 1401) 0 9 opLamP3 283 = opLamProfileRow 3 283 := by
  cega

/-- The stored row `284` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row284 :
    slotLookup (224 * 1401) 0 9 opLamP3 284 = opLamProfileRow 3 284 := by
  cega

/-- The stored row `285` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row285 :
    slotLookup (224 * 1401) 0 9 opLamP3 285 = opLamProfileRow 3 285 := by
  cega

/-- The stored row `286` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row286 :
    slotLookup (224 * 1401) 0 9 opLamP3 286 = opLamProfileRow 3 286 := by
  cega

/-- The stored row `287` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row287 :
    slotLookup (224 * 1401) 0 9 opLamP3 287 = opLamProfileRow 3 287 := by
  cega

/-- The stored row `288` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row288 :
    slotLookup (224 * 1401) 0 9 opLamP3 288 = opLamProfileRow 3 288 := by
  cega

/-- The stored row `289` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row289 :
    slotLookup (224 * 1401) 0 9 opLamP3 289 = opLamProfileRow 3 289 := by
  cega

/-- The stored row `290` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row290 :
    slotLookup (224 * 1401) 0 9 opLamP3 290 = opLamProfileRow 3 290 := by
  cega

/-- The stored row `291` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row291 :
    slotLookup (224 * 1401) 0 9 opLamP3 291 = opLamProfileRow 3 291 := by
  cega

/-- The stored row `292` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row292 :
    slotLookup (224 * 1401) 0 9 opLamP3 292 = opLamProfileRow 3 292 := by
  cega

/-- The stored row `293` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row293 :
    slotLookup (224 * 1401) 0 9 opLamP3 293 = opLamProfileRow 3 293 := by
  cega

/-- The stored row `294` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row294 :
    slotLookup (224 * 1401) 0 9 opLamP3 294 = opLamProfileRow 3 294 := by
  cega

/-- The stored row `295` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row295 :
    slotLookup (224 * 1401) 0 9 opLamP3 295 = opLamProfileRow 3 295 := by
  cega

/-- The stored row `296` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row296 :
    slotLookup (224 * 1401) 0 9 opLamP3 296 = opLamProfileRow 3 296 := by
  cega

/-- The stored row `297` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row297 :
    slotLookup (224 * 1401) 0 9 opLamP3 297 = opLamProfileRow 3 297 := by
  cega

/-- The stored row `298` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row298 :
    slotLookup (224 * 1401) 0 9 opLamP3 298 = opLamProfileRow 3 298 := by
  cega

/-- The stored row `299` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row299 :
    slotLookup (224 * 1401) 0 9 opLamP3 299 = opLamProfileRow 3 299 := by
  cega

/-- The stored rows `250` to `299` of the family `3` of the profile are the rows of the
program. -/
theorem opLamP3_rows05 {l : ℕ} (h0 : 250 ≤ l) (h1 : l < 300) :
    slotLookup (224 * 1401) 0 9 opLamP3 l = opLamProfileRow 3 l := by
  interval_cases l
  exacts [opLamP3_row250, opLamP3_row251, opLamP3_row252, opLamP3_row253, opLamP3_row254,
    opLamP3_row255, opLamP3_row256, opLamP3_row257, opLamP3_row258, opLamP3_row259,
    opLamP3_row260, opLamP3_row261, opLamP3_row262, opLamP3_row263, opLamP3_row264,
    opLamP3_row265, opLamP3_row266, opLamP3_row267, opLamP3_row268, opLamP3_row269,
    opLamP3_row270, opLamP3_row271, opLamP3_row272, opLamP3_row273, opLamP3_row274,
    opLamP3_row275, opLamP3_row276, opLamP3_row277, opLamP3_row278, opLamP3_row279,
    opLamP3_row280, opLamP3_row281, opLamP3_row282, opLamP3_row283, opLamP3_row284,
    opLamP3_row285, opLamP3_row286, opLamP3_row287, opLamP3_row288, opLamP3_row289,
    opLamP3_row290, opLamP3_row291, opLamP3_row292, opLamP3_row293, opLamP3_row294,
    opLamP3_row295, opLamP3_row296, opLamP3_row297, opLamP3_row298, opLamP3_row299]

end NavierStokes.Nonuniqueness.Exact.November
