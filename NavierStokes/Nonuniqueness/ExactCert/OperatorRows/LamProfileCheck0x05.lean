/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile0

/-!
# The stored angular rows `250` to `299` of the family `0` of the profile

## Motivation

The literal `opLamP0` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `250` to `299` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 0 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP0_row250` to `opLamP0_row299`: one stored row each is the
  row of the program.
* `opLamP0_rows05`: the same for every row from `250` to `299`.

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

/-- The stored row `250` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row250 :
    slotLookup (224 * 1401) 0 9 opLamP0 250 = opLamProfileRow 0 250 := by
  cega

/-- The stored row `251` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row251 :
    slotLookup (224 * 1401) 0 9 opLamP0 251 = opLamProfileRow 0 251 := by
  cega

/-- The stored row `252` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row252 :
    slotLookup (224 * 1401) 0 9 opLamP0 252 = opLamProfileRow 0 252 := by
  cega

/-- The stored row `253` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row253 :
    slotLookup (224 * 1401) 0 9 opLamP0 253 = opLamProfileRow 0 253 := by
  cega

/-- The stored row `254` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row254 :
    slotLookup (224 * 1401) 0 9 opLamP0 254 = opLamProfileRow 0 254 := by
  cega

/-- The stored row `255` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row255 :
    slotLookup (224 * 1401) 0 9 opLamP0 255 = opLamProfileRow 0 255 := by
  cega

/-- The stored row `256` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row256 :
    slotLookup (224 * 1401) 0 9 opLamP0 256 = opLamProfileRow 0 256 := by
  cega

/-- The stored row `257` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row257 :
    slotLookup (224 * 1401) 0 9 opLamP0 257 = opLamProfileRow 0 257 := by
  cega

/-- The stored row `258` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row258 :
    slotLookup (224 * 1401) 0 9 opLamP0 258 = opLamProfileRow 0 258 := by
  cega

/-- The stored row `259` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row259 :
    slotLookup (224 * 1401) 0 9 opLamP0 259 = opLamProfileRow 0 259 := by
  cega

/-- The stored row `260` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row260 :
    slotLookup (224 * 1401) 0 9 opLamP0 260 = opLamProfileRow 0 260 := by
  cega

/-- The stored row `261` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row261 :
    slotLookup (224 * 1401) 0 9 opLamP0 261 = opLamProfileRow 0 261 := by
  cega

/-- The stored row `262` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row262 :
    slotLookup (224 * 1401) 0 9 opLamP0 262 = opLamProfileRow 0 262 := by
  cega

/-- The stored row `263` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row263 :
    slotLookup (224 * 1401) 0 9 opLamP0 263 = opLamProfileRow 0 263 := by
  cega

/-- The stored row `264` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row264 :
    slotLookup (224 * 1401) 0 9 opLamP0 264 = opLamProfileRow 0 264 := by
  cega

/-- The stored row `265` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row265 :
    slotLookup (224 * 1401) 0 9 opLamP0 265 = opLamProfileRow 0 265 := by
  cega

/-- The stored row `266` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row266 :
    slotLookup (224 * 1401) 0 9 opLamP0 266 = opLamProfileRow 0 266 := by
  cega

/-- The stored row `267` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row267 :
    slotLookup (224 * 1401) 0 9 opLamP0 267 = opLamProfileRow 0 267 := by
  cega

/-- The stored row `268` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row268 :
    slotLookup (224 * 1401) 0 9 opLamP0 268 = opLamProfileRow 0 268 := by
  cega

/-- The stored row `269` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row269 :
    slotLookup (224 * 1401) 0 9 opLamP0 269 = opLamProfileRow 0 269 := by
  cega

/-- The stored row `270` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row270 :
    slotLookup (224 * 1401) 0 9 opLamP0 270 = opLamProfileRow 0 270 := by
  cega

/-- The stored row `271` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row271 :
    slotLookup (224 * 1401) 0 9 opLamP0 271 = opLamProfileRow 0 271 := by
  cega

/-- The stored row `272` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row272 :
    slotLookup (224 * 1401) 0 9 opLamP0 272 = opLamProfileRow 0 272 := by
  cega

/-- The stored row `273` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row273 :
    slotLookup (224 * 1401) 0 9 opLamP0 273 = opLamProfileRow 0 273 := by
  cega

/-- The stored row `274` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row274 :
    slotLookup (224 * 1401) 0 9 opLamP0 274 = opLamProfileRow 0 274 := by
  cega

/-- The stored row `275` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row275 :
    slotLookup (224 * 1401) 0 9 opLamP0 275 = opLamProfileRow 0 275 := by
  cega

/-- The stored row `276` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row276 :
    slotLookup (224 * 1401) 0 9 opLamP0 276 = opLamProfileRow 0 276 := by
  cega

/-- The stored row `277` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row277 :
    slotLookup (224 * 1401) 0 9 opLamP0 277 = opLamProfileRow 0 277 := by
  cega

/-- The stored row `278` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row278 :
    slotLookup (224 * 1401) 0 9 opLamP0 278 = opLamProfileRow 0 278 := by
  cega

/-- The stored row `279` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row279 :
    slotLookup (224 * 1401) 0 9 opLamP0 279 = opLamProfileRow 0 279 := by
  cega

/-- The stored row `280` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row280 :
    slotLookup (224 * 1401) 0 9 opLamP0 280 = opLamProfileRow 0 280 := by
  cega

/-- The stored row `281` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row281 :
    slotLookup (224 * 1401) 0 9 opLamP0 281 = opLamProfileRow 0 281 := by
  cega

/-- The stored row `282` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row282 :
    slotLookup (224 * 1401) 0 9 opLamP0 282 = opLamProfileRow 0 282 := by
  cega

/-- The stored row `283` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row283 :
    slotLookup (224 * 1401) 0 9 opLamP0 283 = opLamProfileRow 0 283 := by
  cega

/-- The stored row `284` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row284 :
    slotLookup (224 * 1401) 0 9 opLamP0 284 = opLamProfileRow 0 284 := by
  cega

/-- The stored row `285` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row285 :
    slotLookup (224 * 1401) 0 9 opLamP0 285 = opLamProfileRow 0 285 := by
  cega

/-- The stored row `286` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row286 :
    slotLookup (224 * 1401) 0 9 opLamP0 286 = opLamProfileRow 0 286 := by
  cega

/-- The stored row `287` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row287 :
    slotLookup (224 * 1401) 0 9 opLamP0 287 = opLamProfileRow 0 287 := by
  cega

/-- The stored row `288` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row288 :
    slotLookup (224 * 1401) 0 9 opLamP0 288 = opLamProfileRow 0 288 := by
  cega

/-- The stored row `289` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row289 :
    slotLookup (224 * 1401) 0 9 opLamP0 289 = opLamProfileRow 0 289 := by
  cega

/-- The stored row `290` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row290 :
    slotLookup (224 * 1401) 0 9 opLamP0 290 = opLamProfileRow 0 290 := by
  cega

/-- The stored row `291` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row291 :
    slotLookup (224 * 1401) 0 9 opLamP0 291 = opLamProfileRow 0 291 := by
  cega

/-- The stored row `292` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row292 :
    slotLookup (224 * 1401) 0 9 opLamP0 292 = opLamProfileRow 0 292 := by
  cega

/-- The stored row `293` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row293 :
    slotLookup (224 * 1401) 0 9 opLamP0 293 = opLamProfileRow 0 293 := by
  cega

/-- The stored row `294` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row294 :
    slotLookup (224 * 1401) 0 9 opLamP0 294 = opLamProfileRow 0 294 := by
  cega

/-- The stored row `295` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row295 :
    slotLookup (224 * 1401) 0 9 opLamP0 295 = opLamProfileRow 0 295 := by
  cega

/-- The stored row `296` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row296 :
    slotLookup (224 * 1401) 0 9 opLamP0 296 = opLamProfileRow 0 296 := by
  cega

/-- The stored row `297` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row297 :
    slotLookup (224 * 1401) 0 9 opLamP0 297 = opLamProfileRow 0 297 := by
  cega

/-- The stored row `298` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row298 :
    slotLookup (224 * 1401) 0 9 opLamP0 298 = opLamProfileRow 0 298 := by
  cega

/-- The stored row `299` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row299 :
    slotLookup (224 * 1401) 0 9 opLamP0 299 = opLamProfileRow 0 299 := by
  cega

/-- The stored rows `250` to `299` of the family `0` of the profile are the rows of the
program. -/
theorem opLamP0_rows05 {l : ℕ} (h0 : 250 ≤ l) (h1 : l < 300) :
    slotLookup (224 * 1401) 0 9 opLamP0 l = opLamProfileRow 0 l := by
  interval_cases l
  exacts [opLamP0_row250, opLamP0_row251, opLamP0_row252, opLamP0_row253, opLamP0_row254,
    opLamP0_row255, opLamP0_row256, opLamP0_row257, opLamP0_row258, opLamP0_row259,
    opLamP0_row260, opLamP0_row261, opLamP0_row262, opLamP0_row263, opLamP0_row264,
    opLamP0_row265, opLamP0_row266, opLamP0_row267, opLamP0_row268, opLamP0_row269,
    opLamP0_row270, opLamP0_row271, opLamP0_row272, opLamP0_row273, opLamP0_row274,
    opLamP0_row275, opLamP0_row276, opLamP0_row277, opLamP0_row278, opLamP0_row279,
    opLamP0_row280, opLamP0_row281, opLamP0_row282, opLamP0_row283, opLamP0_row284,
    opLamP0_row285, opLamP0_row286, opLamP0_row287, opLamP0_row288, opLamP0_row289,
    opLamP0_row290, opLamP0_row291, opLamP0_row292, opLamP0_row293, opLamP0_row294,
    opLamP0_row295, opLamP0_row296, opLamP0_row297, opLamP0_row298, opLamP0_row299]

end NavierStokes.Nonuniqueness.Exact.November
