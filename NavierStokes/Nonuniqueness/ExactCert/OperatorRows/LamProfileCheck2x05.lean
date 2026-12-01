/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile2

/-!
# The stored angular rows `250` to `299` of the family `2` of the profile

## Motivation

The literal `opLamP2` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `250` to `299` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 2 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP2_row250` to `opLamP2_row299`: one stored row each is the
  row of the program.
* `opLamP2_rows05`: the same for every row from `250` to `299`.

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

/-- The stored row `250` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row250 :
    slotLookup (224 * 1401) 0 9 opLamP2 250 = opLamProfileRow 2 250 := by
  cega

/-- The stored row `251` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row251 :
    slotLookup (224 * 1401) 0 9 opLamP2 251 = opLamProfileRow 2 251 := by
  cega

/-- The stored row `252` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row252 :
    slotLookup (224 * 1401) 0 9 opLamP2 252 = opLamProfileRow 2 252 := by
  cega

/-- The stored row `253` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row253 :
    slotLookup (224 * 1401) 0 9 opLamP2 253 = opLamProfileRow 2 253 := by
  cega

/-- The stored row `254` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row254 :
    slotLookup (224 * 1401) 0 9 opLamP2 254 = opLamProfileRow 2 254 := by
  cega

/-- The stored row `255` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row255 :
    slotLookup (224 * 1401) 0 9 opLamP2 255 = opLamProfileRow 2 255 := by
  cega

/-- The stored row `256` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row256 :
    slotLookup (224 * 1401) 0 9 opLamP2 256 = opLamProfileRow 2 256 := by
  cega

/-- The stored row `257` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row257 :
    slotLookup (224 * 1401) 0 9 opLamP2 257 = opLamProfileRow 2 257 := by
  cega

/-- The stored row `258` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row258 :
    slotLookup (224 * 1401) 0 9 opLamP2 258 = opLamProfileRow 2 258 := by
  cega

/-- The stored row `259` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row259 :
    slotLookup (224 * 1401) 0 9 opLamP2 259 = opLamProfileRow 2 259 := by
  cega

/-- The stored row `260` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row260 :
    slotLookup (224 * 1401) 0 9 opLamP2 260 = opLamProfileRow 2 260 := by
  cega

/-- The stored row `261` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row261 :
    slotLookup (224 * 1401) 0 9 opLamP2 261 = opLamProfileRow 2 261 := by
  cega

/-- The stored row `262` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row262 :
    slotLookup (224 * 1401) 0 9 opLamP2 262 = opLamProfileRow 2 262 := by
  cega

/-- The stored row `263` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row263 :
    slotLookup (224 * 1401) 0 9 opLamP2 263 = opLamProfileRow 2 263 := by
  cega

/-- The stored row `264` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row264 :
    slotLookup (224 * 1401) 0 9 opLamP2 264 = opLamProfileRow 2 264 := by
  cega

/-- The stored row `265` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row265 :
    slotLookup (224 * 1401) 0 9 opLamP2 265 = opLamProfileRow 2 265 := by
  cega

/-- The stored row `266` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row266 :
    slotLookup (224 * 1401) 0 9 opLamP2 266 = opLamProfileRow 2 266 := by
  cega

/-- The stored row `267` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row267 :
    slotLookup (224 * 1401) 0 9 opLamP2 267 = opLamProfileRow 2 267 := by
  cega

/-- The stored row `268` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row268 :
    slotLookup (224 * 1401) 0 9 opLamP2 268 = opLamProfileRow 2 268 := by
  cega

/-- The stored row `269` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row269 :
    slotLookup (224 * 1401) 0 9 opLamP2 269 = opLamProfileRow 2 269 := by
  cega

/-- The stored row `270` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row270 :
    slotLookup (224 * 1401) 0 9 opLamP2 270 = opLamProfileRow 2 270 := by
  cega

/-- The stored row `271` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row271 :
    slotLookup (224 * 1401) 0 9 opLamP2 271 = opLamProfileRow 2 271 := by
  cega

/-- The stored row `272` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row272 :
    slotLookup (224 * 1401) 0 9 opLamP2 272 = opLamProfileRow 2 272 := by
  cega

/-- The stored row `273` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row273 :
    slotLookup (224 * 1401) 0 9 opLamP2 273 = opLamProfileRow 2 273 := by
  cega

/-- The stored row `274` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row274 :
    slotLookup (224 * 1401) 0 9 opLamP2 274 = opLamProfileRow 2 274 := by
  cega

/-- The stored row `275` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row275 :
    slotLookup (224 * 1401) 0 9 opLamP2 275 = opLamProfileRow 2 275 := by
  cega

/-- The stored row `276` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row276 :
    slotLookup (224 * 1401) 0 9 opLamP2 276 = opLamProfileRow 2 276 := by
  cega

/-- The stored row `277` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row277 :
    slotLookup (224 * 1401) 0 9 opLamP2 277 = opLamProfileRow 2 277 := by
  cega

/-- The stored row `278` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row278 :
    slotLookup (224 * 1401) 0 9 opLamP2 278 = opLamProfileRow 2 278 := by
  cega

/-- The stored row `279` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row279 :
    slotLookup (224 * 1401) 0 9 opLamP2 279 = opLamProfileRow 2 279 := by
  cega

/-- The stored row `280` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row280 :
    slotLookup (224 * 1401) 0 9 opLamP2 280 = opLamProfileRow 2 280 := by
  cega

/-- The stored row `281` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row281 :
    slotLookup (224 * 1401) 0 9 opLamP2 281 = opLamProfileRow 2 281 := by
  cega

/-- The stored row `282` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row282 :
    slotLookup (224 * 1401) 0 9 opLamP2 282 = opLamProfileRow 2 282 := by
  cega

/-- The stored row `283` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row283 :
    slotLookup (224 * 1401) 0 9 opLamP2 283 = opLamProfileRow 2 283 := by
  cega

/-- The stored row `284` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row284 :
    slotLookup (224 * 1401) 0 9 opLamP2 284 = opLamProfileRow 2 284 := by
  cega

/-- The stored row `285` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row285 :
    slotLookup (224 * 1401) 0 9 opLamP2 285 = opLamProfileRow 2 285 := by
  cega

/-- The stored row `286` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row286 :
    slotLookup (224 * 1401) 0 9 opLamP2 286 = opLamProfileRow 2 286 := by
  cega

/-- The stored row `287` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row287 :
    slotLookup (224 * 1401) 0 9 opLamP2 287 = opLamProfileRow 2 287 := by
  cega

/-- The stored row `288` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row288 :
    slotLookup (224 * 1401) 0 9 opLamP2 288 = opLamProfileRow 2 288 := by
  cega

/-- The stored row `289` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row289 :
    slotLookup (224 * 1401) 0 9 opLamP2 289 = opLamProfileRow 2 289 := by
  cega

/-- The stored row `290` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row290 :
    slotLookup (224 * 1401) 0 9 opLamP2 290 = opLamProfileRow 2 290 := by
  cega

/-- The stored row `291` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row291 :
    slotLookup (224 * 1401) 0 9 opLamP2 291 = opLamProfileRow 2 291 := by
  cega

/-- The stored row `292` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row292 :
    slotLookup (224 * 1401) 0 9 opLamP2 292 = opLamProfileRow 2 292 := by
  cega

/-- The stored row `293` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row293 :
    slotLookup (224 * 1401) 0 9 opLamP2 293 = opLamProfileRow 2 293 := by
  cega

/-- The stored row `294` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row294 :
    slotLookup (224 * 1401) 0 9 opLamP2 294 = opLamProfileRow 2 294 := by
  cega

/-- The stored row `295` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row295 :
    slotLookup (224 * 1401) 0 9 opLamP2 295 = opLamProfileRow 2 295 := by
  cega

/-- The stored row `296` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row296 :
    slotLookup (224 * 1401) 0 9 opLamP2 296 = opLamProfileRow 2 296 := by
  cega

/-- The stored row `297` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row297 :
    slotLookup (224 * 1401) 0 9 opLamP2 297 = opLamProfileRow 2 297 := by
  cega

/-- The stored row `298` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row298 :
    slotLookup (224 * 1401) 0 9 opLamP2 298 = opLamProfileRow 2 298 := by
  cega

/-- The stored row `299` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row299 :
    slotLookup (224 * 1401) 0 9 opLamP2 299 = opLamProfileRow 2 299 := by
  cega

/-- The stored rows `250` to `299` of the family `2` of the profile are the rows of the
program. -/
theorem opLamP2_rows05 {l : ℕ} (h0 : 250 ≤ l) (h1 : l < 300) :
    slotLookup (224 * 1401) 0 9 opLamP2 l = opLamProfileRow 2 l := by
  interval_cases l
  exacts [opLamP2_row250, opLamP2_row251, opLamP2_row252, opLamP2_row253, opLamP2_row254,
    opLamP2_row255, opLamP2_row256, opLamP2_row257, opLamP2_row258, opLamP2_row259,
    opLamP2_row260, opLamP2_row261, opLamP2_row262, opLamP2_row263, opLamP2_row264,
    opLamP2_row265, opLamP2_row266, opLamP2_row267, opLamP2_row268, opLamP2_row269,
    opLamP2_row270, opLamP2_row271, opLamP2_row272, opLamP2_row273, opLamP2_row274,
    opLamP2_row275, opLamP2_row276, opLamP2_row277, opLamP2_row278, opLamP2_row279,
    opLamP2_row280, opLamP2_row281, opLamP2_row282, opLamP2_row283, opLamP2_row284,
    opLamP2_row285, opLamP2_row286, opLamP2_row287, opLamP2_row288, opLamP2_row289,
    opLamP2_row290, opLamP2_row291, opLamP2_row292, opLamP2_row293, opLamP2_row294,
    opLamP2_row295, opLamP2_row296, opLamP2_row297, opLamP2_row298, opLamP2_row299]

end NavierStokes.Nonuniqueness.Exact.November
