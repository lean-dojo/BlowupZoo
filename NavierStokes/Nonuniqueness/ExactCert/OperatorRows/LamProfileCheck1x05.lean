/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile1

/-!
# The stored angular rows `250` to `299` of the family `1` of the profile

## Motivation

The literal `opLamP1` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `250` to `299` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 1 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP1_row250` to `opLamP1_row299`: one stored row each is the
  row of the program.
* `opLamP1_rows05`: the same for every row from `250` to `299`.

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

/-- The stored row `250` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row250 :
    slotLookup (224 * 1401) 0 9 opLamP1 250 = opLamProfileRow 1 250 := by
  cega

/-- The stored row `251` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row251 :
    slotLookup (224 * 1401) 0 9 opLamP1 251 = opLamProfileRow 1 251 := by
  cega

/-- The stored row `252` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row252 :
    slotLookup (224 * 1401) 0 9 opLamP1 252 = opLamProfileRow 1 252 := by
  cega

/-- The stored row `253` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row253 :
    slotLookup (224 * 1401) 0 9 opLamP1 253 = opLamProfileRow 1 253 := by
  cega

/-- The stored row `254` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row254 :
    slotLookup (224 * 1401) 0 9 opLamP1 254 = opLamProfileRow 1 254 := by
  cega

/-- The stored row `255` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row255 :
    slotLookup (224 * 1401) 0 9 opLamP1 255 = opLamProfileRow 1 255 := by
  cega

/-- The stored row `256` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row256 :
    slotLookup (224 * 1401) 0 9 opLamP1 256 = opLamProfileRow 1 256 := by
  cega

/-- The stored row `257` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row257 :
    slotLookup (224 * 1401) 0 9 opLamP1 257 = opLamProfileRow 1 257 := by
  cega

/-- The stored row `258` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row258 :
    slotLookup (224 * 1401) 0 9 opLamP1 258 = opLamProfileRow 1 258 := by
  cega

/-- The stored row `259` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row259 :
    slotLookup (224 * 1401) 0 9 opLamP1 259 = opLamProfileRow 1 259 := by
  cega

/-- The stored row `260` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row260 :
    slotLookup (224 * 1401) 0 9 opLamP1 260 = opLamProfileRow 1 260 := by
  cega

/-- The stored row `261` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row261 :
    slotLookup (224 * 1401) 0 9 opLamP1 261 = opLamProfileRow 1 261 := by
  cega

/-- The stored row `262` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row262 :
    slotLookup (224 * 1401) 0 9 opLamP1 262 = opLamProfileRow 1 262 := by
  cega

/-- The stored row `263` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row263 :
    slotLookup (224 * 1401) 0 9 opLamP1 263 = opLamProfileRow 1 263 := by
  cega

/-- The stored row `264` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row264 :
    slotLookup (224 * 1401) 0 9 opLamP1 264 = opLamProfileRow 1 264 := by
  cega

/-- The stored row `265` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row265 :
    slotLookup (224 * 1401) 0 9 opLamP1 265 = opLamProfileRow 1 265 := by
  cega

/-- The stored row `266` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row266 :
    slotLookup (224 * 1401) 0 9 opLamP1 266 = opLamProfileRow 1 266 := by
  cega

/-- The stored row `267` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row267 :
    slotLookup (224 * 1401) 0 9 opLamP1 267 = opLamProfileRow 1 267 := by
  cega

/-- The stored row `268` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row268 :
    slotLookup (224 * 1401) 0 9 opLamP1 268 = opLamProfileRow 1 268 := by
  cega

/-- The stored row `269` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row269 :
    slotLookup (224 * 1401) 0 9 opLamP1 269 = opLamProfileRow 1 269 := by
  cega

/-- The stored row `270` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row270 :
    slotLookup (224 * 1401) 0 9 opLamP1 270 = opLamProfileRow 1 270 := by
  cega

/-- The stored row `271` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row271 :
    slotLookup (224 * 1401) 0 9 opLamP1 271 = opLamProfileRow 1 271 := by
  cega

/-- The stored row `272` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row272 :
    slotLookup (224 * 1401) 0 9 opLamP1 272 = opLamProfileRow 1 272 := by
  cega

/-- The stored row `273` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row273 :
    slotLookup (224 * 1401) 0 9 opLamP1 273 = opLamProfileRow 1 273 := by
  cega

/-- The stored row `274` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row274 :
    slotLookup (224 * 1401) 0 9 opLamP1 274 = opLamProfileRow 1 274 := by
  cega

/-- The stored row `275` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row275 :
    slotLookup (224 * 1401) 0 9 opLamP1 275 = opLamProfileRow 1 275 := by
  cega

/-- The stored row `276` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row276 :
    slotLookup (224 * 1401) 0 9 opLamP1 276 = opLamProfileRow 1 276 := by
  cega

/-- The stored row `277` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row277 :
    slotLookup (224 * 1401) 0 9 opLamP1 277 = opLamProfileRow 1 277 := by
  cega

/-- The stored row `278` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row278 :
    slotLookup (224 * 1401) 0 9 opLamP1 278 = opLamProfileRow 1 278 := by
  cega

/-- The stored row `279` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row279 :
    slotLookup (224 * 1401) 0 9 opLamP1 279 = opLamProfileRow 1 279 := by
  cega

/-- The stored row `280` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row280 :
    slotLookup (224 * 1401) 0 9 opLamP1 280 = opLamProfileRow 1 280 := by
  cega

/-- The stored row `281` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row281 :
    slotLookup (224 * 1401) 0 9 opLamP1 281 = opLamProfileRow 1 281 := by
  cega

/-- The stored row `282` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row282 :
    slotLookup (224 * 1401) 0 9 opLamP1 282 = opLamProfileRow 1 282 := by
  cega

/-- The stored row `283` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row283 :
    slotLookup (224 * 1401) 0 9 opLamP1 283 = opLamProfileRow 1 283 := by
  cega

/-- The stored row `284` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row284 :
    slotLookup (224 * 1401) 0 9 opLamP1 284 = opLamProfileRow 1 284 := by
  cega

/-- The stored row `285` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row285 :
    slotLookup (224 * 1401) 0 9 opLamP1 285 = opLamProfileRow 1 285 := by
  cega

/-- The stored row `286` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row286 :
    slotLookup (224 * 1401) 0 9 opLamP1 286 = opLamProfileRow 1 286 := by
  cega

/-- The stored row `287` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row287 :
    slotLookup (224 * 1401) 0 9 opLamP1 287 = opLamProfileRow 1 287 := by
  cega

/-- The stored row `288` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row288 :
    slotLookup (224 * 1401) 0 9 opLamP1 288 = opLamProfileRow 1 288 := by
  cega

/-- The stored row `289` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row289 :
    slotLookup (224 * 1401) 0 9 opLamP1 289 = opLamProfileRow 1 289 := by
  cega

/-- The stored row `290` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row290 :
    slotLookup (224 * 1401) 0 9 opLamP1 290 = opLamProfileRow 1 290 := by
  cega

/-- The stored row `291` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row291 :
    slotLookup (224 * 1401) 0 9 opLamP1 291 = opLamProfileRow 1 291 := by
  cega

/-- The stored row `292` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row292 :
    slotLookup (224 * 1401) 0 9 opLamP1 292 = opLamProfileRow 1 292 := by
  cega

/-- The stored row `293` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row293 :
    slotLookup (224 * 1401) 0 9 opLamP1 293 = opLamProfileRow 1 293 := by
  cega

/-- The stored row `294` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row294 :
    slotLookup (224 * 1401) 0 9 opLamP1 294 = opLamProfileRow 1 294 := by
  cega

/-- The stored row `295` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row295 :
    slotLookup (224 * 1401) 0 9 opLamP1 295 = opLamProfileRow 1 295 := by
  cega

/-- The stored row `296` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row296 :
    slotLookup (224 * 1401) 0 9 opLamP1 296 = opLamProfileRow 1 296 := by
  cega

/-- The stored row `297` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row297 :
    slotLookup (224 * 1401) 0 9 opLamP1 297 = opLamProfileRow 1 297 := by
  cega

/-- The stored row `298` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row298 :
    slotLookup (224 * 1401) 0 9 opLamP1 298 = opLamProfileRow 1 298 := by
  cega

/-- The stored row `299` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row299 :
    slotLookup (224 * 1401) 0 9 opLamP1 299 = opLamProfileRow 1 299 := by
  cega

/-- The stored rows `250` to `299` of the family `1` of the profile are the rows of the
program. -/
theorem opLamP1_rows05 {l : ℕ} (h0 : 250 ≤ l) (h1 : l < 300) :
    slotLookup (224 * 1401) 0 9 opLamP1 l = opLamProfileRow 1 l := by
  interval_cases l
  exacts [opLamP1_row250, opLamP1_row251, opLamP1_row252, opLamP1_row253, opLamP1_row254,
    opLamP1_row255, opLamP1_row256, opLamP1_row257, opLamP1_row258, opLamP1_row259,
    opLamP1_row260, opLamP1_row261, opLamP1_row262, opLamP1_row263, opLamP1_row264,
    opLamP1_row265, opLamP1_row266, opLamP1_row267, opLamP1_row268, opLamP1_row269,
    opLamP1_row270, opLamP1_row271, opLamP1_row272, opLamP1_row273, opLamP1_row274,
    opLamP1_row275, opLamP1_row276, opLamP1_row277, opLamP1_row278, opLamP1_row279,
    opLamP1_row280, opLamP1_row281, opLamP1_row282, opLamP1_row283, opLamP1_row284,
    opLamP1_row285, opLamP1_row286, opLamP1_row287, opLamP1_row288, opLamP1_row289,
    opLamP1_row290, opLamP1_row291, opLamP1_row292, opLamP1_row293, opLamP1_row294,
    opLamP1_row295, opLamP1_row296, opLamP1_row297, opLamP1_row298, opLamP1_row299]

end NavierStokes.Nonuniqueness.Exact.November
