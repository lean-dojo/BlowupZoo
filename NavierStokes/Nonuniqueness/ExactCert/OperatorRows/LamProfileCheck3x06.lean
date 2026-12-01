/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile3

/-!
# The stored angular rows `300` to `349` of the family `3` of the profile

## Motivation

The literal `opLamP3` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `300` to `349` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 3 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP3_row300` to `opLamP3_row349`: one stored row each is the
  row of the program.
* `opLamP3_rows06`: the same for every row from `300` to `349`.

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

/-- The stored row `300` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row300 :
    slotLookup (224 * 1401) 0 9 opLamP3 300 = opLamProfileRow 3 300 := by
  cega

/-- The stored row `301` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row301 :
    slotLookup (224 * 1401) 0 9 opLamP3 301 = opLamProfileRow 3 301 := by
  cega

/-- The stored row `302` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row302 :
    slotLookup (224 * 1401) 0 9 opLamP3 302 = opLamProfileRow 3 302 := by
  cega

/-- The stored row `303` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row303 :
    slotLookup (224 * 1401) 0 9 opLamP3 303 = opLamProfileRow 3 303 := by
  cega

/-- The stored row `304` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row304 :
    slotLookup (224 * 1401) 0 9 opLamP3 304 = opLamProfileRow 3 304 := by
  cega

/-- The stored row `305` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row305 :
    slotLookup (224 * 1401) 0 9 opLamP3 305 = opLamProfileRow 3 305 := by
  cega

/-- The stored row `306` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row306 :
    slotLookup (224 * 1401) 0 9 opLamP3 306 = opLamProfileRow 3 306 := by
  cega

/-- The stored row `307` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row307 :
    slotLookup (224 * 1401) 0 9 opLamP3 307 = opLamProfileRow 3 307 := by
  cega

/-- The stored row `308` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row308 :
    slotLookup (224 * 1401) 0 9 opLamP3 308 = opLamProfileRow 3 308 := by
  cega

/-- The stored row `309` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row309 :
    slotLookup (224 * 1401) 0 9 opLamP3 309 = opLamProfileRow 3 309 := by
  cega

/-- The stored row `310` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row310 :
    slotLookup (224 * 1401) 0 9 opLamP3 310 = opLamProfileRow 3 310 := by
  cega

/-- The stored row `311` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row311 :
    slotLookup (224 * 1401) 0 9 opLamP3 311 = opLamProfileRow 3 311 := by
  cega

/-- The stored row `312` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row312 :
    slotLookup (224 * 1401) 0 9 opLamP3 312 = opLamProfileRow 3 312 := by
  cega

/-- The stored row `313` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row313 :
    slotLookup (224 * 1401) 0 9 opLamP3 313 = opLamProfileRow 3 313 := by
  cega

/-- The stored row `314` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row314 :
    slotLookup (224 * 1401) 0 9 opLamP3 314 = opLamProfileRow 3 314 := by
  cega

/-- The stored row `315` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row315 :
    slotLookup (224 * 1401) 0 9 opLamP3 315 = opLamProfileRow 3 315 := by
  cega

/-- The stored row `316` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row316 :
    slotLookup (224 * 1401) 0 9 opLamP3 316 = opLamProfileRow 3 316 := by
  cega

/-- The stored row `317` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row317 :
    slotLookup (224 * 1401) 0 9 opLamP3 317 = opLamProfileRow 3 317 := by
  cega

/-- The stored row `318` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row318 :
    slotLookup (224 * 1401) 0 9 opLamP3 318 = opLamProfileRow 3 318 := by
  cega

/-- The stored row `319` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row319 :
    slotLookup (224 * 1401) 0 9 opLamP3 319 = opLamProfileRow 3 319 := by
  cega

/-- The stored row `320` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row320 :
    slotLookup (224 * 1401) 0 9 opLamP3 320 = opLamProfileRow 3 320 := by
  cega

/-- The stored row `321` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row321 :
    slotLookup (224 * 1401) 0 9 opLamP3 321 = opLamProfileRow 3 321 := by
  cega

/-- The stored row `322` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row322 :
    slotLookup (224 * 1401) 0 9 opLamP3 322 = opLamProfileRow 3 322 := by
  cega

/-- The stored row `323` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row323 :
    slotLookup (224 * 1401) 0 9 opLamP3 323 = opLamProfileRow 3 323 := by
  cega

/-- The stored row `324` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row324 :
    slotLookup (224 * 1401) 0 9 opLamP3 324 = opLamProfileRow 3 324 := by
  cega

/-- The stored row `325` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row325 :
    slotLookup (224 * 1401) 0 9 opLamP3 325 = opLamProfileRow 3 325 := by
  cega

/-- The stored row `326` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row326 :
    slotLookup (224 * 1401) 0 9 opLamP3 326 = opLamProfileRow 3 326 := by
  cega

/-- The stored row `327` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row327 :
    slotLookup (224 * 1401) 0 9 opLamP3 327 = opLamProfileRow 3 327 := by
  cega

/-- The stored row `328` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row328 :
    slotLookup (224 * 1401) 0 9 opLamP3 328 = opLamProfileRow 3 328 := by
  cega

/-- The stored row `329` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row329 :
    slotLookup (224 * 1401) 0 9 opLamP3 329 = opLamProfileRow 3 329 := by
  cega

/-- The stored row `330` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row330 :
    slotLookup (224 * 1401) 0 9 opLamP3 330 = opLamProfileRow 3 330 := by
  cega

/-- The stored row `331` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row331 :
    slotLookup (224 * 1401) 0 9 opLamP3 331 = opLamProfileRow 3 331 := by
  cega

/-- The stored row `332` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row332 :
    slotLookup (224 * 1401) 0 9 opLamP3 332 = opLamProfileRow 3 332 := by
  cega

/-- The stored row `333` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row333 :
    slotLookup (224 * 1401) 0 9 opLamP3 333 = opLamProfileRow 3 333 := by
  cega

/-- The stored row `334` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row334 :
    slotLookup (224 * 1401) 0 9 opLamP3 334 = opLamProfileRow 3 334 := by
  cega

/-- The stored row `335` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row335 :
    slotLookup (224 * 1401) 0 9 opLamP3 335 = opLamProfileRow 3 335 := by
  cega

/-- The stored row `336` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row336 :
    slotLookup (224 * 1401) 0 9 opLamP3 336 = opLamProfileRow 3 336 := by
  cega

/-- The stored row `337` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row337 :
    slotLookup (224 * 1401) 0 9 opLamP3 337 = opLamProfileRow 3 337 := by
  cega

/-- The stored row `338` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row338 :
    slotLookup (224 * 1401) 0 9 opLamP3 338 = opLamProfileRow 3 338 := by
  cega

/-- The stored row `339` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row339 :
    slotLookup (224 * 1401) 0 9 opLamP3 339 = opLamProfileRow 3 339 := by
  cega

/-- The stored row `340` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row340 :
    slotLookup (224 * 1401) 0 9 opLamP3 340 = opLamProfileRow 3 340 := by
  cega

/-- The stored row `341` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row341 :
    slotLookup (224 * 1401) 0 9 opLamP3 341 = opLamProfileRow 3 341 := by
  cega

/-- The stored row `342` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row342 :
    slotLookup (224 * 1401) 0 9 opLamP3 342 = opLamProfileRow 3 342 := by
  cega

/-- The stored row `343` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row343 :
    slotLookup (224 * 1401) 0 9 opLamP3 343 = opLamProfileRow 3 343 := by
  cega

/-- The stored row `344` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row344 :
    slotLookup (224 * 1401) 0 9 opLamP3 344 = opLamProfileRow 3 344 := by
  cega

/-- The stored row `345` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row345 :
    slotLookup (224 * 1401) 0 9 opLamP3 345 = opLamProfileRow 3 345 := by
  cega

/-- The stored row `346` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row346 :
    slotLookup (224 * 1401) 0 9 opLamP3 346 = opLamProfileRow 3 346 := by
  cega

/-- The stored row `347` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row347 :
    slotLookup (224 * 1401) 0 9 opLamP3 347 = opLamProfileRow 3 347 := by
  cega

/-- The stored row `348` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row348 :
    slotLookup (224 * 1401) 0 9 opLamP3 348 = opLamProfileRow 3 348 := by
  cega

/-- The stored row `349` of the family `3` of the profile is the row of the program. -/
theorem opLamP3_row349 :
    slotLookup (224 * 1401) 0 9 opLamP3 349 = opLamProfileRow 3 349 := by
  cega

/-- The stored rows `300` to `349` of the family `3` of the profile are the rows of the
program. -/
theorem opLamP3_rows06 {l : ℕ} (h0 : 300 ≤ l) (h1 : l < 350) :
    slotLookup (224 * 1401) 0 9 opLamP3 l = opLamProfileRow 3 l := by
  interval_cases l
  exacts [opLamP3_row300, opLamP3_row301, opLamP3_row302, opLamP3_row303, opLamP3_row304,
    opLamP3_row305, opLamP3_row306, opLamP3_row307, opLamP3_row308, opLamP3_row309,
    opLamP3_row310, opLamP3_row311, opLamP3_row312, opLamP3_row313, opLamP3_row314,
    opLamP3_row315, opLamP3_row316, opLamP3_row317, opLamP3_row318, opLamP3_row319,
    opLamP3_row320, opLamP3_row321, opLamP3_row322, opLamP3_row323, opLamP3_row324,
    opLamP3_row325, opLamP3_row326, opLamP3_row327, opLamP3_row328, opLamP3_row329,
    opLamP3_row330, opLamP3_row331, opLamP3_row332, opLamP3_row333, opLamP3_row334,
    opLamP3_row335, opLamP3_row336, opLamP3_row337, opLamP3_row338, opLamP3_row339,
    opLamP3_row340, opLamP3_row341, opLamP3_row342, opLamP3_row343, opLamP3_row344,
    opLamP3_row345, opLamP3_row346, opLamP3_row347, opLamP3_row348, opLamP3_row349]

end NavierStokes.Nonuniqueness.Exact.November
