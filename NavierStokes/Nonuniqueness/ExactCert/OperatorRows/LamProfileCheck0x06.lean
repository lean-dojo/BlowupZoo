/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile0

/-!
# The stored angular rows `300` to `349` of the family `0` of the profile

## Motivation

The literal `opLamP0` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `300` to `349` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 0 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP0_row300` to `opLamP0_row349`: one stored row each is the
  row of the program.
* `opLamP0_rows06`: the same for every row from `300` to `349`.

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

/-- The stored row `300` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row300 :
    slotLookup (224 * 1401) 0 9 opLamP0 300 = opLamProfileRow 0 300 := by
  cega

/-- The stored row `301` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row301 :
    slotLookup (224 * 1401) 0 9 opLamP0 301 = opLamProfileRow 0 301 := by
  cega

/-- The stored row `302` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row302 :
    slotLookup (224 * 1401) 0 9 opLamP0 302 = opLamProfileRow 0 302 := by
  cega

/-- The stored row `303` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row303 :
    slotLookup (224 * 1401) 0 9 opLamP0 303 = opLamProfileRow 0 303 := by
  cega

/-- The stored row `304` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row304 :
    slotLookup (224 * 1401) 0 9 opLamP0 304 = opLamProfileRow 0 304 := by
  cega

/-- The stored row `305` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row305 :
    slotLookup (224 * 1401) 0 9 opLamP0 305 = opLamProfileRow 0 305 := by
  cega

/-- The stored row `306` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row306 :
    slotLookup (224 * 1401) 0 9 opLamP0 306 = opLamProfileRow 0 306 := by
  cega

/-- The stored row `307` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row307 :
    slotLookup (224 * 1401) 0 9 opLamP0 307 = opLamProfileRow 0 307 := by
  cega

/-- The stored row `308` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row308 :
    slotLookup (224 * 1401) 0 9 opLamP0 308 = opLamProfileRow 0 308 := by
  cega

/-- The stored row `309` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row309 :
    slotLookup (224 * 1401) 0 9 opLamP0 309 = opLamProfileRow 0 309 := by
  cega

/-- The stored row `310` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row310 :
    slotLookup (224 * 1401) 0 9 opLamP0 310 = opLamProfileRow 0 310 := by
  cega

/-- The stored row `311` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row311 :
    slotLookup (224 * 1401) 0 9 opLamP0 311 = opLamProfileRow 0 311 := by
  cega

/-- The stored row `312` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row312 :
    slotLookup (224 * 1401) 0 9 opLamP0 312 = opLamProfileRow 0 312 := by
  cega

/-- The stored row `313` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row313 :
    slotLookup (224 * 1401) 0 9 opLamP0 313 = opLamProfileRow 0 313 := by
  cega

/-- The stored row `314` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row314 :
    slotLookup (224 * 1401) 0 9 opLamP0 314 = opLamProfileRow 0 314 := by
  cega

/-- The stored row `315` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row315 :
    slotLookup (224 * 1401) 0 9 opLamP0 315 = opLamProfileRow 0 315 := by
  cega

/-- The stored row `316` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row316 :
    slotLookup (224 * 1401) 0 9 opLamP0 316 = opLamProfileRow 0 316 := by
  cega

/-- The stored row `317` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row317 :
    slotLookup (224 * 1401) 0 9 opLamP0 317 = opLamProfileRow 0 317 := by
  cega

/-- The stored row `318` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row318 :
    slotLookup (224 * 1401) 0 9 opLamP0 318 = opLamProfileRow 0 318 := by
  cega

/-- The stored row `319` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row319 :
    slotLookup (224 * 1401) 0 9 opLamP0 319 = opLamProfileRow 0 319 := by
  cega

/-- The stored row `320` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row320 :
    slotLookup (224 * 1401) 0 9 opLamP0 320 = opLamProfileRow 0 320 := by
  cega

/-- The stored row `321` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row321 :
    slotLookup (224 * 1401) 0 9 opLamP0 321 = opLamProfileRow 0 321 := by
  cega

/-- The stored row `322` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row322 :
    slotLookup (224 * 1401) 0 9 opLamP0 322 = opLamProfileRow 0 322 := by
  cega

/-- The stored row `323` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row323 :
    slotLookup (224 * 1401) 0 9 opLamP0 323 = opLamProfileRow 0 323 := by
  cega

/-- The stored row `324` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row324 :
    slotLookup (224 * 1401) 0 9 opLamP0 324 = opLamProfileRow 0 324 := by
  cega

/-- The stored row `325` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row325 :
    slotLookup (224 * 1401) 0 9 opLamP0 325 = opLamProfileRow 0 325 := by
  cega

/-- The stored row `326` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row326 :
    slotLookup (224 * 1401) 0 9 opLamP0 326 = opLamProfileRow 0 326 := by
  cega

/-- The stored row `327` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row327 :
    slotLookup (224 * 1401) 0 9 opLamP0 327 = opLamProfileRow 0 327 := by
  cega

/-- The stored row `328` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row328 :
    slotLookup (224 * 1401) 0 9 opLamP0 328 = opLamProfileRow 0 328 := by
  cega

/-- The stored row `329` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row329 :
    slotLookup (224 * 1401) 0 9 opLamP0 329 = opLamProfileRow 0 329 := by
  cega

/-- The stored row `330` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row330 :
    slotLookup (224 * 1401) 0 9 opLamP0 330 = opLamProfileRow 0 330 := by
  cega

/-- The stored row `331` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row331 :
    slotLookup (224 * 1401) 0 9 opLamP0 331 = opLamProfileRow 0 331 := by
  cega

/-- The stored row `332` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row332 :
    slotLookup (224 * 1401) 0 9 opLamP0 332 = opLamProfileRow 0 332 := by
  cega

/-- The stored row `333` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row333 :
    slotLookup (224 * 1401) 0 9 opLamP0 333 = opLamProfileRow 0 333 := by
  cega

/-- The stored row `334` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row334 :
    slotLookup (224 * 1401) 0 9 opLamP0 334 = opLamProfileRow 0 334 := by
  cega

/-- The stored row `335` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row335 :
    slotLookup (224 * 1401) 0 9 opLamP0 335 = opLamProfileRow 0 335 := by
  cega

/-- The stored row `336` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row336 :
    slotLookup (224 * 1401) 0 9 opLamP0 336 = opLamProfileRow 0 336 := by
  cega

/-- The stored row `337` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row337 :
    slotLookup (224 * 1401) 0 9 opLamP0 337 = opLamProfileRow 0 337 := by
  cega

/-- The stored row `338` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row338 :
    slotLookup (224 * 1401) 0 9 opLamP0 338 = opLamProfileRow 0 338 := by
  cega

/-- The stored row `339` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row339 :
    slotLookup (224 * 1401) 0 9 opLamP0 339 = opLamProfileRow 0 339 := by
  cega

/-- The stored row `340` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row340 :
    slotLookup (224 * 1401) 0 9 opLamP0 340 = opLamProfileRow 0 340 := by
  cega

/-- The stored row `341` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row341 :
    slotLookup (224 * 1401) 0 9 opLamP0 341 = opLamProfileRow 0 341 := by
  cega

/-- The stored row `342` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row342 :
    slotLookup (224 * 1401) 0 9 opLamP0 342 = opLamProfileRow 0 342 := by
  cega

/-- The stored row `343` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row343 :
    slotLookup (224 * 1401) 0 9 opLamP0 343 = opLamProfileRow 0 343 := by
  cega

/-- The stored row `344` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row344 :
    slotLookup (224 * 1401) 0 9 opLamP0 344 = opLamProfileRow 0 344 := by
  cega

/-- The stored row `345` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row345 :
    slotLookup (224 * 1401) 0 9 opLamP0 345 = opLamProfileRow 0 345 := by
  cega

/-- The stored row `346` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row346 :
    slotLookup (224 * 1401) 0 9 opLamP0 346 = opLamProfileRow 0 346 := by
  cega

/-- The stored row `347` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row347 :
    slotLookup (224 * 1401) 0 9 opLamP0 347 = opLamProfileRow 0 347 := by
  cega

/-- The stored row `348` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row348 :
    slotLookup (224 * 1401) 0 9 opLamP0 348 = opLamProfileRow 0 348 := by
  cega

/-- The stored row `349` of the family `0` of the profile is the row of the program. -/
theorem opLamP0_row349 :
    slotLookup (224 * 1401) 0 9 opLamP0 349 = opLamProfileRow 0 349 := by
  cega

/-- The stored rows `300` to `349` of the family `0` of the profile are the rows of the
program. -/
theorem opLamP0_rows06 {l : ℕ} (h0 : 300 ≤ l) (h1 : l < 350) :
    slotLookup (224 * 1401) 0 9 opLamP0 l = opLamProfileRow 0 l := by
  interval_cases l
  exacts [opLamP0_row300, opLamP0_row301, opLamP0_row302, opLamP0_row303, opLamP0_row304,
    opLamP0_row305, opLamP0_row306, opLamP0_row307, opLamP0_row308, opLamP0_row309,
    opLamP0_row310, opLamP0_row311, opLamP0_row312, opLamP0_row313, opLamP0_row314,
    opLamP0_row315, opLamP0_row316, opLamP0_row317, opLamP0_row318, opLamP0_row319,
    opLamP0_row320, opLamP0_row321, opLamP0_row322, opLamP0_row323, opLamP0_row324,
    opLamP0_row325, opLamP0_row326, opLamP0_row327, opLamP0_row328, opLamP0_row329,
    opLamP0_row330, opLamP0_row331, opLamP0_row332, opLamP0_row333, opLamP0_row334,
    opLamP0_row335, opLamP0_row336, opLamP0_row337, opLamP0_row338, opLamP0_row339,
    opLamP0_row340, opLamP0_row341, opLamP0_row342, opLamP0_row343, opLamP0_row344,
    opLamP0_row345, opLamP0_row346, opLamP0_row347, opLamP0_row348, opLamP0_row349]

end NavierStokes.Nonuniqueness.Exact.November
