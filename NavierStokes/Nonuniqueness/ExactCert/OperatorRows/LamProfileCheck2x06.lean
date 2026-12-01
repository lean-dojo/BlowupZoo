/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile2

/-!
# The stored angular rows `300` to `349` of the family `2` of the profile

## Motivation

The literal `opLamP2` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `300` to `349` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 2 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP2_row300` to `opLamP2_row349`: one stored row each is the
  row of the program.
* `opLamP2_rows06`: the same for every row from `300` to `349`.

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

/-- The stored row `300` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row300 :
    slotLookup (224 * 1401) 0 9 opLamP2 300 = opLamProfileRow 2 300 := by
  cega

/-- The stored row `301` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row301 :
    slotLookup (224 * 1401) 0 9 opLamP2 301 = opLamProfileRow 2 301 := by
  cega

/-- The stored row `302` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row302 :
    slotLookup (224 * 1401) 0 9 opLamP2 302 = opLamProfileRow 2 302 := by
  cega

/-- The stored row `303` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row303 :
    slotLookup (224 * 1401) 0 9 opLamP2 303 = opLamProfileRow 2 303 := by
  cega

/-- The stored row `304` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row304 :
    slotLookup (224 * 1401) 0 9 opLamP2 304 = opLamProfileRow 2 304 := by
  cega

/-- The stored row `305` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row305 :
    slotLookup (224 * 1401) 0 9 opLamP2 305 = opLamProfileRow 2 305 := by
  cega

/-- The stored row `306` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row306 :
    slotLookup (224 * 1401) 0 9 opLamP2 306 = opLamProfileRow 2 306 := by
  cega

/-- The stored row `307` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row307 :
    slotLookup (224 * 1401) 0 9 opLamP2 307 = opLamProfileRow 2 307 := by
  cega

/-- The stored row `308` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row308 :
    slotLookup (224 * 1401) 0 9 opLamP2 308 = opLamProfileRow 2 308 := by
  cega

/-- The stored row `309` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row309 :
    slotLookup (224 * 1401) 0 9 opLamP2 309 = opLamProfileRow 2 309 := by
  cega

/-- The stored row `310` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row310 :
    slotLookup (224 * 1401) 0 9 opLamP2 310 = opLamProfileRow 2 310 := by
  cega

/-- The stored row `311` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row311 :
    slotLookup (224 * 1401) 0 9 opLamP2 311 = opLamProfileRow 2 311 := by
  cega

/-- The stored row `312` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row312 :
    slotLookup (224 * 1401) 0 9 opLamP2 312 = opLamProfileRow 2 312 := by
  cega

/-- The stored row `313` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row313 :
    slotLookup (224 * 1401) 0 9 opLamP2 313 = opLamProfileRow 2 313 := by
  cega

/-- The stored row `314` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row314 :
    slotLookup (224 * 1401) 0 9 opLamP2 314 = opLamProfileRow 2 314 := by
  cega

/-- The stored row `315` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row315 :
    slotLookup (224 * 1401) 0 9 opLamP2 315 = opLamProfileRow 2 315 := by
  cega

/-- The stored row `316` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row316 :
    slotLookup (224 * 1401) 0 9 opLamP2 316 = opLamProfileRow 2 316 := by
  cega

/-- The stored row `317` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row317 :
    slotLookup (224 * 1401) 0 9 opLamP2 317 = opLamProfileRow 2 317 := by
  cega

/-- The stored row `318` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row318 :
    slotLookup (224 * 1401) 0 9 opLamP2 318 = opLamProfileRow 2 318 := by
  cega

/-- The stored row `319` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row319 :
    slotLookup (224 * 1401) 0 9 opLamP2 319 = opLamProfileRow 2 319 := by
  cega

/-- The stored row `320` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row320 :
    slotLookup (224 * 1401) 0 9 opLamP2 320 = opLamProfileRow 2 320 := by
  cega

/-- The stored row `321` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row321 :
    slotLookup (224 * 1401) 0 9 opLamP2 321 = opLamProfileRow 2 321 := by
  cega

/-- The stored row `322` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row322 :
    slotLookup (224 * 1401) 0 9 opLamP2 322 = opLamProfileRow 2 322 := by
  cega

/-- The stored row `323` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row323 :
    slotLookup (224 * 1401) 0 9 opLamP2 323 = opLamProfileRow 2 323 := by
  cega

/-- The stored row `324` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row324 :
    slotLookup (224 * 1401) 0 9 opLamP2 324 = opLamProfileRow 2 324 := by
  cega

/-- The stored row `325` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row325 :
    slotLookup (224 * 1401) 0 9 opLamP2 325 = opLamProfileRow 2 325 := by
  cega

/-- The stored row `326` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row326 :
    slotLookup (224 * 1401) 0 9 opLamP2 326 = opLamProfileRow 2 326 := by
  cega

/-- The stored row `327` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row327 :
    slotLookup (224 * 1401) 0 9 opLamP2 327 = opLamProfileRow 2 327 := by
  cega

/-- The stored row `328` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row328 :
    slotLookup (224 * 1401) 0 9 opLamP2 328 = opLamProfileRow 2 328 := by
  cega

/-- The stored row `329` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row329 :
    slotLookup (224 * 1401) 0 9 opLamP2 329 = opLamProfileRow 2 329 := by
  cega

/-- The stored row `330` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row330 :
    slotLookup (224 * 1401) 0 9 opLamP2 330 = opLamProfileRow 2 330 := by
  cega

/-- The stored row `331` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row331 :
    slotLookup (224 * 1401) 0 9 opLamP2 331 = opLamProfileRow 2 331 := by
  cega

/-- The stored row `332` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row332 :
    slotLookup (224 * 1401) 0 9 opLamP2 332 = opLamProfileRow 2 332 := by
  cega

/-- The stored row `333` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row333 :
    slotLookup (224 * 1401) 0 9 opLamP2 333 = opLamProfileRow 2 333 := by
  cega

/-- The stored row `334` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row334 :
    slotLookup (224 * 1401) 0 9 opLamP2 334 = opLamProfileRow 2 334 := by
  cega

/-- The stored row `335` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row335 :
    slotLookup (224 * 1401) 0 9 opLamP2 335 = opLamProfileRow 2 335 := by
  cega

/-- The stored row `336` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row336 :
    slotLookup (224 * 1401) 0 9 opLamP2 336 = opLamProfileRow 2 336 := by
  cega

/-- The stored row `337` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row337 :
    slotLookup (224 * 1401) 0 9 opLamP2 337 = opLamProfileRow 2 337 := by
  cega

/-- The stored row `338` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row338 :
    slotLookup (224 * 1401) 0 9 opLamP2 338 = opLamProfileRow 2 338 := by
  cega

/-- The stored row `339` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row339 :
    slotLookup (224 * 1401) 0 9 opLamP2 339 = opLamProfileRow 2 339 := by
  cega

/-- The stored row `340` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row340 :
    slotLookup (224 * 1401) 0 9 opLamP2 340 = opLamProfileRow 2 340 := by
  cega

/-- The stored row `341` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row341 :
    slotLookup (224 * 1401) 0 9 opLamP2 341 = opLamProfileRow 2 341 := by
  cega

/-- The stored row `342` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row342 :
    slotLookup (224 * 1401) 0 9 opLamP2 342 = opLamProfileRow 2 342 := by
  cega

/-- The stored row `343` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row343 :
    slotLookup (224 * 1401) 0 9 opLamP2 343 = opLamProfileRow 2 343 := by
  cega

/-- The stored row `344` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row344 :
    slotLookup (224 * 1401) 0 9 opLamP2 344 = opLamProfileRow 2 344 := by
  cega

/-- The stored row `345` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row345 :
    slotLookup (224 * 1401) 0 9 opLamP2 345 = opLamProfileRow 2 345 := by
  cega

/-- The stored row `346` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row346 :
    slotLookup (224 * 1401) 0 9 opLamP2 346 = opLamProfileRow 2 346 := by
  cega

/-- The stored row `347` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row347 :
    slotLookup (224 * 1401) 0 9 opLamP2 347 = opLamProfileRow 2 347 := by
  cega

/-- The stored row `348` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row348 :
    slotLookup (224 * 1401) 0 9 opLamP2 348 = opLamProfileRow 2 348 := by
  cega

/-- The stored row `349` of the family `2` of the profile is the row of the program. -/
theorem opLamP2_row349 :
    slotLookup (224 * 1401) 0 9 opLamP2 349 = opLamProfileRow 2 349 := by
  cega

/-- The stored rows `300` to `349` of the family `2` of the profile are the rows of the
program. -/
theorem opLamP2_rows06 {l : ℕ} (h0 : 300 ≤ l) (h1 : l < 350) :
    slotLookup (224 * 1401) 0 9 opLamP2 l = opLamProfileRow 2 l := by
  interval_cases l
  exacts [opLamP2_row300, opLamP2_row301, opLamP2_row302, opLamP2_row303, opLamP2_row304,
    opLamP2_row305, opLamP2_row306, opLamP2_row307, opLamP2_row308, opLamP2_row309,
    opLamP2_row310, opLamP2_row311, opLamP2_row312, opLamP2_row313, opLamP2_row314,
    opLamP2_row315, opLamP2_row316, opLamP2_row317, opLamP2_row318, opLamP2_row319,
    opLamP2_row320, opLamP2_row321, opLamP2_row322, opLamP2_row323, opLamP2_row324,
    opLamP2_row325, opLamP2_row326, opLamP2_row327, opLamP2_row328, opLamP2_row329,
    opLamP2_row330, opLamP2_row331, opLamP2_row332, opLamP2_row333, opLamP2_row334,
    opLamP2_row335, opLamP2_row336, opLamP2_row337, opLamP2_row338, opLamP2_row339,
    opLamP2_row340, opLamP2_row341, opLamP2_row342, opLamP2_row343, opLamP2_row344,
    opLamP2_row345, opLamP2_row346, opLamP2_row347, opLamP2_row348, opLamP2_row349]

end NavierStokes.Nonuniqueness.Exact.November
