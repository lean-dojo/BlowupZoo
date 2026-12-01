/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamProfile1

/-!
# The stored angular rows `300` to `349` of the family `1` of the profile

## Motivation

The literal `opLamP1` of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
was computed by compiled code. Are its rows `300` to `349` the rows of the program?

## The idea

The kernel computes each row `opLamProfileRow 1 l` from the table of central binomial
coefficients and compares it with the stored row, read by `slotLookup`. Each row is one
declaration, because the kernel keeps every value that it computes until the end of a
declaration.

## Main results

One example (the November data).

* `opLamP1_row300` to `opLamP1_row349`: one stored row each is the
  row of the program.
* `opLamP1_rows06`: the same for every row from `300` to `349`.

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

/-- The stored row `300` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row300 :
    slotLookup (224 * 1401) 0 9 opLamP1 300 = opLamProfileRow 1 300 := by
  cega

/-- The stored row `301` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row301 :
    slotLookup (224 * 1401) 0 9 opLamP1 301 = opLamProfileRow 1 301 := by
  cega

/-- The stored row `302` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row302 :
    slotLookup (224 * 1401) 0 9 opLamP1 302 = opLamProfileRow 1 302 := by
  cega

/-- The stored row `303` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row303 :
    slotLookup (224 * 1401) 0 9 opLamP1 303 = opLamProfileRow 1 303 := by
  cega

/-- The stored row `304` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row304 :
    slotLookup (224 * 1401) 0 9 opLamP1 304 = opLamProfileRow 1 304 := by
  cega

/-- The stored row `305` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row305 :
    slotLookup (224 * 1401) 0 9 opLamP1 305 = opLamProfileRow 1 305 := by
  cega

/-- The stored row `306` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row306 :
    slotLookup (224 * 1401) 0 9 opLamP1 306 = opLamProfileRow 1 306 := by
  cega

/-- The stored row `307` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row307 :
    slotLookup (224 * 1401) 0 9 opLamP1 307 = opLamProfileRow 1 307 := by
  cega

/-- The stored row `308` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row308 :
    slotLookup (224 * 1401) 0 9 opLamP1 308 = opLamProfileRow 1 308 := by
  cega

/-- The stored row `309` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row309 :
    slotLookup (224 * 1401) 0 9 opLamP1 309 = opLamProfileRow 1 309 := by
  cega

/-- The stored row `310` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row310 :
    slotLookup (224 * 1401) 0 9 opLamP1 310 = opLamProfileRow 1 310 := by
  cega

/-- The stored row `311` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row311 :
    slotLookup (224 * 1401) 0 9 opLamP1 311 = opLamProfileRow 1 311 := by
  cega

/-- The stored row `312` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row312 :
    slotLookup (224 * 1401) 0 9 opLamP1 312 = opLamProfileRow 1 312 := by
  cega

/-- The stored row `313` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row313 :
    slotLookup (224 * 1401) 0 9 opLamP1 313 = opLamProfileRow 1 313 := by
  cega

/-- The stored row `314` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row314 :
    slotLookup (224 * 1401) 0 9 opLamP1 314 = opLamProfileRow 1 314 := by
  cega

/-- The stored row `315` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row315 :
    slotLookup (224 * 1401) 0 9 opLamP1 315 = opLamProfileRow 1 315 := by
  cega

/-- The stored row `316` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row316 :
    slotLookup (224 * 1401) 0 9 opLamP1 316 = opLamProfileRow 1 316 := by
  cega

/-- The stored row `317` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row317 :
    slotLookup (224 * 1401) 0 9 opLamP1 317 = opLamProfileRow 1 317 := by
  cega

/-- The stored row `318` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row318 :
    slotLookup (224 * 1401) 0 9 opLamP1 318 = opLamProfileRow 1 318 := by
  cega

/-- The stored row `319` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row319 :
    slotLookup (224 * 1401) 0 9 opLamP1 319 = opLamProfileRow 1 319 := by
  cega

/-- The stored row `320` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row320 :
    slotLookup (224 * 1401) 0 9 opLamP1 320 = opLamProfileRow 1 320 := by
  cega

/-- The stored row `321` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row321 :
    slotLookup (224 * 1401) 0 9 opLamP1 321 = opLamProfileRow 1 321 := by
  cega

/-- The stored row `322` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row322 :
    slotLookup (224 * 1401) 0 9 opLamP1 322 = opLamProfileRow 1 322 := by
  cega

/-- The stored row `323` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row323 :
    slotLookup (224 * 1401) 0 9 opLamP1 323 = opLamProfileRow 1 323 := by
  cega

/-- The stored row `324` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row324 :
    slotLookup (224 * 1401) 0 9 opLamP1 324 = opLamProfileRow 1 324 := by
  cega

/-- The stored row `325` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row325 :
    slotLookup (224 * 1401) 0 9 opLamP1 325 = opLamProfileRow 1 325 := by
  cega

/-- The stored row `326` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row326 :
    slotLookup (224 * 1401) 0 9 opLamP1 326 = opLamProfileRow 1 326 := by
  cega

/-- The stored row `327` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row327 :
    slotLookup (224 * 1401) 0 9 opLamP1 327 = opLamProfileRow 1 327 := by
  cega

/-- The stored row `328` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row328 :
    slotLookup (224 * 1401) 0 9 opLamP1 328 = opLamProfileRow 1 328 := by
  cega

/-- The stored row `329` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row329 :
    slotLookup (224 * 1401) 0 9 opLamP1 329 = opLamProfileRow 1 329 := by
  cega

/-- The stored row `330` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row330 :
    slotLookup (224 * 1401) 0 9 opLamP1 330 = opLamProfileRow 1 330 := by
  cega

/-- The stored row `331` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row331 :
    slotLookup (224 * 1401) 0 9 opLamP1 331 = opLamProfileRow 1 331 := by
  cega

/-- The stored row `332` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row332 :
    slotLookup (224 * 1401) 0 9 opLamP1 332 = opLamProfileRow 1 332 := by
  cega

/-- The stored row `333` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row333 :
    slotLookup (224 * 1401) 0 9 opLamP1 333 = opLamProfileRow 1 333 := by
  cega

/-- The stored row `334` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row334 :
    slotLookup (224 * 1401) 0 9 opLamP1 334 = opLamProfileRow 1 334 := by
  cega

/-- The stored row `335` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row335 :
    slotLookup (224 * 1401) 0 9 opLamP1 335 = opLamProfileRow 1 335 := by
  cega

/-- The stored row `336` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row336 :
    slotLookup (224 * 1401) 0 9 opLamP1 336 = opLamProfileRow 1 336 := by
  cega

/-- The stored row `337` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row337 :
    slotLookup (224 * 1401) 0 9 opLamP1 337 = opLamProfileRow 1 337 := by
  cega

/-- The stored row `338` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row338 :
    slotLookup (224 * 1401) 0 9 opLamP1 338 = opLamProfileRow 1 338 := by
  cega

/-- The stored row `339` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row339 :
    slotLookup (224 * 1401) 0 9 opLamP1 339 = opLamProfileRow 1 339 := by
  cega

/-- The stored row `340` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row340 :
    slotLookup (224 * 1401) 0 9 opLamP1 340 = opLamProfileRow 1 340 := by
  cega

/-- The stored row `341` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row341 :
    slotLookup (224 * 1401) 0 9 opLamP1 341 = opLamProfileRow 1 341 := by
  cega

/-- The stored row `342` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row342 :
    slotLookup (224 * 1401) 0 9 opLamP1 342 = opLamProfileRow 1 342 := by
  cega

/-- The stored row `343` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row343 :
    slotLookup (224 * 1401) 0 9 opLamP1 343 = opLamProfileRow 1 343 := by
  cega

/-- The stored row `344` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row344 :
    slotLookup (224 * 1401) 0 9 opLamP1 344 = opLamProfileRow 1 344 := by
  cega

/-- The stored row `345` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row345 :
    slotLookup (224 * 1401) 0 9 opLamP1 345 = opLamProfileRow 1 345 := by
  cega

/-- The stored row `346` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row346 :
    slotLookup (224 * 1401) 0 9 opLamP1 346 = opLamProfileRow 1 346 := by
  cega

/-- The stored row `347` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row347 :
    slotLookup (224 * 1401) 0 9 opLamP1 347 = opLamProfileRow 1 347 := by
  cega

/-- The stored row `348` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row348 :
    slotLookup (224 * 1401) 0 9 opLamP1 348 = opLamProfileRow 1 348 := by
  cega

/-- The stored row `349` of the family `1` of the profile is the row of the program. -/
theorem opLamP1_row349 :
    slotLookup (224 * 1401) 0 9 opLamP1 349 = opLamProfileRow 1 349 := by
  cega

/-- The stored rows `300` to `349` of the family `1` of the profile are the rows of the
program. -/
theorem opLamP1_rows06 {l : ℕ} (h0 : 300 ≤ l) (h1 : l < 350) :
    slotLookup (224 * 1401) 0 9 opLamP1 l = opLamProfileRow 1 l := by
  interval_cases l
  exacts [opLamP1_row300, opLamP1_row301, opLamP1_row302, opLamP1_row303, opLamP1_row304,
    opLamP1_row305, opLamP1_row306, opLamP1_row307, opLamP1_row308, opLamP1_row309,
    opLamP1_row310, opLamP1_row311, opLamP1_row312, opLamP1_row313, opLamP1_row314,
    opLamP1_row315, opLamP1_row316, opLamP1_row317, opLamP1_row318, opLamP1_row319,
    opLamP1_row320, opLamP1_row321, opLamP1_row322, opLamP1_row323, opLamP1_row324,
    opLamP1_row325, opLamP1_row326, opLamP1_row327, opLamP1_row328, opLamP1_row329,
    opLamP1_row330, opLamP1_row331, opLamP1_row332, opLamP1_row333, opLamP1_row334,
    opLamP1_row335, opLamP1_row336, opLamP1_row337, opLamP1_row338, opLamP1_row339,
    opLamP1_row340, opLamP1_row341, opLamP1_row342, opLamP1_row343, opLamP1_row344,
    opLamP1_row345, opLamP1_row346, opLamP1_row347, opLamP1_row348, opLamP1_row349]

end NavierStokes.Nonuniqueness.Exact.November
