/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.NovemberNumerators

/-!
# Numerators of a sector with fields that have no modes

## Motivation

The bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and
46) is tested on the cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩`. The node kernel pairs fields of one
list of sector data. The stored fields `Φ_j` are not combinations of ball modes: they enter as
tables. Which numerators does the kernel read for a list that holds the `25` odd eigenvectors
and, after them, fields that have a table and no modes?

## The idea

A field without modes has the coordinate `0` on every mode. So the numerators of the longer
list are those of the first `m` fields, followed by columns of zeros.

## Main results

Definitions only.

* `padNum m num k a` (all `m`, all numerators): `num k a` for `a < m` and `0` otherwise.
* `November.crossPsiNum` (one example): `padNum 25 oddPsiNum`, the numerators of `30` fields,
  the `25` odd eigenvectors of the November data and `5` columns of zeros.

## Relations

`oddPsiNum` is of `Exact/Forcing/NovemberNumerators.lean`. The generated modules of
`ExactCert/OddCross/` evaluate `rowCw oddRadialMode crossPsiNum` at the field stride `30`
(`Computation/Exact/generate-psi-data.py`, sector `cross`). `Exact/Forcing/CrossSector.lean`
proves what the rows of these numerators stand for.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-- **The numerators of `m` fields followed by columns of zeros**: `num k a` for a field
`a < m` and `0` for every later field, on every mode `k`. -/
def padNum (m : ℕ) (num : ℕ → ℕ → ℤ) (k a : ℕ) : ℤ :=
  if a < m then num k a else 0

end NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing

/-- **The numerators of the `30` fields of a block of the cross family**: the `25` odd
eigenvectors of the November data, then `5` columns of zeros for the fields that have a table
and no modes. -/
def crossPsiNum : ℕ → ℕ → ℤ := padNum 25 oddPsiNum

end NavierStokes.Nonuniqueness.Exact.November
