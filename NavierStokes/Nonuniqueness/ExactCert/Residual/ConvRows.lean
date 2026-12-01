/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.ConvRows0
public import NavierStokes.Nonuniqueness.ExactCert.Residual.ConvRows1
public import NavierStokes.Nonuniqueness.ExactCert.Residual.ConvRows2
public import NavierStokes.Nonuniqueness.ExactCert.Residual.ConvRows3
public import NavierStokes.Nonuniqueness.ExactCert.Residual.ConvRows4
public import NavierStokes.Nonuniqueness.ExactCert.Residual.ConvRows5
public import NavierStokes.Nonuniqueness.ExactCert.Residual.ConvRows6

/-!
# The conversion numerators over `2^1400`: the row of an index

## Motivation

The rows of the conversion numerators over `2^1400` are stored in 7 modules of at most 50 rows.
Which stored number is the row of the index `i`?

## The idea

`convRows i` selects the module by comparing `i` with the first index of each module, and that
module selects the literal by a balanced tree. The kernel reaches a row in at most 12 comparisons
and never shifts a number that holds other rows.

## Main results

* `convRows` (one example, the tables of 350 angular modes and 1410 panels): the row of an index
  below 350.

## Relations

The definitions of the rows are in `Residual.TableRows`. Level 8 stores its rows of 150 angular
modes and 612 panels the same way (`Profile/ThetaNodeRowTablesCos.lean`). `Residual.Instance` joins
the tables.

## What stays open

Nothing is proved here; the checks are in their own module.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- Row `i < 350` of the conversion numerators over `2^1400`. -/
def convRows (i : ℕ) : ℕ :=
  cond (Nat.blt i 50) (convRows0 i)
    (cond (Nat.blt i 100) (convRows1 i)
    (cond (Nat.blt i 150) (convRows2 i)
    (cond (Nat.blt i 200) (convRows3 i)
    (cond (Nat.blt i 250) (convRows4 i)
    (cond (Nat.blt i 300) (convRows5 i)
    (convRows6 i))))))

end NavierStokes.Nonuniqueness.Exact.Residual
