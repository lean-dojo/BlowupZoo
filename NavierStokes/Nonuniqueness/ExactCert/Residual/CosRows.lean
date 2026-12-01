/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.CosRows0
public import NavierStokes.Nonuniqueness.ExactCert.Residual.CosRows1
public import NavierStokes.Nonuniqueness.ExactCert.Residual.CosRows2
public import NavierStokes.Nonuniqueness.ExactCert.Residual.CosRows3
public import NavierStokes.Nonuniqueness.ExactCert.Residual.CosRows4
public import NavierStokes.Nonuniqueness.ExactCert.Residual.CosRows5
public import NavierStokes.Nonuniqueness.ExactCert.Residual.CosRows6
public import NavierStokes.Nonuniqueness.ExactCert.Residual.CosRows7
public import NavierStokes.Nonuniqueness.ExactCert.Residual.CosRows8
public import NavierStokes.Nonuniqueness.ExactCert.Residual.CosRows9
public import NavierStokes.Nonuniqueness.ExactCert.Residual.CosRows10

/-!
# The cosines of the frequencies at the nodes in `θ`: the row of an index

## Motivation

The rows of the cosines of the frequencies at the nodes in `θ` are stored in 11 modules of at most
64 rows. Which stored number is the row of the index `i`?

## The idea

`cosRows i` selects the module by comparing `i` with the first index of each module, and that module
selects the literal by a balanced tree. The kernel reaches a row in at most 17 comparisons and never
shifts a number that holds other rows.

## Main results

* `cosRows` (one example, the tables of 350 angular modes and 1410 panels): the row of an index
  below 702.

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

/-- Row `i < 702` of the cosines of the frequencies at the nodes in `θ`. -/
def cosRows (i : ℕ) : ℕ :=
  cond (Nat.blt i 64) (cosRows0 i)
    (cond (Nat.blt i 128) (cosRows1 i)
    (cond (Nat.blt i 192) (cosRows2 i)
    (cond (Nat.blt i 256) (cosRows3 i)
    (cond (Nat.blt i 320) (cosRows4 i)
    (cond (Nat.blt i 384) (cosRows5 i)
    (cond (Nat.blt i 448) (cosRows6 i)
    (cond (Nat.blt i 512) (cosRows7 i)
    (cond (Nat.blt i 576) (cosRows8 i)
    (cond (Nat.blt i 640) (cosRows9 i)
    (cosRows10 i))))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
