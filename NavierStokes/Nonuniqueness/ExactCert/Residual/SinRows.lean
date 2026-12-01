/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinRows0
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinRows1
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinRows2
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinRows3
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinRows4
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinRows5
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinRows6
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinRows7
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinRows8
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinRows9
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinRows10

/-!
# The sines of the frequencies at the nodes in `θ`: the row of an index

## Motivation

The rows of the sines of the frequencies at the nodes in `θ` are stored in 11 modules of at most 64
rows. Which stored number is the row of the index `i`?

## The idea

`sinRows i` selects the module by comparing `i` with the first index of each module, and that module
selects the literal by a balanced tree. The kernel reaches a row in at most 17 comparisons and never
shifts a number that holds other rows.

## Main results

* `sinRows` (one example, the tables of 350 angular modes and 1410 panels): the row of an index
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

/-- Row `i < 702` of the sines of the frequencies at the nodes in `θ`. -/
def sinRows (i : ℕ) : ℕ :=
  cond (Nat.blt i 64) (sinRows0 i)
    (cond (Nat.blt i 128) (sinRows1 i)
    (cond (Nat.blt i 192) (sinRows2 i)
    (cond (Nat.blt i 256) (sinRows3 i)
    (cond (Nat.blt i 320) (sinRows4 i)
    (cond (Nat.blt i 384) (sinRows5 i)
    (cond (Nat.blt i 448) (sinRows6 i)
    (cond (Nat.blt i 512) (sinRows7 i)
    (cond (Nat.blt i 576) (sinRows8 i)
    (cond (Nat.blt i 640) (sinRows9 i)
    (sinRows10 i))))))))))

end NavierStokes.Nonuniqueness.Exact.Residual
