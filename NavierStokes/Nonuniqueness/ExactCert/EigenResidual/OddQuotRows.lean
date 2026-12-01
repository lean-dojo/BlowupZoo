/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddQuotRows0
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddQuotRows1
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddQuotRows2

/-!
# The quotient numerators of the odd layout over `2^600`: the row of an index

## Motivation

The rows of the quotient numerators of the odd layout over `2^600` are stored in 3 modules of at
most 50 rows. Which stored number is the row of the index `i`?

## The idea

`oddQuotRows i` selects the module by comparing `i` with the first index of each module, and that
module selects the literal by a balanced tree.

## Main results

* `oddQuotRows` (one example, the tables of 150 odd angular modes): the row of an index below 150.

## Relations

The row programs are in `EigenResidual.OddTableRows` and `Residual.TableRows`. The (4.65)
certificate stores its rows the same way (`ExactCert/Residual/ConvRows.lean`).
`EigenResidual.Instance` joins the tables.

## What stays open

Nothing is proved here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- Row `i < 150` of the quotient numerators of the odd layout over `2^600`. -/
def oddQuotRows (i : ℕ) : ℕ :=
  cond (Nat.blt i 50) (oddQuotRows0 i)
    (cond (Nat.blt i 100) (oddQuotRows1 i)
    (oddQuotRows2 i))

end NavierStokes.Nonuniqueness.Exact.EigenResidual
