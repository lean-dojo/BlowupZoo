/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Instance
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddRowTests
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Instance -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddRowTests -- shake: keep

/-!
# The stored rows of the odd conversion tables are checked

## Motivation

The row program trusts nothing about its tables. Are the stored rows of `oddTables` the numbers they
stand for?

## The idea

Yes. The kernel evaluates the definition of each of the 150 conversion rows, compares, and checks
that the numerators are below `2^601`. It tests the suffix recurrence on each of the 150 stored
quotient rows, with entries below `2^618`. It compares the 150 swirl rows and the 150 identity rows
with their definitions.

## Main results

* `oddTables_conv_check`, `oddTables_quot_check`, `oddTables_swirl_check`, `oddTables_ident_check`
  (one example, the tables of 150 odd angular modes).

## Relations

The tests are in `EigenResidual.OddRowTests`, and `EigenResidual.OddTableSound` proves what a
passing test gives. `EigenResidual.OddSound` collects the checks. The (4.65) certificate has
`tables_conv_check` and its companions (`ExactCert/Residual/ConvChecks.lean`).

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- For all 150 indices, the stored conversion row is `oddConvRowOf`, and its numerators are below
`2^601`. -/
theorem oddTables_conv_check : ∀ l : Fin 150,
    oddTables.conv l = oddConvRowOf 1408 binomLit oddTables.wc 150 l ∧
      oddConvRowBound 1408 binomLit 601 150 l = true := by
  cega [fast, batch := 10]

/-- For all 150 indices, the stored quotient row fits its slots, satisfies the suffix recurrence and
has entries below `2^618`. -/
theorem oddTables_quot_check : ∀ l : Fin 150,
    oddQuotRowCheck 1408 binomLit oddTables.wq (2 ^ 618) 150 l
      (oddTables.quot l) = true := by
  cega [fast, batch := 10]

/-- For all 150 indices, the stored swirl row is `oddSwirlRowOf`. -/
theorem oddTables_swirl_check : ∀ l : Fin 150,
    oddTables.swirl l = oddSwirlRowOf 150 l := by
  cega [fast, batch := 50]

/-- For all 150 indices, the stored identity row is `identRowOf`. -/
theorem oddTables_ident_check : ∀ l : Fin 150,
    oddTables.ident l = identRowOf 150 l := by
  cega [fast, batch := 50]

end NavierStokes.Nonuniqueness.Exact.EigenResidual
