/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.Instance
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.ExactCert.Residual.Instance -- shake: keep

/-!
# The stored quotient rows are checked

## Motivation

The row program trusts nothing about its tables. Are the stored quotient rows of `tables` the
numbers they stand for?

## The idea

Yes. The kernel evaluates the definition of each of the 350 rows and compares: every stored quotient
row fits its slots, satisfies the suffix recurrence and has entries below the bound.

## Main results

* `tables_quot_check` (one example, the tables of 350 angular modes and 1410 panels).

## Relations

The definitions and what a passing check gives are in `Residual.TableRows`. `Residual.Sound`
collects the checks.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- For all 350 indices, every stored quotient row fits its slots, satisfies the suffix recurrence
and has entries below the bound. -/
theorem tables_quot_check : ∀ l : Fin 350,
    quotRowCheck 1408 binomLit tables.wq tables.qb 350 l (tables.quot l) = true := by
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Exact.Residual
