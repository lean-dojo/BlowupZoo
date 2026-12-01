/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.TableRows
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import PDE.Analysis.SpecialFunctions.Legendre.CosineSeriesInteger -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The central binomial coefficients up to `C(1400, 700)`

## Motivation

The conversion numerators of 350 angular modes are products of two central binomial coefficients
`C(2n, n)` with `n ≤ 700`. Which table do the row programs read, and is it right?

## The idea

`binomLit` holds `C(2n, n)` for `n < 701` in slots of 1408 bits, computed once during elaboration.
The kernel compares every slot with the recurrence `centralBinomRec` (`binomLit_check`), which is
the central binomial coefficient.

## Main results

* `binomLit`, `binomLit_check`, `binomLit_spec` (one example, the table of 701 coefficients).

## Relations

Level 8 has the table `centralBinomLiteral` of 303 coefficients in slots of 640 bits
(`Profile/AngularConversionRows.lean`). The recurrence is `PDE.Analysis.centralBinomRec_eq`.
`conversionNumeratorOf` reads this table.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- The central binomial coefficients `C(2n, n)`, `n < 701`, in slots of 1408 bits. -/
def binomLit : ℕ := nat_literal% (packSlots 1408 701 centralBinomRec)

/-- All 701 stored slots equal the values `C(2n, n)` of the recurrence. -/
theorem binomLit_check (n : Fin 701) :
    slot 1408 n binomLit = centralBinomRec n := by
  revert n
  cega [fast, batch := 32]

/-- The table holds the central binomial coefficients below 701, in the form that the row lemmas
take. -/
theorem binomLit_spec : ∀ k < 701, slot 1408 k binomLit = centralBinomRec k :=
  fun k hk ↦ binomLit_check ⟨k, hk⟩

end NavierStokes.Nonuniqueness.Exact.Residual
