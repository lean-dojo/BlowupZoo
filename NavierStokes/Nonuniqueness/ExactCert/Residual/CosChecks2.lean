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
# The stored cosine rows are checked: the indices 128 to 191

## Motivation

The row program trusts nothing about its tables. Are the stored cosine rows of `tables` the numbers
they stand for?

## The idea

Yes. The kernel evaluates the definition of each of the 702 rows, 1411 words of the trigonometric
literal moved to slots of 352 bits, and compares it with the stored row.

## Main results

* `tables_cos_range128` (one example): the indices `128` to `191`.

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

/-- For the indices `128 ≤ l < 192`, every stored cosine row is `nodeRowOf` of the trigonometric
literal. -/
theorem tables_cos_range128 :
    RangeAll (fun l : Fin 702 ↦
      tables.cos l = nodeRowOf 1410 tables.lit 0 l) 128 64 := by
  unfold RangeAll
  cega [fast, batch := 8]

end NavierStokes.Nonuniqueness.Exact.Residual
