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
# The stored swirl and identity rows are checked

## Motivation

Are the stored swirl and identity rows of `tables` the numbers they stand for?

## The idea

Yes. The kernel evaluates the definition of each of the 350 rows of both tables and compares.

## Main results

* `tables_swirl_check`, `tables_ident_check` (one example, 350 angular modes).

## Relations

The definitions are `swirlRowOf` and `identRowOf` of `Residual.TableRows`. `Residual.Sound` collects
the checks.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- For all 350 indices, the stored swirl row is `swirlRowOf`. -/
theorem tables_swirl_check : ∀ l : Fin 350, tables.swirl l = swirlRowOf 350 l := by
  cega [fast, batch := 50]

/-- For all 350 indices, the stored identity row is `identRowOf`. -/
theorem tables_ident_check : ∀ l : Fin 350, tables.ident l = identRowOf 350 l := by
  cega [fast, batch := 50]

end NavierStokes.Nonuniqueness.Exact.Residual
