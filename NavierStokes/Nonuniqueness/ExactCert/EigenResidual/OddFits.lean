/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddSound
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddFactorBounds
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Instance

/-!
# The widths of the odd tables fit the factor rows

## Motivation

The error bound of a factor row of the stored odd field holds when the three stages of the row fit
their slots (`OddTables.Fits`). Do they, for the tables `oddTables` of the certificate and the
tables `tables` of the profile?

## The idea

Yes. The sizes of the numerators are those that the kernel checked on the stored rows
(`oddTables_conv_lt`, `oddTables_quot_lt`), `2^601` and `2^618`. The eleven inequalities between the
widths 840 and 852, these sizes, the bound `tables.cb` of the integer factors and the bias
`tables.bias` of the third stage are decided by the kernel.

## Main results

* `oddTables_fits` (one example): `oddTables.Fits tables (2 ^ 601) (2 ^ 618)`.

## Relations

The (4.65) certificate has the same inequalities for its own tables inside `tables_sound`
(`ExactCert/Residual/Sound.lean`). The 29 error theorems of `EigenResidual.FactorErrors` take
`oddTables_fits`.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- **The odd tables fit the factor rows**: the sizes of the numerators of `oddTables` and the
inequalities between its widths and the numbers of the tables of the profile. -/
theorem oddTables_fits : oddTables.Fits tables (2 ^ 601) (2 ^ 618) where
  conv_le := fun _ hl _ hk ↦ (oddTables_conv_lt hl hk).le
  quot_le := fun _ hl _ hs ↦ (oddTables_quot_lt hl hs).le
  shift_conv := by cega
  shift_quot := by cega
  fit_conv := by cega
  fit_quot := by cega
  fit_small := by cega
  node_conv := by cega
  node_quot := by cega
  node_small := by cega
  bias_conv := by cega
  bias_quot := by cega
  bias_small := by cega

end NavierStokes.Nonuniqueness.Exact.EigenResidual
