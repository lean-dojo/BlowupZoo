/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.ConvChecks
public import NavierStokes.Nonuniqueness.ExactCert.Residual.QuotChecks
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SmallChecks
public import NavierStokes.Nonuniqueness.ExactCert.Residual.CosChecks
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SinChecks
public import NavierStokes.Nonuniqueness.ExactCert.Residual.WeightChecks
public import NavierStokes.Nonuniqueness.ExactCert.Residual.TrigTable1410

/-!
# The tables for 350 angular modes and 1410 panels are sound

## Motivation

The error bounds of the row program hold for sound tables. Are the tables of the certificate of the
November profile sound?

## The idea

Yes. `ThetaTables.sound_of_rowChecks` asks for the check of the trigonometric literal, the check of
the central binomial coefficients, one check for each of the seven tables of rows, and twelve
inequalities between the widths, which the kernel decides.

## Main results

* `tables_sound` (one example): `tables.Sound`.

## Relations

The checks are `trigTableWords1410_eq`, `binomLit_check`, `tables_conv_check`, `tables_quot_check`,
`tables_swirl_check`, `tables_ident_check`, `tables_cos_check`, `tables_sin_check` and
`tables_weight_check`. Level 8 proves the same facts for its tables in `Profile/Certificates/`.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- **The tables of the certificate are sound**: every stored slot of `tables` is the number it
stands for, and the widths are large enough for 350 angular modes. -/
theorem tables_sound : tables.Sound :=
  tables.sound_of_rowChecks (wb := 1408) (blit := binomLit) (nb := 701) (w := 1639)
    (by norm_num) trigTableWords1410_eq binomLit_spec (by norm_num) rfl
    (fun l hl ↦ tables_conv_check ⟨l, hl⟩) (fun l hl ↦ tables_quot_check ⟨l, hl⟩)
    (fun l hl ↦ tables_swirl_check ⟨l, hl⟩) (fun l hl ↦ tables_ident_check ⟨l, hl⟩)
    (fun i hi ↦ tables_cos_check ⟨i, hi⟩) (fun i hi ↦ tables_sin_check ⟨i, hi⟩)
    (fun n hn ↦ tables_weight_check ⟨n, hn⟩)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) (by cega)

end NavierStokes.Nonuniqueness.Exact.Residual
