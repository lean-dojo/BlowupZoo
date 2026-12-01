/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddChecks
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddTableSound

/-!
# The conversion tables of 150 odd angular modes are sound

## Motivation

The angular forms of the stored odd field hold for sound tables. Are the tables of the certificate
of the November eigenpair sound, and how large are their numerators?

## The idea

Yes. `OddTables.sound_of_rowChecks` asks for the check of the central binomial coefficients and one
check for each of the four tables of rows. The same checks bound the numerators: the conversion
numerators are below `2^601` and the quotient numerators below `2^618`.

## Main results

* `oddTables_sound` (one example): `oddTables.Sound`.
* `oddTables_conv_lt`, `oddTables_quot_lt` (one example, `L = 150`): the sizes of the conversion and
  quotient numerators.

## Relations

The checks are `binomLit_spec`, `oddTables_conv_check`, `oddTables_quot_check`,
`oddTables_swirl_check` and `oddTables_ident_check`. The (4.65) certificate has `tables_sound`
(`ExactCert/Residual/Sound.lean`). The 29 statements `OddTables.Sound.approxEval_eigenFactor_0` to
`_28` of `EigenResidual.FactorModes` take `oddTables_sound`, and the error bounds of the factor rows
take the sizes.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- **The tables of the odd layout are sound**: every stored slot of `oddTables` is the number it
stands for, and every row fits its slots. -/
theorem oddTables_sound : oddTables.Sound :=
  oddTables.sound_of_rowChecks (wb := 1408) (blit := binomLit) (nb := 701) (w := 839)
    (v := 601) (qb := 2 ^ 618) binomLit_spec (by norm_num) rfl (by norm_num)
    (fun l hl ↦ oddTables_conv_check ⟨l, hl⟩) (fun l hl ↦ oddTables_quot_check ⟨l, hl⟩)
    (fun l hl ↦ oddTables_swirl_check ⟨l, hl⟩) (fun l hl ↦ oddTables_ident_check ⟨l, hl⟩)

/-- The conversion numerators of 150 odd angular modes are below `2^601`, for all `l, j < 150`. -/
theorem oddTables_conv_lt {l j : ℕ} (hl : l < 150) (hj : j < 150) :
    oddConversionNumerator 150 l j < 2 ^ 601 :=
  oddConversionNumerator_lt_of_rowBound binomLit_spec (by norm_num) hl
    (oddTables_conv_check ⟨l, hl⟩).2 hj

/-- The quotient numerators of 150 odd angular modes are below `2^618`, for all `l, s < 150`. -/
theorem oddTables_quot_lt {l s : ℕ} (hl : l < 150) (hs : s < 150) :
    oddQuotientNumerator 150 l s < 2 ^ 618 :=
  (signedSlot_of_oddQuotRowCheck binomLit_spec (by norm_num) hl
    (oddTables_quot_check ⟨l, hl⟩) hs).2

end NavierStokes.Nonuniqueness.Exact.EigenResidual
