/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertTorus.RegularStatements
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Topology.Limits

/-!
# The Leibniz rule for the bilinear term, from its covariance under translations

If the bilinear term `B = bilinX τ`, `τ > 0`, commutes with translations and a derivative in `X` is
the limit of difference quotients of translations, then `B` obeys the Leibniz rule
`∂ⱼ B(u, v) = B(∂ⱼu, v) + B(u, ∂ⱼv)`. This is `Breakdown.FarField.bilinLeibnizOfShift_holds`, the
implication `ShiftCovariance → DiffQuotient → BilinLeibniz`.
`Breakdown.FarField.smoothFieldOfOrbit_holds` of `NavierStokes.Unforced.CertTorus.SmoothFieldClosed`
uses it.

## Motivation

To show that a mild solution gains derivatives, the proof differentiates the Duhamel formula
in `X`. It needs the rule `∂ⱼ B(u, v) = B(∂ⱼu, v) + B(u, ∂ⱼv)` for `B = bilinX τ`, the
proposition `BilinLeibniz`. This module derives the rule from two facts: `B` commutes with
translations, and a derivative in `X` is a limit of difference quotients of translations. It
serves the regularity of an orbit, a step of the proof that a weak profile gives a profile,
which the chain from a cell system to the statement on the torus uses (question `unforced`).

## The idea

Let `T_t` be the translation by `-t eⱼ`. By covariance and bilinearity,
`t⁻¹ (T_t B(u, v) - B(u, v)) = B(t⁻¹ (T_t u - u), T_t v) + B(u, t⁻¹ (T_t v - v))`. As `t → 0`
the two difference quotients converge to `u'` and `v'`. A convergent difference quotient
forces `T_t v → v`. Since `B` is continuous, the right side converges to
`B(u', v) + B(u, v')`. The characterization of derivatives by difference quotients turns the
hypotheses and the conclusion into statements about `IsDerivX`.

## Main results

* **all** `Breakdown.FarField.bilinLeibnizOfShift_holds`: the proposition
  `BilinLeibnizOfShift`, that is `ShiftCovariance → DiffQuotient → BilinLeibniz`. Under the two
  hypotheses, for `τ > 0` and a direction `j`: if `u'` and `v'` are the derivatives of `u` and
  `v` in the direction `j`, then `bilinX τ u' v + bilinX τ u v'` is the derivative of
  `bilinX τ u v`.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertTorus.RegularStatements`.
`Breakdown.FarField.ShiftCovariance` is proved in
`NavierStokes.Unforced.CertTorus.ShiftCovariance` and `Breakdown.FarField.DiffQuotient` in
`NavierStokes.Unforced.CertTorus.DiffQuotient`. The theorem is used in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`, where the Leibniz rule feeds the bounds
of the derivatives of the Picard iterates.

The module uses the shared lemmas `PDE.Analysis.tendsto_inv_smul_sub_bilin_of_covariant` and
`PDE.Analysis.tendsto_apply_of_tendsto_inv_smul_sub` of `PDE.Analysis.Topology.Limits`.

## What stays open

Nothing: the implication is proved as stated, and the two general lemmas hold in every real
normed space.
-/

open PDE.Analysis

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace Breakdown.FarField

open Freq SmoothFlow

/-- The proposition `BilinLeibnizOfShift`, that is `ShiftCovariance → DiffQuotient → BilinLeibniz`.
Under the two hypotheses, for `τ > 0` and a direction `j`: if `u'` and `v'` are the derivatives of
`u` and `v` in the direction `j`, then `bilinX τ u' v + bilinX τ u v'` is the derivative of
`bilinX τ u v`. -/
theorem bilinLeibnizOfShift_holds : BilinLeibnizOfShift := by
  intro hSc hDq τ hτ j u u' v v' hu hv
  exact (hDq j _ _).2 (tendsto_inv_smul_sub_bilin_of_covariant (bilinX τ)
    (fun t => shiftX (-(t • unitVector j))) u u' v v' (fun t => hSc τ hτ _ u v)
    ((hDq j u u').1 hu) ((hDq j v v').1 hv))

end Breakdown.FarField
