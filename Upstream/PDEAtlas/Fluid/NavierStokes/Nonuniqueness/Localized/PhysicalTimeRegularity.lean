/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalTimeRegularity
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalFieldReduction

/-!
# Time regularity from a smooth physical cutoff field

## Motivation

`PhysicalFieldReduction` proves that the solution is smooth in `(0, 1) × ℝ³` if two fields are
smooth paths in time: the profile `t^{-1/2} Ũ(x / √t)` and the cutoff field. PDEAtlas proves
the first, which does not depend on the cutoff or on the correction. What is left to prove for
a localization and a correction?

## The idea

Only that the cutoff field is a smooth path. The profile in physical variables is

`t^{-1/2} Ũ(· / √t) = Ũ + Ψ(t^{-1/2})`, `Ψ(a) = a Ũ(a ·) - Ũ`,

where `Ψ` is the increment of the dilations of the profile. PDEAtlas proves that `Ψ` is a
smooth path on `a > 0` in vector `Hᴺ` for every `N ≥ 2`. The space `H^{k+3}(ℝ³)` embeds in
`W^{k,∞}(ℝ³)` and in `W^{k,4}(ℝ³)`, and `t ↦ t^{-1/2}` is smooth on `(0, 1)`. So the profile is
a smooth path on `(0, 1)` in every `W^{k,∞}` and in every `W^{k,4}`. These are two of the four
hypotheses of `physical_time_regularity_of_fields`. The other two concern the cutoff field of
`L`.

## Main results

* `physical_time_regularity_of_cutoff` (**all** localizations `L` of the far field of an
  unstable profile, **all** corrections `U_cor` of `L`): if the cutoff field of `L` in physical
  variables is a smooth path on `(0, 1)` in every `W^{k,∞}` and in every `W^{k,4}`, then the
  physical correction is `Cʲ` on `(0, 1)` in vector `Hᵐ⁺¹` for all `j` and all `m` with
  `3 < 2m`, and the physical velocity is smooth at every point of `(0, 1) × ℝ³`.

## Relations

This is the general form of PDEAtlas's `physical_time_regularity_of_cutoff`. The proof is that
of PDEAtlas, with its remainder replaced by the remainder of `L` and its path replaced by
`U_cor`. PDEAtlas's objects are the case `UnstableProfile.explicitLocalization` and the path
`ancientLift η (ancientCorrection D R s)`. Uses PDEAtlas's
`UnstableProfile.contDiffOn_physicalProfileWkTop` and
`UnstableProfile.contDiffOn_physicalProfileWkFour`, which do not depend on the cutoff, and
`physical_time_regularity_of_fields` of this folder. Used by `PhysicalCutoffSmoothness`.

## What stays open

The smoothness of the cutoff field in time is a hypothesis in this file.
`PhysicalCutoffSmoothness` proves it for every localization.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

/-- **Time regularity from a smooth cutoff field.** For every correction, if the physical cutoff
field `-e^{tΔ} w` is a smooth path on `(0, 1)` in every `W^{k,∞}` and every `W^{k,4}`, then the
physical correction `u_cor(t) = t^{-1/2} U_cor(log t, ·/√t)` is `C^j` on `(0, 1)` with values in
every vector `Hᵐ⁺¹`, for every `j`, and the physical velocity is smooth at every point of `(0, 1) ×
ℝ³`. -/
theorem physical_time_regularity_of_cutoff {D : UnstableProfile} (L : D.Localization)
    (Uc : ℝ → VectorH 3 3)
    (hUc : L.IsCorrection Uc)
    (hcut : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev L k le_top) (Ioo 0 1))
    (hcut₄ : ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev L k le_rfl) (Ioo 0 1)) :
    (∀ (j m : ℕ) (hm : (3 : ℝ) < 2 * m),
        ContDiffOn ℝ j (physicalCorrection L Uc m hm) (Ioo 0 1)) ∧
      ∀ z ∈ IncompressibleFlow.finiteTimeDomain 3 1,
        ContDiffAt ℝ (⊤ : ℕ∞) (physicalVelocity L Uc) z :=
  physical_time_regularity_of_fields hUc hcut hcut₄ D.contDiffOn_physicalProfileWkTop
    D.contDiffOn_physicalProfileWkFour

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
