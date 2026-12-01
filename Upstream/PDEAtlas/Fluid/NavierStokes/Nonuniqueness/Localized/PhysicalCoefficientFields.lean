/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalCoefficientFields
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalCoefficients

/-!
# The cutoff field of a localization in physical variables

## Motivation

PDEAtlas writes the coefficient paths of the correction equation through two fields in physical
variables, as elements of `W^{k,∞}` and `W^{k,4}`: the profile `t^{-1/2} Ũ(x / √t)` and the
cutoff field `u_cut = -e^{tΔ} w` of Hou, Wang and Yang (arXiv:2509.25116v3, p. 16). The profile
does not depend on the cutoff, and PDEAtlas defines the cutoff field for its explicit remainder.
What does the remainder of a localization need for this definition?

## The idea

Only that `w` lies in `L⁴`, as in `CutoffField`. In similarity variables the cutoff field is the
time-one heat flow of the rescaled negative remainder,

`U_cut(τ) = G₁ * (-w)_τ`, `(-w)_τ(x) = -e^{τ/2} w(e^{τ/2} x)`.

The heat kernel `G₁` maps `L⁴` to smooth functions with all derivatives in `Lʳ`, `4 ≤ r ≤ ∞`.
The field in physical variables at time `t` is the dilation `a U_cut(log t)(a ·)` with
`a = t^{-1/2}`. A dilation keeps smoothness and keeps the derivatives in `Lʳ`. So the dilated
field defines an element of `W^{k,r}(ℝ³)` for every `k`.

## Main results

All for **all** localizations `L` of the far field of an unstable profile.

* `cutoffFieldFn` (definition, **all** `τ`): the function `G₁ * (-w)_τ`, the base function of
  `cutoffSobolev`.
* `contDiff_cutoffFieldFn` (**all** `τ`): this function is smooth.
* `memLp_iteratedFDeriv_cutoffFieldFn` (**all** `4 ≤ r ≤ ∞`, all `τ`, all `m`): its derivative
  of order `m` lies in `Lʳ`.
* `physicalCutoffSobolev` (definition, **all** `k`, all `4 ≤ r ≤ ∞`, all `t`): the class of the
  dilated field in `W^{k,r}(ℝ³)`.

## Relations

The definitions are those of PDEAtlas's `cutoffFieldFn` and `physicalCutoffSobolev`, with its
explicit remainder replaced by the remainder of `L`. PDEAtlas's objects are the case
`UnstableProfile.explicitLocalization`. The file states no theorem for this case;
`physicalCutoffSobolev_explicitLocalization` of `AncientFamily` does. PDEAtlas's
`dilateField`, `physicalMap_profileConvection`, `physicalMap_lebesgueConvection`,
`physicalProfileWkTop` and `physicalProfileWkFour` do not depend on the cutoff and are not
repeated here. Uses `contDiff_gaussianFlow_one_dilate`,
`memLp_iteratedFDeriv_gaussianFlow_one_dilate`, `memLp_iteratedFDeriv_dilateField` and
`vectorWkpOfContDiff`. Used by `PhysicalFieldReduction`, `PhysicalTimeRegularity`,
`PhysicalCutoffSmoothness`, `PhysicalPressure`, `PhysicalVelocityParts` and `PhysicalLerayForm`.

## What stays open

The file has no statement about the dependence on `t`. That the dilated field is `-e^{tΔ} w` for
`t > 0`, and that it is a smooth path in `t`, are proved in `PhysicalCutoffSmoothness`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Analysis.Evolution
open NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} (L : D.Localization)

/-- The smooth cutoff field at similarity time `τ`, the base function of `cutoffSobolev`. -/
def cutoffFieldFn (τ : ℝ) : ℝ^3 → ℝ^3 :=
  gaussianFlow 1 fun x ↦ Real.exp (τ / 2) •
    (-L.remainder) (Real.exp (τ / 2) • x)

/-- The cutoff field `cutoffFieldFn L τ` is smooth on `ℝ³`. -/
theorem contDiff_cutoffFieldFn (τ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoffFieldFn L τ) :=
  contDiff_gaussianFlow_one_dilate L.memLp_four_remainder.neg (by norm_num) τ

/-- For `4 ≤ r`, every iterated derivative `iteratedFDeriv ℝ m (cutoffFieldFn L τ)` of the
cutoff field lies in `L^r(ℝ³)`. -/
theorem memLp_iteratedFDeriv_cutoffFieldFn {r : ℝ≥0∞} (hr : 4 ≤ r) (τ : ℝ) (m : ℕ) :
    MemLp (iteratedFDeriv ℝ m (cutoffFieldFn L τ)) r volume :=
  memLp_iteratedFDeriv_gaussianFlow_one_dilate L.memLp_four_remainder.neg
    (by norm_num) hr τ m

/-- The physical cutoff field `-e^{tΔ} w` in `W^{k,r}(ℝ³)`, `4 ≤ r`, at time `t`. -/
def physicalCutoffSobolev (k : ℕ) {r : ℝ≥0∞} (hr : 4 ≤ r) (t : ℝ) : Fin 3 → W^{k,r}(ℝ^3) :=
  vectorWkpOfContDiff (dilateField (physicalFactor (Real.log t)) (cutoffFieldFn L (Real.log t)))
    (contDiff_dilateField _ (contDiff_cutoffFieldFn L _)) fun m _ ↦
      memLp_iteratedFDeriv_dilateField (physicalFactor_pos _).ne' (contDiff_cutoffFieldFn L _)
        (memLp_iteratedFDeriv_cutoffFieldFn L hr _ m)

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
