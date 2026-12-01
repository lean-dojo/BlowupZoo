/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalVelocitySmoothness
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalCoefficientFields

/-!
# Smoothness of the physical velocity from smooth coefficient paths

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3, p. 20) conclude that the solution is smooth at positive
times. PDEAtlas reduces this, for its cutoff above its threshold radius and its fixed point, to
the smoothness in time of the two coefficient paths of `PhysicalCoefficients`. Does the
reduction hold for every localization and every correction?

## The idea

Yes. At a time `t > 0` the velocity is the sum of three parts,

`u(t, x) = t^{-1/2} Ũ(x / √t) - (e^{tΔ} w)(x) + t^{-1/2} U_cor(log t, x / √t)`.

The first part is a composition of smooth maps on `t > 0`. The second is the heat flow of a
bounded continuous field, and such a heat flow is smooth in `(t, x)` on `t > 0`. The remainder
of a localization is smooth and bounded. The third part is smooth in `(t, x)` on `(0, 1) × ℝ³`
when the paths `f` and `A` of `PhysicalCoefficients` are smooth on `(0, 1)` in every order. The
time and the space coordinate are smooth functions on `ℝ⁴`. So under this hypothesis `u` is
smooth at every point of `(0, 1) × ℝ³`.

## Main results

* `contDiffOn_gaussianFlow_localizationRemainder` (**all** localizations `L` of the far field of
  an unstable profile): `(t, x) ↦ (e^{tΔ} w)(x)` is smooth on the set `t > 0`, for the remainder
  `w` of `L`.
* `contDiffAt_physicalVelocity_of_coefficients` (**all** localizations, all corrections, all
  points of `(0, 1) × ℝ³`): if `physicalCutoffForcing L m` and `physicalCoefficient L m` are
  smooth on `(0, 1)` for every `m`, then the physical velocity is smooth at the point.

## Relations

These are the general form of PDEAtlas's theorems of the same two names. The proofs are those
of PDEAtlas, with its remainder replaced by the remainder of `L` and its path replaced by
`U_cor`. PDEAtlas's objects are the case `UnstableProfile.explicitLocalization` and the path
`ancientLift η (ancientCorrection D R s)`. The bound of PDEAtlas's
`exists_norm_localizationRemainder_le` is replaced by `Localization.exists_norm_remainder_le`.
Uses PDEAtlas's `contDiffOn_profileField` and
`HeatEquation.contDiffOn_initialValueSolution_timeSpace`, and
`contDiffOn_physicalCorrectionField_of_coefficients` and `physicalVelocity_timeSpaceCons_eq`
of this folder. Used by `PhysicalFieldReduction`.

## What stays open

The smoothness of the two coefficient paths is a hypothesis in this file. The theorem
`physical_time_regularity` of `PhysicalCutoffSmoothness` is the statement without it.
Smoothness at `t = 1` is not proved in this folder: it is `contDiffOn_physicalVelocity_Ioc` in
`NavierStokes.Nonuniqueness.Exact.Leray.TerminalRegularity`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace PDE.Common
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} (L : D.Localization)

/-- The heat flow `e^{tΔ} w` of the remainder, the negative of the cutoff part of the physical
velocity, is jointly smooth at positive times. -/
theorem contDiffOn_gaussianFlow_localizationRemainder :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ^3 ↦
      gaussianFlow p.1 L.remainder p.2) {p | 0 < p.1} := by
  have hcont : Continuous L.remainder :=
    L.contDiff_remainder.continuous
  obtain ⟨M, hM⟩ := L.exists_norm_remainder_le
  refine contDiffOn_piLp' 2 fun j ↦ ?_
  have hj : (fun p : ℝ × ℝ^3 ↦
      gaussianFlow p.1 L.remainder p.2 j) =
      fun p ↦ HeatEquation.initialValueSolution
        (fun y ↦ L.remainder y j) p.2 p.1 := by
    funext p
    rw [gaussianFlow_component p.1 (by norm_num : (1 : ℝ≥0∞) ≤ 4)
      L.memLp_four_remainder, initialValueSolution_eq_gaussianFlow]
  rw [hj]
  exact HeatEquation.contDiffOn_initialValueSolution_timeSpace _
    ((PiLp.continuous_apply 2 _ j).comp hcont)
    ⟨M, fun y ↦ by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ j).trans (hM y)⟩

variable {L} {Uc : ℝ → VectorH 3 3}

/-- **Smoothness of the physical velocity from smooth coefficient paths.** For every correction, if
the cutoff forcing path and the linear coefficient path in physical variables are smooth on `(0, 1)`
at every order, then the physical velocity is smooth at every point of `(0, 1) × ℝ³`. -/
theorem contDiffAt_physicalVelocity_of_coefficients (hUc : L.IsCorrection Uc)
    (hf : ∀ m : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffForcing L m) (Ioo 0 1))
    (hA : ∀ m : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (physicalCoefficient L m) (Ioo 0 1))
    {z : ℝ^(3 + 1)} (hz : z ∈ IncompressibleFlow.finiteTimeDomain 3 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (physicalVelocity L Uc) z := by
  let Φ : ℝ × ℝ^3 → ℝ^3 := fun p ↦
    (Real.sqrt p.1)⁻¹ • D.U ((Real.sqrt p.1)⁻¹ • p.2) -
      gaussianFlow p.1 L.remainder p.2 +
      (Real.sqrt p.1)⁻¹ • correctionField Uc (Real.log p.1) ((Real.sqrt p.1)⁻¹ • p.2)
  have hsub : Ioo (0 : ℝ) 1 ×ˢ (univ : Set (ℝ^3)) ⊆ {p | 0 < p.1} := fun p hp ↦ hp.1.1
  have hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Ioo 0 1 ×ˢ univ) :=
    (((contDiffOn_profileField D).mono hsub).sub
      ((contDiffOn_gaussianFlow_localizationRemainder L).mono hsub)).add
      (contDiffOn_physicalCorrectionField_of_coefficients hUc hf hA)
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set (ℝ^3))) := isOpen_Ioo.prod isOpen_univ
  have hπ : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ^(3 + 1) ↦ (z 0, spatialPart z)) := by
    refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (3 + 1))).contDiff.prodMk ?_
    have he : (spatialPart : ℝ^(3 + 1) → ℝ^3) = ⇑(spatialPartCLM 3) :=
      funext fun z ↦ PiLp.ext fun i ↦ by rw [spatialPartCLM_apply, spatialPart_apply]
    rw [he]
    exact (spatialPartCLM 3).contDiff
  have hπz : (z 0, spatialPart z) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set (ℝ^3)) :=
    ⟨⟨hz.1, hz.2⟩, mem_univ _⟩
  have h₁ : ContDiffAt ℝ (⊤ : ℕ∞) (Φ ∘ fun z : ℝ^(3 + 1) ↦ (z 0, spatialPart z)) z :=
    ContDiffAt.comp z (hΦ.contDiffAt (hopen.mem_nhds hπz)) hπ.contDiffAt
  refine h₁.congr_of_eventuallyEq ?_
  have hpos : {z' : ℝ^(3 + 1) | 0 < z' 0} ∈ 𝓝 z :=
    (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (3 + 1))).continuous).mem_nhds
      hz.1
  filter_upwards [hpos] with z' hz'
  have h := physicalVelocity_timeSpaceCons_eq L Uc hz' (spatialPart z')
  rw [timeSpaceCons_spatialPart] at h
  exact h

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
