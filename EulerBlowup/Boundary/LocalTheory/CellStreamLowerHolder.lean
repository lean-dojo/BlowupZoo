/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.CellStreamLower
import PDE.Analysis.Calculus.HolderProduct
import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.HarmonicRegion
import PDE.Fluid.Incompressible.HalfPlane.HolderPoisson
import PDE.Analysis.Calculus.HolderInterpolation

/-!
# The stream function of the cell for Hölder vorticities

## Motivation

Does a vorticity near the wall that is only Hölder continuous have a stream function of the
cell? The velocity law of the local theory is stated for such vorticities, so its symmetry and
the stream function of a solution depend on the answer (step 1 of the Euler outline, the local
theory near the wall; question `bb-euler`).

## The idea

Let `ω` be continuous and `α`-Hölder on the closed upper half-plane, `0 < α < 1`, odd in `x`
there and vanishing there outside a disc of radius `R < 1/2`. With an even cutoff `χ` equal to
`1` on that disc, the source `χ r^{3/2} ω`, extended evenly across the wall, is continuous,
compactly supported and `α`-Hölder on the closed half-plane, so its half-plane Green potential
is `C²` within the closed half-plane and solves the Poisson equation in the open half-plane.
One localization step (`exists_isRescaledStream_of_potential`) then reduces the existence of a
rescaled stream function of `ω` to the `C²` theorem `exists_isRescaledStream_of_contDiffOn_two`:
the correction that the localization leaves is of class `C²`.

## Main results

* `exists_isRescaledStream_of_holder`: a rescaled stream function at the scale one exists for
  **all** `α ∈ (0, 1)` and all vorticities that are continuous and `α`-Hölder on the closed upper
  half-plane, odd in `x` there and vanishing there outside a disc of radius `R < 1/2`.
* `isRescaledStream_cellStream_of_holder`: for the same vorticities, `cellStream ω` is a rescaled
  stream function of `ω` at the scale one.

## Relations

The proof applies `exists_isRescaledStream_of_potential` with the hypothesis
`exists_isRescaledStream_of_contDiffOn_two` (both in `CellStreamLower.lean`). The cutoff comes
from `exists_isEvenWallCutoff` and the oddness of the source from `wallVorticityWeight_reflect`
(`CellStreamLowerWeights.lean`); the weight `wallVorticityWeight` is defined in
`NearWallVelocityWeights.lean`. The regularity of the Green potential of a Hölder source is a
theorem of the library. The second result is the first with
`isRescaledStream_cellStream_of_exists` (`CellStream.lean`).

`WellPosednessSolution.lean` uses `isRescaledStream_cellStream_of_holder` for the vorticity of a
solution at a fixed time (`isRescaledStream_cellStream_of_isSolutionOn`), and
`WellPosednessSymmetry.lean` uses it for the reflection symmetry of the velocity law
(`wallLaw_reflection`).

## What stays open

The statements are at the scale one and for supports in a disc of radius below `1/2`.
Vorticities that are continuous without a Hölder bound are not covered.
-/

@[expose] public noncomputable section

open Set Filter PDE.Common GreenFunction Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology
open PDE.Analysis (evenReflection evenReflection_of_nonneg continuous_evenReflection
  hasCompactSupport_evenReflection_of_eq_zero)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- **Existence for Hölder vorticities.** A rescaled vorticity `ω`, continuous and `α`-Hölder on
the closed upper half-plane with `0 < α < 1`, odd in `x` there and vanishing there outside a
disc of radius `R < 1/2`, has a rescaled stream function at the scale one.

It matters because the velocity law of the wall is stated for Hölder vorticities. Proof: the
weighted source, extended evenly across the wall, is Hölder, so its half-plane Green potential is
`C²` up to the wall; one localization step then reduces the claim to the `C²` theorem. -/
theorem exists_isRescaledStream_of_holder {ω : ℝ^2 → ℝ} {α M : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hω : ContinuousOn ω {y : ℝ^2 | 0 ≤ y 1})
    (hM : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |ω y - ω z| ≤ M * ‖y - z‖ ^ α)
    (hodd : IsTangentiallyOdd ω) {R : ℝ} (hR : R < 1 / 2)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → R ≤ ‖x‖ → ω x = 0) :
    ∃ φ, IsRescaledStream 1 ω φ := by
  set R₀ := max R (1 / 4)
  have hR₀ : R₀ < 1 / 2 := max_lt hR (by norm_num)
  have hR₀' : 1 / 4 ≤ R₀ := le_max_right _ _
  have hsupp₀ : ∀ x : ℝ^2, 0 ≤ x 1 → R₀ < ‖x‖ → ω x = 0 := fun x hx hn ↦
    hsupp x hx ((le_max_left _ _).trans hn.le)
  obtain ⟨χ, hχ⟩ := exists_isEvenWallCutoff (a := R₀ + (1 / 2 - R₀) / 4)
    (b := R₀ + (1 / 2 - R₀) / 2) (by linarith) (by linarith) (by linarith)
  -- Bounds and Hölder bounds of the weight and of the vorticity.
  set w := wallVorticityWeight χ with hwdef
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_wallVorticityWeight hχ.toIsWallCutoff
  have hwc : HasCompactSupport w := hasCompactSupport_wallVorticityWeight hχ.toIsWallCutoff
  obtain ⟨Lw, hLw⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hwc hw (by simp)
  obtain ⟨Bw, hBw⟩ := hw.continuous.bounded_above_of_compact_support hwc
  obtain ⟨Bω, hBω⟩ : ∃ B : ℝ, ∀ y : ℝ^2, 0 ≤ y 1 → |ω y| ≤ B := by
    have hK : IsCompact (Metric.closedBall (0 : ℝ^2) 1 ∩ {y : ℝ^2 | 0 ≤ y 1}) :=
      (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const
        (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hω.mono inter_subset_right)
    refine ⟨max C 0, fun y hy ↦ ?_⟩
    by_cases hy1 : ‖y‖ ≤ 1
    · exact (hC y ⟨by simpa using hy1, hy⟩).trans (le_max_left _ _)
    · rw [hsupp₀ y hy (by linarith [not_le.1 hy1]), abs_zero]
      exact le_max_right _ _
  have hwH : ∀ y ∈ {y : ℝ^2 | 0 ≤ y 1}, ∀ z ∈ {y : ℝ^2 | 0 ≤ y 1},
      |w y - w z| ≤ (Lw + 2 * Bw) * ‖y - z‖ ^ α := fun y _ z _ ↦ by
    have h := PDE.Analysis.norm_sub_le_max_mul_rpow (S := univ) (f := w)
      (fun y _ z _ ↦ by simpa only [dist_eq_norm] using hLw.dist_le_mul y z) (fun y _ ↦ hBw y)
      hα.le hα1.le (mem_univ y) (mem_univ z)
    rw [Real.norm_eq_abs, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (max_le_add_of_nonneg Lw.coe_nonneg
      (mul_nonneg zero_le_two ((norm_nonneg _).trans (hBw y)))) (by positivity))
  have hfH : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |w y * ω y - w z * ω z| ≤ (Bw * M + Bω * (Lw + 2 * Bw)) * ‖y - z‖ ^ α := by
    intro y z hy hz
    have h := PDE.Analysis.norm_smul_sub_smul_le (S := {y : ℝ^2 | 0 ≤ y 1}) (h := w) (F := ω)
      (fun y _ ↦ by simpa only [Real.norm_eq_abs] using hBw y)
      (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hBω y hy) hwH
      (fun y hy z hz ↦ by simpa only [Real.norm_eq_abs] using hM y z hy hz) hy hz
    simpa only [smul_eq_mul, Real.norm_eq_abs] using h
  -- The source, extended evenly across the wall, and its Green potential.
  set F := evenReflection fun y ↦ w y * ω y with hFdef
  have hFeq : ∀ y : ℝ^2, 0 ≤ y 1 → F y = w y * ω y := fun y hy ↦
    evenReflection_of_nonneg hy
  have hF : Continuous F :=
    continuous_evenReflection (hw.continuous.continuousOn.mul hω)
  have hFc : HasCompactSupport F :=
    hasCompactSupport_evenReflection_of_eq_zero (R := R₀) fun y hy hn ↦ by
      rw [hsupp₀ y hy hn, mul_zero]
  have hFM : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |F y - F z| ≤ (Bw * M + Bω * (Lw + 2 * Bw)) * ‖y - z‖ ^ α := fun y z hy hz ↦ by
    rw [hFeq y hy, hFeq z hz]
    exact hfH y z hy hz
  have hFsupp : ∀ y : ℝ^2, 0 ≤ y 1 → R₀ < ‖y‖ → F y = 0 := fun y hy hn ↦ by
    rw [hFeq y hy, hsupp₀ y hy hn, mul_zero]
  have hFodd : ∀ y ∈ SobolevSpace.HalfSpace.upper 2,
      F (coordinateReflection (0 : Fin 2) y) = -F y := by
    intro y hy
    have hy1 : 0 ≤ y 1 := le_of_lt hy
    have hσ1 : 0 ≤ (coordinateReflection (0 : Fin 2) y) 1 := by
      rw [coordinateReflection_apply_of_ne 0 1 (by decide)]
      exact hy1
    rw [hFeq _ hσ1, hFeq y hy1, hwdef, wallVorticityWeight_reflect hχ, hodd y hy1, mul_neg]
  refine exists_isRescaledStream_of_potential (k := 2) le_rfl
    (fun _ hω hodd _ hR hsupp ↦ exists_isRescaledStream_of_contDiffOn_two hω hodd hR hsupp) hχ
    (ρ := R₀) (by linarith) (by linarith)
    (contDiffOn_halfSpaceGreenPotential_of_holder hF hFc hα hα1 hFM)
    (contDiffOn_halfSpaceGreenPotential_of_eq_zero_outside hF hFc
      fun y hy hn ↦ hFsupp y (le_of_lt hy) hn)
    (fun x ↦ (halfSpaceGreenPotential_coordinateReflection_of_odd (by decide) F x hFodd
      (hasIntegrableHalfSpaceGreenPotential_of_continuous hF hFc x)).2)
    (fun x hx ↦ halfSpaceGreenPotential_boundary F hx) (fun x hx ↦ ?_) (fun x hx hω0 ↦ ?_)
  · rw [neg_laplacian_halfSpaceGreenPotential_of_holder hF hFc hα hα1.le hFM hx]
    exact hFeq x hx.le
  · refine hχ.eq_one x ?_
    by_contra h
    exact hω0 (hsupp₀ x hx.le (by linarith [not_le.1 h]))

/-- **The stream function of the cell for Hölder vorticities.** For a vorticity `ω` continuous
and `α`-Hölder on the closed upper half-plane with `0 < α < 1`, odd in `x` there and vanishing
there outside a disc of radius `R < 1/2`, `cellStream ω` is a rescaled stream function of `ω` at
the scale one. This is the form that the local theory uses, for the vorticity of a solution at a
fixed time and for the symmetry of the velocity law. Proof: the existence theorem and the choice
in the definition of `cellStream`. -/
theorem isRescaledStream_cellStream_of_holder {ω : ℝ^2 → ℝ} {α M : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hω : ContinuousOn ω {y : ℝ^2 | 0 ≤ y 1})
    (hM : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |ω y - ω z| ≤ M * ‖y - z‖ ^ α)
    (hodd : IsTangentiallyOdd ω) {R : ℝ} (hR : R < 1 / 2)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → R ≤ ‖x‖ → ω x = 0) :
    IsRescaledStream 1 ω (cellStream ω) :=
  isRescaledStream_cellStream_of_exists
    (exists_isRescaledStream_of_holder hα hα1 hω hM hodd hR hsupp)

end Euler.BoundaryBlowup
