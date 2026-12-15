/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Localized.Setting
import PDE.Fluid.Euler.Axisymmetric.CylinderStreamExistence
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Laplacian.Regularity
import PDE.FDeriv.Calculus
import PDE.FDeriv.Reflection.Coordinate
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The correction profile of the localized source (Part I, Proposition 6.9)

## Motivation

Which explicit function cancels the quadratic term of the source `Z₂,₄` at the origin in Chen and
Hou, Part I (arXiv:2210.07191), Proposition 6.9? (step 2 of the Euler outline, the elliptic
estimates; question `bb-euler`)

## The idea

In the localized equation (6.19) with `i = 4`, the source `Z₂,₄` vanishes only to second order at
the origin, like `∂_xy Z₂,₄(0) x y`. The paper notes before Proposition 6.9 that `Z₂,₄ φ₁` is then
not bounded, where `φ₁` is the first weight of the norm `X₁` of (6.33). So the proposition bounds
a corrected source.

Let `κ = -(x y³/6) χ`, where `χ` is a smooth radial cutoff, equal to `1` on the unit disc and to
`0` outside the disc of radius `2`. On the open unit disc `κ` is the monomial `-(x y³/6)`, and
`-Δ(-(x y³/6)) = x y`. So the corrected source

```text
Z = Z₁,₄ + Z₂,₄ - ∂_xy Z₂,₄(0) (-Δκ)
```

has no term `x y` at the origin. The correction is one fixed function times one number. The
profile `κ` is smooth. The function `-Δκ` is odd in `x`, bounded with a bounded derivative, and
zero outside the closed disc of radius `2`, so it changes the source only near the origin.

## Main results

* `correctionProfile`: the profile `κ`, with the cutoff `radialCutoff 1` (one construction).
* `correctedSource`: the source `Z` of (6.34), for all scales `c` and all functions `φ` (a family).
* `neg_laplacian_correctionProfile`: `-Δκ = x y` at all points of the open unit disc.
* `contDiff_correctionProfile`: `κ` is `C^k` for all natural numbers `k`.
* `correctionProfile_eventuallyEq_zero`, `laplacian_correctionProfile_eventuallyEq_zero`: `κ` and
  `Δκ` vanish near all points with `|x| > 2`.
* `correctionProfile_coordinateReflection`, `laplacian_correctionProfile_coordinateReflection`:
  `κ` and `Δκ` are odd in `x`, at all points.
* `exists_bound_laplacian_correctionProfile`: one constant bounds `Δκ` and its derivative at all
  points.
* `cubic`, `hasDerivAt_cubic`: the cubic `-(t³/6)` of `κ` and its derivative; the mixed derivative
  at the origin in `Velocity/MainTerms.lean` uses them too.

## Relations

`Euler.BoundaryBlowup.mixedDeriv_potentialSource_zero` and `exists_correctedSource_pointwise` in
`Localized/CorrectionBounds.lean` compute `∂_xy Z₂,₄(0)` and bound `correctedSource` pointwise.
`exists_correctedSource_le` in `Localized/Correction.lean` is Proposition 6.9. `streamCorrection`
in `Velocity/RescaledVelocity.lean` is the multiple `Ψ₂ = -(3/4) C_l² φ_xy(0) κ` of the profile in
(6.40). `isHalfPlaneStream_correctionProfile` in `Stability/ProfileVelocityExpansionStream.lean`
shows that `κ` is the half-plane stream of `-Δκ`.

## What stays open

Nothing here. The constant of `exists_bound_laplacian_correctionProfile` is not computed.
-/

@[expose] public noncomputable section

open PDE (laplacian)
open Set Filter Metric GreenFunction SobolevSpace
open scoped Topology

open SobolevSpace.Approximation (radialCutoff)

open PDE (laplacian_const laplacian_neg partialDeriv_comp_coord partialDeriv_coord
  partialDeriv_mul)

open Euler.Cylinder (differentiableAt_comp_coord)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

/-! ### The profile and the corrected source -/

/-- The profile `κ = -(x y³/6) χ` of Part I, Proposition 6.9, with the radial cutoff
`χ = radialCutoff 1` (`1` on `|x| ≤ 1`, `0` on `|x| ≥ 2`):
`-Δκ = x y` on the unit disc. -/
def correctionProfile (x : ℝ^2) : ℝ :=
  -(x 0 * x 1 ^ 3 / 6) * radialCutoff 1 x

/-- The corrected source `Z = Z₁,₄ + Z₂,₄ - ∂_xy Z₂,₄(0) (-Δκ)` of Part I (6.34). -/
def correctedSource (c : ℝ) (φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  commutatorSource c 4 φ x + potentialSource c 4 φ x -
    (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 φ))) 0 * -laplacian correctionProfile x

/-! ### The cubic monomial -/

/-- The cubic `t ↦ -(t³/6)`: on the unit disc the profile `κ` is `x · cubic y`. -/
def cubic (t : ℝ) : ℝ := -(t ^ 3 / 6)

/-- The derivative of the cubic: `-(t²/2)`. -/
theorem hasDerivAt_cubic (t : ℝ) : HasDerivAt cubic (-(t ^ 2 / 2)) t := by
  have := ((hasDerivAt_pow 3 t).div_const 6).neg
  unfold cubic
  convert this using 1; norm_num; ring

private theorem deriv_cubic : deriv cubic = fun t ↦ -(t ^ 2 / 2) :=
  funext fun t ↦ (hasDerivAt_cubic t).deriv

/-- The derivative of the quadratic factor of the correction profile. -/
theorem hasDerivAt_quadratic (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-t) t := by
  have := ((hasDerivAt_pow 2 t).div_const 2).neg
  convert this using 1; norm_num

private theorem partialDeriv_cubicMonomial (i : Fin 2) (x : ℝ^2) :
    (∂[i] (fun y : ℝ^2 ↦ y 0 * cubic (y 1))) x =
      (if i = 0 then 1 else 0) * cubic (x 1) +
        x 0 * ((if i = 1 then 1 else 0) * -(x 1 ^ 2 / 2)) := by
  rw [partialDeriv_mul (f := fun y : ℝ^2 ↦ y 0) (g := fun y : ℝ^2 ↦ cubic (y 1))
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0).differentiableAt
    (differentiableAt_comp_coord (i := 1) (hasDerivAt_cubic (x 1)).differentiableAt),
    partialDeriv_coord, partialDeriv_comp_coord i 1 (hasDerivAt_cubic (x 1)).differentiableAt,
    deriv_cubic, smul_eq_mul]

private theorem laplacian_cubicMonomial (x : ℝ^2) :
    laplacian (fun y : ℝ^2 ↦ y 0 * cubic (y 1)) x = -(x 0 * x 1) := by
  unfold laplacian
  rw [Fin.sum_univ_two]
  have h0 : (fun y : ℝ^2 ↦ (∂[(0 : Fin 2)] (fun y : ℝ^2 ↦ y 0 * cubic (y 1))) y) =
      fun y ↦ cubic (y 1) := by
    funext y; rw [partialDeriv_cubicMonomial]; simp
  have h1 : (fun y : ℝ^2 ↦ (∂[(1 : Fin 2)] (fun y : ℝ^2 ↦ y 0 * cubic (y 1))) y) =
      fun y ↦ y 0 * -(y 1 ^ 2 / 2) := by
    funext y; rw [partialDeriv_cubicMonomial]; simp
  rw [h0, h1, partialDeriv_comp_coord 0 1 (hasDerivAt_cubic (x 1)).differentiableAt,
    partialDeriv_mul (f := fun y : ℝ^2 ↦ y 0) (g := fun y : ℝ^2 ↦ -(y 1 ^ 2 / 2))
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0).differentiableAt
      (differentiableAt_comp_coord (i := 1) (hasDerivAt_quadratic (x 1)).differentiableAt),
    partialDeriv_coord, partialDeriv_comp_coord 1 1 (hasDerivAt_quadratic (x 1)).differentiableAt,
    (hasDerivAt_quadratic (x 1)).deriv]
  simp

/-! ### Properties of the profile -/

/-- The correction profile is smooth. -/
theorem contDiff_correctionProfile (k : ℕ) : ContDiff ℝ k correctionProfile := by
  unfold correctionProfile
  have hb : ContDiff ℝ k (radialCutoff (n := 2) 1) := by
    exact SobolevSpace.Approximation.contDiff_radialCutoff (n := 2) 1 (k := (k : ℕ∞))
  have h0 : ContDiff ℝ k (fun y : ℝ^2 ↦ y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ k (fun y : ℝ^2 ↦ y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  exact (((h0.mul (h1.pow 3)).div_const 6).neg).mul hb

/-- On the open unit disc the correction profile is the monomial `-(x y³/6)`. -/
private theorem correctionProfile_eventuallyEq {x : ℝ^2} (hx : ‖x‖ < 1) :
    correctionProfile =ᶠ[𝓝 x] fun y ↦ y 0 * cubic (y 1) := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
  rw [mem_ball_zero_iff] at hy
  unfold correctionProfile cubic
  rw [SobolevSpace.Approximation.radialCutoff_eq_one one_pos hy.le]
  ring

/-- **The correction near the origin.** On the open unit disc, `-Δκ = x y`. -/
theorem neg_laplacian_correctionProfile {x : ℝ^2} (hx : ‖x‖ < 1) :
    -laplacian correctionProfile x = x 0 * x 1 := by
  rw [EuclideanLaplacian.laplacian_congr_nhds (correctionProfile_eventuallyEq hx),
    laplacian_cubicMonomial]
  ring

/-- Outside the closed disc of radius `2` the correction profile vanishes near each point. -/
theorem correctionProfile_eventuallyEq_zero {x : ℝ^2} (hx : 2 < ‖x‖) :
    correctionProfile =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hopen : IsOpen {y : ℝ^2 | 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hx] with y hy
  unfold correctionProfile
  rw [SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm one_pos (by linarith), mul_zero]

/-- `Δκ` vanishes near each point outside the closed disc of radius `2`. -/
theorem laplacian_correctionProfile_eventuallyEq_zero {x : ℝ^2} (hx : 2 < ‖x‖) :
    laplacian correctionProfile =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hopen : IsOpen {y : ℝ^2 | 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hx] with y hy
  rw [EuclideanLaplacian.laplacian_congr_nhds (correctionProfile_eventuallyEq_zero hy),
    laplacian_const]

/-- The correction profile is odd in `x`. -/
theorem correctionProfile_coordinateReflection (x : ℝ^2) :
    correctionProfile (𝐑 0 x) = -correctionProfile x := by
  unfold correctionProfile
  rw [SobolevSpace.Approximation.radialCutoff_eq_of_norm_eq 1
      (PDE.Common.norm_coordinateReflection 0 x),
    PDE.Common.coordinateReflection_apply_same,
    PDE.Common.coordinateReflection_apply_of_ne 0 1 (by decide)]
  ring

/-- `Δκ` is odd in `x`. -/
theorem laplacian_correctionProfile_coordinateReflection (x : ℝ^2) :
    laplacian correctionProfile (𝐑 0 x) = -laplacian correctionProfile x := by
  have h := PDE.Common.laplacian_comp_coordinateReflection 0 correctionProfile x
    (contDiff_correctionProfile 2)
  have hfun : (fun y ↦ correctionProfile (𝐑 0 y)) = -correctionProfile :=
    funext fun y ↦ correctionProfile_coordinateReflection y
  rw [hfun, laplacian_neg] at h
  linarith

/-- `Δκ` and its derivative are bounded. -/
theorem exists_bound_laplacian_correctionProfile :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ^2, |laplacian correctionProfile x| ≤ C ∧
      ‖fderiv ℝ (laplacian correctionProfile) x‖ ≤ C := by
  have hsupp : HasCompactSupport correctionProfile := by
    unfold correctionProfile
    exact (SobolevSpace.Approximation.radialCutoff_hasCompactSupport (n := 2) one_pos).mul_left
  have hL : ContDiff ℝ 1 (laplacian correctionProfile) :=
    (contDiff_correctionProfile 3).coordinate_laplacian (by norm_num)
  have hLc : HasCompactSupport (laplacian correctionProfile) := hsupp.coordinate_laplacian
  obtain ⟨C₁, hC₁⟩ := hL.continuous.bounded_above_of_compact_support hLc
  obtain ⟨C₂, hC₂⟩ := (hL.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hLc.fderiv ℝ)
  refine ⟨max C₁ C₂, (norm_nonneg _ |>.trans (hC₁ 0)).trans (le_max_left _ _), fun x ↦
    ⟨?_, (hC₂ x).trans (le_max_right _ _)⟩⟩
  rw [← Real.norm_eq_abs]
  exact (hC₁ x).trans (le_max_left _ _)

end Euler.BoundaryBlowup
