/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityRepresentation
import PDE.Fluid.Incompressible.StreamVelocityNorm
import PDE.Spaces.Sobolev.Boundary.Geometry.HalfSpace

/-!
# Bounds of the localized stream near the wall

## Motivation

The weighted stream of the cell, cut off, is a sum of three half-plane Green potentials. How
large are the three sources and the potentials, and what does this give for the gradient of
the stream? (step 1 of the Euler outline, the local theory near the wall; question `bb-euler`)

## The idea

At the scale `1`, let `f` be continuous with `|f| ≤ B` on the closed upper half-plane `H̄`, let
`φ` be its cell stream (`IsRescaledStream 1 f φ`) and `ψ = φ r^{1/2}`, and let `χ` be a cutoff
with radii `a < b` (`IsWallCutoff χ a b`). The barrier bound `|φ| ≤ B/4` gives

* `|ψ| ≤ B/4`, `|χ Ω†| ≤ B` and `|p| ≤ 3B/(16 (1 - b)²)` on `H̄` for the sources of the localized
  equation;
* on `H̄` inside the disc of radius `a`, `G[Z] = G[χ Ω†] - G[p] - ψ`, so `|G[Z]|` is at most
  `(c_b + 1/4) B` with `c_b = (1 + b²)(1 + 3/(16 (1 - b)²))`, and since `G[Z]` is harmonic there
  its derivatives are controlled by `B` (interior estimates of harmonic functions);
* on `H̄` inside the disc of radius `a` the velocity of `ψ` is
  `∇^⊥ψ = u[χ Ω†] - ∇^⊥G[Z] - u[p]` with `u[·]` the half-plane Biot-Savart velocity, so
  `|∇ψ| ≤ (c_b + 4 (c_b + 1/4)/(a - ρ)) B` on `H̄` inside the disc of radius `ρ < a`.

The commutator `Z` contains `∇ψ`, which is not yet bounded; the point of the second item is
that `G[Z]` is bounded without it, through the other three terms of the representation.

## Main results

* `wallSourceConst`: the constant `c_b` (definition), with `wallSourceConst_nonneg`.
* `abs_weightedStream_le`, `abs_cutoffVorticity_le`, `abs_wallPotential_le`: the bounds of `ψ`
  and of the two sources, for **all** cutoffs and all cell streams of data bounded by `B`.
* `abs_greenPotential_wallCommutator_le`: `|G[Z]| ≤ (c_b + 1/4) B` inside the disc of radius
  `a`, from `greenPotential_wallCommutator_eq` (the same scope, continuous data).
* `norm_iteratedFDeriv_greenPotential_wallCommutator_le`: the interior estimates
  `‖Dᵏ G[Z](x)‖ ≤ 2ᵏ (c_b + 1/4) B / rᵏ` when the closed disc of radius `k r` about `x` lies in
  the disc of radius `a` (**all** `k`), and `contDiffOn_greenPotential_wallCommutator`: `G[Z]`
  is smooth there.
* `fderiv_weightedStream_eq_sub`, `planarStreamVelocity_weightedStream_eq`: the representation of
  `Dψ` and of `∇^⊥ψ` on `H̄` inside the disc of radius `a` (**all** cutoffs and cell streams of
  continuous data).
* `norm_planarStreamVelocity_weightedStream_le`: the gradient bound, for **all** `ρ < a`.

## Relations

The barrier bound is `IsRescaledStream.abs_le` (`NearWallVelocityBound.lean`), and the
representation `ψ χ = G[χ Ω†] - G[Z] - G[p]` is `wallStream_eqOn_sub`
(`NearWallVelocityRepresentation.lean`). The sizes of the Green potential and of the
Biot-Savart velocity of a bounded source with bounded support, and the interior estimates of a
Green potential off the support of its source, are theorems of the library.

Every later estimate of the velocity near the wall uses these bounds:
`NearWallVelocitySize.lean` (the size of the velocity), `NearWallVelocityKato.lean` (the
derivative of the representation), `NearWallVelocityHolder.lean`,
`NearWallVelocityLogLipschitz.lean`, `NearWallVelocityExterior.lean` and the files on the
higher regularity.

## What stays open

Nothing in this module. The constants are explicit functions of the radii of the cutoff.
-/

@[expose] public noncomputable section

open PDE (laplacian)
open Set Filter Metric GreenFunction SobolevSpace IncompressibleFlow
open scoped Topology

open SobolevSpace.HalfSpace (closure_upper_two)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-- The constant `c_b = (1 + b²)(1 + 3/(16 (1 - b)²))` bounding the Green velocities of the
sources of a cutoff with outer radius `b`. -/
def wallSourceConst (b : ℝ) : ℝ := (1 + b ^ 2) * (1 + 3 / (16 * (1 - b) ^ 2))

/-- The constant `c_b` is nonnegative for every `b`. -/
theorem wallSourceConst_nonneg (b : ℝ) : 0 ≤ wallSourceConst b := by
  unfold wallSourceConst
  positivity

variable {χ φ f : ℝ^2 → ℝ} {a b B : ℝ}

private theorem coord_one_le_norm (y : ℝ^2) : y 1 ≤ ‖y‖ :=
  (le_abs_self _).trans (by simpa using PiLp.norm_apply_le y 1)

/-- The weighted stream is at most `B/4` on the closed unit half-disc. Proof: the barrier bound
`|φ| ≤ B/4` of the stream function of the cell, and `r^{1/2} ≤ 1` there. -/
theorem abs_weightedStream_le (hφ : IsRescaledStream 1 f φ)
    (hB : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) {y : ℝ^2} (hy : 0 ≤ y 1) (hy1 : ‖y‖ ≤ 1) :
    |weightedStream 1 φ y| ≤ B / 4 := by
  have hcell : y ∈ closedRescaledCell 1 := by
    refine ⟨?_, hy, ?_⟩
    · simpa using (show |y 0| ≤ ‖y‖ by simpa using PiLp.norm_apply_le y 0).trans hy1
    · simpa using (coord_one_le_norm y).trans hy1
  have h := hφ.abs_le one_pos hB hcell
  rw [one_pow, mul_one] at h
  exact (abs_weightedStream_le_abs φ zero_le_one hy).trans h

/-- The localized vorticity `χ Ω†` is at most `B` on the closed upper half-plane. -/
theorem abs_cutoffVorticity_le (hχ : IsWallCutoff χ a b)
    (hB : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) {y : ℝ^2} (hy : 0 ≤ y 1) :
    |χ y * weightedVorticity 1 f y| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y hy)
  by_cases hyb : b ≤ ‖y‖
  · simp [hχ.eq_zero y hyb, hB0]
  have h1 := coord_one_le_norm y
  have hr0 : 0 ≤ radius 1 y := by unfold radius; linarith [hχ.lt_one, not_le.mp hyb]
  have hr1 : radius 1 y ≤ 1 := by unfold radius; linarith
  have hs0 := Real.sqrt_nonneg (radius 1 y)
  have hs1 : Real.sqrt (radius 1 y) ≤ 1 := Real.sqrt_le_one.mpr hr1
  have hχ0 := (hχ.mem_Icc y).1
  have hχ1 := (hχ.mem_Icc y).2
  unfold weightedVorticity integratingFactor
  rw [abs_mul, abs_mul, abs_of_nonneg hχ0, abs_of_nonneg (mul_nonneg hr0 hs0)]
  have hrs : radius 1 y * Real.sqrt (radius 1 y) ≤ 1 := by nlinarith
  have h := mul_le_mul hχ1 (mul_le_mul (hB y hy) hrs (by positivity) hB0) (by positivity)
    zero_le_one
  simpa using h

/-- The potential source is at most `3B/(16 (1 - b)²)` on the closed upper half-plane. -/
theorem abs_wallPotential_le (hχ : IsWallCutoff χ a b) (hφ : IsRescaledStream 1 f φ)
    (hB : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) {y : ℝ^2} (hy : 0 ≤ y 1) :
    |wallPotential χ φ y| ≤ 3 / (16 * (1 - b) ^ 2) * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y hy)
  have hb1 : 0 < 1 - b := by linarith [hχ.lt_one]
  by_cases hyb : b ≤ ‖y‖
  · rw [wallPotential_eq_zero hχ φ hyb, abs_zero]
    positivity
  have h1 := coord_one_le_norm y
  have hr : 1 - b ≤ radius 1 y := by unfold radius; linarith [not_le.mp hyb]
  have hr0 : 0 < radius 1 y := hb1.trans_le hr
  have hψ := abs_weightedStream_le hφ hB hy (by linarith [not_le.mp hyb, hχ.lt_one])
  have hχ0 := (hχ.mem_Icc y).1
  have hχ1 := (hχ.mem_Icc y).2
  unfold wallPotential
  rw [abs_mul, abs_mul, abs_of_nonneg hχ0, abs_of_pos (by positivity : 0 < 3 / 4 / radius 1 y ^ 2)]
  have hq : 3 / 4 / radius 1 y ^ 2 ≤ 3 / 4 / (1 - b) ^ 2 := by gcongr
  have h := mul_le_mul (mul_le_mul hq hψ (abs_nonneg _) (by positivity)) hχ1 hχ0
    (by positivity)
  calc 3 / 4 / radius 1 y ^ 2 * |weightedStream 1 φ y| * χ y
      ≤ 3 / 4 / (1 - b) ^ 2 * (B / 4) * 1 := h
    _ = 3 / (16 * (1 - b) ^ 2) * B := by field_simp; ring

/-- The localized vorticity is continuous. -/
theorem continuous_cutoffVorticity (hχ : IsWallCutoff χ a b) (hf : Continuous f) :
    Continuous fun y ↦ χ y * weightedVorticity 1 f y :=
  hχ.contDiff.continuous.mul (continuous_weightedVorticity (c := 1) hf)

/-- The localized vorticity vanishes outside the open disc of radius `b`. -/
theorem cutoffVorticity_eq_zero (hχ : IsWallCutoff χ a b) (f : ℝ^2 → ℝ) {y : ℝ^2}
    (hy : b ≤ ‖y‖) : χ y * weightedVorticity 1 f y = 0 := by
  simp [hχ.eq_zero y hy]

/-- The localized vorticity has compact support. -/
theorem hasCompactSupport_cutoffVorticity (hχ : IsWallCutoff χ a b) (f : ℝ^2 → ℝ) :
    HasCompactSupport fun y ↦ χ y * weightedVorticity 1 f y :=
  hχ.hasCompactSupport.mul_right

/-- The Green velocity of the localized vorticity is at most `(1 + b²) B`. -/
theorem norm_halfPlaneVelocity_cutoffVorticity_le (hχ : IsWallCutoff χ a b) (hf : Continuous f)
    (hB : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) (x : ℝ^2) :
    ‖halfPlaneVelocity (fun y ↦ χ y * weightedVorticity 1 f y) x‖ ≤ (1 + b ^ 2) * B :=
  norm_halfPlaneVelocity_le_of_abs_le (continuous_cutoffVorticity hχ hf).continuousOn
    (fun _ _ hy ↦ cutoffVorticity_eq_zero hχ f hy.le) (hχ.pos.trans hχ.lt).le
    (fun _ hy ↦ abs_cutoffVorticity_le hχ hB hy) x

/-- The Green velocity of the potential source is at most `(1 + b²) 3B/(16 (1 - b)²)`. -/
theorem norm_halfPlaneVelocity_wallPotential_le (hχ : IsWallCutoff χ a b)
    (hφ : IsRescaledStream 1 f φ) (hB : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) (x : ℝ^2) :
    ‖halfPlaneVelocity (wallPotential χ φ) x‖ ≤ (1 + b ^ 2) * (3 / (16 * (1 - b) ^ 2) * B) :=
  norm_halfPlaneVelocity_le_of_abs_le
    (contDiff_wallPotential hχ hφ.contDiff).continuous.continuousOn
    (fun _ _ hy ↦ wallPotential_eq_zero hχ φ hy.le) (hχ.pos.trans hχ.lt).le
    (fun _ hy ↦ abs_wallPotential_le hχ hφ hB hy) x

/-- On the closed upper half-plane inside the disc of radius `a`,
`G[Z] = G[χ Ω†] - G[p] - ψ`. -/
theorem greenPotential_wallCommutator_eq (hχ : IsWallCutoff χ a b)
    (hφ : IsRescaledStream 1 f φ) (hf : Continuous f) {y : ℝ^2} (hy : 0 ≤ y 1)
    (hya : ‖y‖ < a) :
    halfSpaceGreenPotential (wallCommutator χ φ) y =
      halfSpaceGreenPotential (fun z ↦ χ z * weightedVorticity 1 f z) y -
        halfSpaceGreenPotential (wallPotential χ φ) y - weightedStream 1 φ y := by
  have h := wallStream_eqOn_sub hχ hφ hf (by rw [closure_upper_two]; exact hy)
  simp only [hχ.eq_one y hya.le, mul_one] at h
  linarith

/-- **The size of the commutator potential**: `|G[Z]| ≤ (c_b + 1/4) B` on the closed upper
half-plane inside the disc of radius `a`. The commutator contains the gradient of the stream,
which is not bounded at this stage, so the potential is bounded through the representation.
Proof: `G[Z] = G[χ Ω†] - G[p] - ψ` there, and each of the three terms is bounded by its source
or by the barrier bound. -/
theorem abs_greenPotential_wallCommutator_le (hχ : IsWallCutoff χ a b)
    (hφ : IsRescaledStream 1 f φ) (hf : Continuous f) (hB : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B)
    {y : ℝ^2} (hy : 0 ≤ y 1) (hya : ‖y‖ < a) :
    |halfSpaceGreenPotential (wallCommutator χ φ) y| ≤ (wallSourceConst b + 1 / 4) * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y hy)
  have hb0 : 0 ≤ b := (hχ.pos.trans hχ.lt).le
  have hy1 : y 1 ≤ 1 := by linarith [coord_one_le_norm y, hχ.lt, hχ.lt_one]
  have hg := abs_halfSpaceGreenPotential_le (continuous_cutoffVorticity hχ hf).continuousOn
    (fun _ _ hz ↦ cutoffVorticity_eq_zero hχ f hz.le) hb0
    (fun _ hz ↦ abs_cutoffVorticity_le hχ hB hz) hy
  have hp := abs_halfSpaceGreenPotential_le
    (contDiff_wallPotential hχ hφ.contDiff).continuous.continuousOn
    (fun _ _ hz ↦ wallPotential_eq_zero hχ φ hz.le) hb0
    (fun _ hz ↦ abs_wallPotential_le hχ hφ hB hz) hy
  have hψ := abs_weightedStream_le hφ hB hy (by linarith [hχ.lt, hχ.lt_one])
  rw [greenPotential_wallCommutator_eq hχ hφ hf hy hya]
  have hc1 : 0 ≤ (1 + b ^ 2) * B := by positivity
  have hc2 : 0 ≤ (1 + b ^ 2) * (3 / (16 * (1 - b) ^ 2) * B) := by positivity
  have hg' : (1 + b ^ 2) * B * y 1 ≤ (1 + b ^ 2) * B := by nlinarith
  have hp' : (1 + b ^ 2) * (3 / (16 * (1 - b) ^ 2) * B) * y 1 ≤
      (1 + b ^ 2) * (3 / (16 * (1 - b) ^ 2) * B) := by nlinarith
  have heq : (wallSourceConst b + 1 / 4) * B =
      (1 + b ^ 2) * B + (1 + b ^ 2) * (3 / (16 * (1 - b) ^ 2) * B) + B / 4 := by
    unfold wallSourceConst; ring
  rw [heq]
  calc _ ≤ |halfSpaceGreenPotential (fun z ↦ χ z * weightedVorticity 1 f z) y| +
        |halfSpaceGreenPotential (wallPotential χ φ) y| + |weightedStream 1 φ y| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by linarith

/-- **Interior estimates of the commutator potential**: `G[Z]` is harmonic inside the disc of
radius `a`, so `‖D^k G[Z](x)‖ ≤ 2^k (c_b + 1/4) B / r^k` when the closed disc of radius `k r`
about `x` lies inside the disc of radius `a`. -/
theorem norm_iteratedFDeriv_greenPotential_wallCommutator_le (hχ : IsWallCutoff χ a b)
    (hφ : IsRescaledStream 1 f φ) (hf : Continuous f) (hB : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B)
    (k : ℕ) {x : ℝ^2} {r : ℝ} (hr : 0 < r) (hball : closedBall x ((k : ℝ) * r) ⊆ ball 0 a) :
    ‖iteratedFDeriv ℝ k (halfSpaceGreenPotential (wallCommutator χ φ)) x‖ ≤
      2 ^ k * ((wallSourceConst b + 1 / 4) * B) / r ^ k :=
  norm_iteratedFDeriv_halfSpaceGreenPotential_le_of_eq_zero
    (contDiff_wallCommutator hχ hφ.contDiff).continuous (hasCompactSupport_wallCommutator hχ φ)
    (fun _ _ hy ↦ wallCommutator_eq_zero hχ φ (Or.inl hy))
    (fun _ hy hya ↦ abs_greenPotential_wallCommutator_le hχ hφ hf hB hy hya) k hr hball

/-- The commutator potential is smooth inside the disc of radius `a`. -/
theorem contDiffOn_greenPotential_wallCommutator (hχ : IsWallCutoff χ a b)
    (hφ : ContDiff ℝ 2 φ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (halfSpaceGreenPotential (wallCommutator χ φ)) (ball 0 a) :=
  contDiffOn_halfSpaceGreenPotential_of_eq_zero (contDiff_wallCommutator hχ hφ).continuous
    (hasCompactSupport_wallCommutator hχ φ) fun _ _ hy ↦ wallCommutator_eq_zero hχ φ (Or.inl hy)

/-- **The gradient representation**: on the closed upper half-plane inside the disc of
radius `a`, `Dψ = D G[χ Ω†] - D G[Z] - D G[p]`. -/
theorem fderiv_weightedStream_eq_sub (hχ : IsWallCutoff χ a b) (hφ : IsRescaledStream 1 f φ)
    (hf : Continuous f) {x : ℝ^2} (hx : 0 ≤ x 1) (hxa : ‖x‖ < a) :
    fderiv ℝ (weightedStream 1 φ) x =
      fderiv ℝ (halfSpaceGreenPotential fun y ↦ χ y * weightedVorticity 1 f y) x -
        fderiv ℝ (halfSpaceGreenPotential (wallCommutator χ φ)) x -
        fderiv ℝ (halfSpaceGreenPotential (wallPotential χ φ)) x := by
  have hloc : weightedStream 1 φ =ᶠ[𝓝 x] fun y ↦ weightedStream 1 φ y * χ y := by
    filter_upwards [hχ.eventuallyEq_one hxa] with y hy
    rw [hy, mul_one]
  rw [hloc.fderiv_eq]
  have hG1 := differentiable_halfSpaceGreenPotential (continuous_cutoffVorticity hχ hf)
    (hasCompactSupport_cutoffVorticity hχ f)
  have hG2 := differentiable_halfSpaceGreenPotential
    (contDiff_wallCommutator hχ hφ.contDiff).continuous (hasCompactSupport_wallCommutator hχ φ)
  have hG3 := differentiable_halfSpaceGreenPotential
    (contDiff_wallPotential hχ hφ.contDiff).continuous (hasCompactSupport_wallPotential hχ φ)
  rw [fderiv_eq_of_eqOn_closure_upper (wallStream_eqOn_sub hχ hφ hf) hx
    ((contDiff_wallStream hχ hφ.contDiff).differentiable (by norm_num) x)
    (((hG1 x).sub (hG2 x)).sub (hG3 x))]
  exact (((hG1 x).hasFDerivAt.sub (hG2 x).hasFDerivAt).sub (hG3 x).hasFDerivAt).fderiv

/-- **The velocity representation**: on the closed upper half-plane inside the disc of
radius `a`, `∇^⊥ψ = u[χ Ω†] - ∇^⊥G[Z] - u[p]`. -/
theorem planarStreamVelocity_weightedStream_eq (hχ : IsWallCutoff χ a b)
    (hφ : IsRescaledStream 1 f φ) (hf : Continuous f) {x : ℝ^2} (hx : 0 ≤ x 1)
    (hxa : ‖x‖ < a) :
    planarStreamVelocity (weightedStream 1 φ) x =
      halfPlaneVelocity (fun y ↦ χ y * weightedVorticity 1 f y) x -
        planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ)) x -
        halfPlaneVelocity (wallPotential χ φ) x := by
  simp only [halfPlaneVelocity, planarStreamVelocity_eq_fderivRotation,
    fderiv_weightedStream_eq_sub hχ hφ hf hx hxa, map_sub]

/-- **The gradient bound**: on the closed upper half-plane inside the disc of radius `ρ < a`,
`|∇ψ| ≤ (c_b + 4 (c_b + 1/4)/(a - ρ)) B`. All bounds of the velocity near the wall start from
it. Proof: in the velocity representation the two Biot-Savart velocities are bounded by the
sizes of their sources, and the gradient of the harmonic potential `G[Z]` by the interior
estimate of order one on the disc of radius `(a - ρ)/2` about the point. -/
theorem norm_planarStreamVelocity_weightedStream_le (hχ : IsWallCutoff χ a b)
    (hφ : IsRescaledStream 1 f φ) (hf : Continuous f) (hB : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B)
    {ρ : ℝ} (hρ : ρ < a) {x : ℝ^2} (hx : 0 ≤ x 1) (hxρ : ‖x‖ ≤ ρ) :
    ‖planarStreamVelocity (weightedStream 1 φ) x‖ ≤
      (wallSourceConst b + 4 * (wallSourceConst b + 1 / 4) / (a - ρ)) * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  have haρ : 0 < a - ρ := by linarith
  have hr : 0 < (a - ρ) / 2 := by linarith
  have hball : closedBall x (((1 : ℕ) : ℝ) * ((a - ρ) / 2)) ⊆ ball 0 a := by
    intro z hz
    rw [mem_closedBall, Nat.cast_one, one_mul] at hz
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' z x
    rw [← dist_eq_norm] at this
    linarith
  have hZ := norm_iteratedFDeriv_greenPotential_wallCommutator_le hχ hφ hf hB 1 hr hball
  rw [norm_iteratedFDeriv_one, pow_one, pow_one] at hZ
  have hZ' : ‖planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ)) x‖ ≤
      4 * (wallSourceConst b + 1 / 4) / (a - ρ) * B := by
    rw [norm_planarStreamVelocity_eq]
    refine hZ.trans_eq ?_
    field_simp
    ring
  have hg := norm_halfPlaneVelocity_cutoffVorticity_le hχ hf hB x
  have hp := norm_halfPlaneVelocity_wallPotential_le hχ hφ hB x
  rw [planarStreamVelocity_weightedStream_eq hχ hφ hf hx (hxρ.trans_lt hρ)]
  have heq : (wallSourceConst b + 4 * (wallSourceConst b + 1 / 4) / (a - ρ)) * B =
      (1 + b ^ 2) * B + 4 * (wallSourceConst b + 1 / 4) / (a - ρ) * B +
        (1 + b ^ 2) * (3 / (16 * (1 - b) ^ 2) * B) := by
    unfold wallSourceConst; ring
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hg hZ')) hp)

end Euler.BoundaryBlowup
