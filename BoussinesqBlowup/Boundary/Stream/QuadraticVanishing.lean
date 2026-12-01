/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stream.DecayingStream
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import PDE.Fluid.Boussinesq.VorticityStream.OriginJetUniqueness
import PDE.Analysis.Calculus.Taylor.Vanishing
import PDE.FDeriv.PartialDeriv.WordBounds
import PDE.FDeriv.Calculus
import PDE.FDeriv.PartialDeriv.Smooth
import PDE.FDeriv.Reflection.Coordinate
import PDE.Analysis.Calculus.HalfSpaceGluing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# Velocity vanishing for vorticities with a quadratic jet

## Motivation

The perturbation of the vorticity vanishes to second order at the origin, but its mixed second
derivative `ω_xy(0)` does not vanish. Does the velocity without its linear part still vanish to
third order there? (step 2 of the outline, the finite-rank split: the order of vanishing of the
modes and of the remainder; question `bb-steps`)

## The idea

Part I (4.59b) (`eq:vel_reg:b`): for a vorticity `ω` odd in `x₁` with `∇ω(0) = 0`, the velocity
with the linear part removed satisfies `ũ = O(|x|³)` and `∇ũ = O(|x|²)` at the origin. The
quadratic jet `ω_xy(0) x₁ x₂` does not have to vanish: subtracting `ω_xy(0) g₀` for the explicit
`g₀ = -Δψ₀`, `ψ₀ = -(x₁ x₂³/6) β`, with `β = 1` near the origin, leaves a vorticity vanishing to
third order, to which the theorems of `Stream/DecayingStream.lean` for decaying vorticities
apply, and the velocity of `ψ₀` near the origin is the polynomial `(x₁ x₂²/2, -x₂³/6)`. The
velocity quantities are linear in the stream function, so the two parts add.

## Main results

* `unitCutoff`, `quadraticStream`, `quadraticVorticity`: the cutoff `β`, the stream function `ψ₀`
  and the vorticity `g₀` (definitions; one example).
* `quadraticVorticity_eq`, `quadraticVorticity_jets`: `g₀ = x₁ x₂` on the unit disc, and its jets
  at the origin.
* `isHalfPlaneStream_quadraticStream`: `ψ₀` is the half-plane stream function of `g₀`.
* `streamStrain_quadraticStream`, `vanishesToOrder_strainFreeVelocity_quadraticStream`: the strain
  of `ψ₀` at the origin is zero and its velocity quantities vanish to the orders of (4.59b).
* `strainFreeVelocity_of_contDiff`: the velocity quantities of a stream function that is `C²` on
  the plane, as ordinary partial derivatives (all such stream functions).
* `VanishesToOrder.eq_zero_of_two`: a function that is `O(|x|²)` on the closed half-plane and
  differentiable at the origin has zero value and zero gradient there (all such functions).
* `vanishesToOrder_of_words`: a `Cⁿ` function whose derivatives of order less than `n` vanish at
  the origin vanishes to order `n` (all `n`).
* `IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_of_quadratic`: the five vanishing
  statements of (4.59b) (all half-plane stream functions of a `C³` decaying vorticity odd in `x₁`
  that vanishes to second order at the origin).

## Relations

The order of vanishing `VanishesToOrder` is defined in `Interfaces/Perturbation.lean`. The
theorems for vorticities that vanish to third order are
`IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_u_of_decay` and the four next to it in
`Stream/DecayingStream.lean`. The cutoff is `Real.smoothTransition` of Mathlib.

`FiniteRank/ModeJets.lean` uses the main theorem for the velocity of the approximate solutions.
`VanishesToOrder.eq_zero_of_two` is used there and in `FiniteRank/JetEvolution.lean`,
`Stability/SplitState.lean`, `EulerBlowup/Boundary/Stability/ForcingComparison.lean` and
`EulerBlowup/Boundary/Stability/JetIdentity.lean`.

## What stays open

Nothing in this module.
-/

@[expose] public noncomputable section

open EuclideanSpace (abs_apply_le_norm)
namespace Boussinesq.BoundaryBlowup

open Filter Set PDE PDE.Common Asymptotics IncompressibleFlow
open PDE (laplacian partialDerivWithin)
open scoped Topology ContDiff

set_option linter.missingDocs true

/-- The radial cutoff `β(x) = χ_e(2 - |x|²)`: one on the unit disc, zero outside the disc of
radius `√2`. -/
def unitCutoff (x : ℝ^2) : ℝ :=
  Real.smoothTransition (2 - ‖x‖ ^ 2)

/-- The stream function `ψ₀ = -(1/6) x₁ x₂³ β`. -/
def quadraticStream (x : ℝ^2) : ℝ :=
  -(1 / 6) * (x 0 * (x 1 * x 1 * x 1) * unitCutoff x)

/-- The vorticity `g₀ = -Δψ₀`; it equals `x₁ x₂` near the origin. -/
def quadraticVorticity (x : ℝ^2) : ℝ :=
  -laplacian quadraticStream x

/-- The radial cutoff `β` is smooth. -/
theorem contDiff_unitCutoff : ContDiff ℝ ∞ unitCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

/-- The cutoff `β` equals one on the open unit disc. -/
theorem unitCutoff_of_norm_lt {x : ℝ^2} (hx : ‖x‖ < 1) : unitCutoff x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  linarith

/-- The cutoff `β` vanishes where `|x| ≥ 3/2`. -/
theorem unitCutoff_of_le_norm {x : ℝ^2} (hx : 3 / 2 ≤ ‖x‖) : unitCutoff x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  nlinarith

/-- The cutoff `β` is even in `x₁`: the reflection `x₁ ↦ -x₁` does not change it. -/
theorem unitCutoff_reflection (x : ℝ^2) :
    unitCutoff (coordinateReflection 0 x) = unitCutoff x := by
  simp [unitCutoff, norm_coordinateReflection]

/-- The stream function `ψ₀` is smooth. -/
theorem contDiff_quadraticStream : ContDiff ℝ ∞ quadraticStream := by
  unfold quadraticStream
  have h0 : ContDiff ℝ ∞ (fun x : ℝ^2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : ℝ^2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul ((h0.mul ((h1.mul h1).mul h1)).mul contDiff_unitCutoff)

/-- The vorticity `g₀ = -Δψ₀` is smooth. -/
theorem contDiff_quadraticVorticity : ContDiff ℝ ∞ quadraticVorticity :=
  (contDiff_laplacian_coord contDiff_quadraticStream).neg

/-- Near the origin `ψ₀` is the polynomial `-(1/6) x₁ x₂³`. -/
theorem quadraticStream_eventuallyEq :
    quadraticStream =ᶠ[𝓝 0] fun x ↦ -(1 / 6) * (x 0 * (x 1 * x 1 * x 1)) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ^2) one_pos] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  simp [quadraticStream, unitCutoff_of_norm_lt hx]

/-- The partial derivatives of the polynomial `-(1/6) x₁ x₂³`. -/
theorem partialDeriv_quadraticPolynomial :
    ∂[0] (fun x : ℝ^2 ↦ -(1 / 6) * (x 0 * (x 1 * x 1 * x 1))) =
        (fun x ↦ -(1 / 6) * (x 1 * x 1 * x 1)) ∧
      ∂[1] (fun x : ℝ^2 ↦ -(1 / 6) * (x 0 * (x 1 * x 1 * x 1))) =
        (fun x ↦ -(1 / 2) * (x 0 * (x 1 * x 1))) := by
  constructor <;> funext y
  · have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).differentiableAt
    simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
  · have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).differentiableAt
    simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
    ring

/-- `g₀ = x₁ x₂` on the unit disc. -/
theorem quadraticVorticity_eq {x : ℝ^2} (hx : ‖x‖ < 1) : quadraticVorticity x = x 0 * x 1 := by
  have hgerm : quadraticStream =ᶠ[𝓝 x] fun y ↦ -(1 / 6) * (y 0 * (y 1 * y 1 * y 1)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball (0 : ℝ^2) 1 by simpa)]
      with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    simp [quadraticStream, unitCutoff_of_norm_lt hy]
  have h0 := (hgerm.partialDeriv 0)
  have h1 := (hgerm.partialDeriv 1)
  obtain ⟨p0, p1⟩ := partialDeriv_quadraticPolynomial
  rw [p0] at h0
  rw [p1] at h1
  have e0 : (∂[0] (∂[0] quadraticStream)) x = 0 := by
    rw [partialDeriv_congr_nhds 0 h0]
    have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i).differentiableAt
    simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
  have e1 : (∂[1] (∂[1] quadraticStream)) x = -(x 0 * x 1) := by
    rw [partialDeriv_congr_nhds 1 h1]
    have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i).differentiableAt
    simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
    ring
  simp only [quadraticVorticity, laplacian, Fin.sum_univ_two, e0, e1]
  ring

/-- The stream function `ψ₀` is odd in `x₁`. -/
theorem quadraticStream_reflection (x : ℝ^2) :
    quadraticStream (coordinateReflection 0 x) = -quadraticStream x := by
  simp only [quadraticStream, unitCutoff_reflection, coordinateReflection_apply_same,
    coordinateReflection_apply_of_ne 0 1 (show (1 : Fin 2) ≠ 0 by decide)]
  ring

/-- The stream function `ψ₀` vanishes where `|x| ≥ 3/2`. -/
theorem quadraticStream_of_le_norm {x : ℝ^2} (hx : 3 / 2 ≤ ‖x‖) : quadraticStream x = 0 := by
  simp [quadraticStream, unitCutoff_of_le_norm hx]

/-- The vorticity `g₀` is odd in `x₁`, because the Laplacian commutes with the reflection `x₁ ↦
-x₁`. -/
theorem quadraticVorticity_reflection (x : ℝ^2) :
    quadraticVorticity (coordinateReflection 0 x) = -quadraticVorticity x := by
  have h := laplacian_comp_coordinateReflection 0 quadraticStream x
    (contDiff_quadraticStream.of_le (by norm_cast))
  have hf : (fun y ↦ quadraticStream (coordinateReflection 0 y)) = fun y ↦ -quadraticStream y :=
    funext quadraticStream_reflection
  rw [hf] at h
  simp only [quadraticVorticity]
  rw [← h, show (fun y ↦ -quadraticStream y) = -quadraticStream from rfl, laplacian_neg]

/-- The vorticity `g₀` vanishes where `|x| > 2`, because `ψ₀` vanishes on a neighbourhood of such a
point. -/
theorem quadraticVorticity_of_two_lt {x : ℝ^2} (hx : 2 < ‖x‖) : quadraticVorticity x = 0 := by
  have hgerm : quadraticStream =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (3 / 2 : ℝ) < ‖x‖ by linarith)] with y hy
    exact quadraticStream_of_le_norm (le_of_lt hy)
  have h0 : (∂[0] (∂[0] quadraticStream)) x = 0 := by
    rw [partialDeriv_second_congr_nhds 0 hgerm]
    simp
  have h1 : (∂[1] (∂[1] quadraticStream)) x = 0 := by
    rw [partialDeriv_second_congr_nhds 1 hgerm]
    simp
  simp [quadraticVorticity, laplacian, Fin.sum_univ_two, h0, h1]

/-- `ψ₀` is the half-plane stream function of `g₀`. So the velocity of `g₀` is known in closed
form near the origin. Proof: `ψ₀` is smooth, `g₀ = -Δψ₀` by definition, `ψ₀` vanishes on `x₂ = 0`,
is odd in `x₁` and has compact support. -/
theorem isHalfPlaneStream_quadraticStream :
    IsHalfPlaneStream quadraticVorticity quadraticStream where
  contDiffOn := (contDiff_quadraticStream.of_le (by norm_cast)).contDiffOn
  poisson x _ := by simp [quadraticVorticity]
  boundary x₁ := by simp [quadraticStream, horizontalBoundaryPoint]
  odd x _ := quadraticStream_reflection x
  growth := by
    have hfar : ∀ᶠ x : ℝ^2 in cocompact (ℝ^2), 2 ≤ ‖x‖ :=
      tendsto_norm_cocompact_atTop.eventually_ge_atTop 2
    refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [hfar.filter_mono inf_le_left] with x hx
    exact (quadraticStream_of_le_norm (by linarith)).symm

/-- The partial derivatives of `ψ₀` near the origin. -/
theorem partialDeriv_quadraticStream_eventuallyEq :
    ∂[0] quadraticStream =ᶠ[𝓝 0] (fun x ↦ -(1 / 6) * (x 1 * x 1 * x 1)) ∧
      ∂[1] quadraticStream =ᶠ[𝓝 0] (fun x ↦ -(1 / 2) * (x 0 * (x 1 * x 1))) := by
  obtain ⟨p0, p1⟩ := partialDeriv_quadraticPolynomial
  have hb : ∀ᶠ y in 𝓝 (0 : ℝ^2), ∀ᶠ z in 𝓝 y, quadraticStream z =
      -(1 / 6) * (z 0 * (z 1 * z 1 * z 1)) :=
    quadraticStream_eventuallyEq.eventually_nhds
  constructor
  · filter_upwards [hb] with y hy
    rw [show -(1 / 6) * (y 1 * y 1 * y 1) =
      (∂[0] fun x : ℝ^2 ↦ -(1 / 6) * (x 0 * (x 1 * x 1 * x 1))) y by rw [p0]]
    exact partialDeriv_congr_nhds 0 hy
  · filter_upwards [hb] with y hy
    rw [show -(1 / 2) * (y 0 * (y 1 * y 1)) =
      (∂[1] fun x : ℝ^2 ↦ -(1 / 6) * (x 0 * (x 1 * x 1 * x 1))) y by rw [p1]]
    exact partialDeriv_congr_nhds 1 hy

/-- The strain of `ψ₀` at the origin is zero. -/
theorem streamStrain_quadraticStream : streamStrain quadraticStream = 0 := by
  obtain ⟨-, h1⟩ := partialDeriv_quadraticStream_eventuallyEq
  have hc : ContinuousAt (∂[0] (∂[1] quadraticStream)) 0 := by
    exact (contDiff_partialDeriv_of_succ (m := 0) (contDiff_partialDeriv_of_succ (m := 1)
      (contDiff_quadraticStream.of_le (by norm_cast)))).continuous.continuousAt
  have h0 : (∂[0] (∂[1] quadraticStream)) 0 = 0 := by
    rw [partialDeriv_congr_nhds 0 h1]
    have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : ℝ^2) i).differentiableAt
    simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
  have := Boussinesq.neBot_upperHalfPlane
  unfold streamStrain mixedDerivAtOrigin originLimit
  rw [(hc.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq, h0, neg_zero]

/-- For a stream function `C²` on the plane, the velocity quantities on the closed upper
half-plane in terms of ordinary partial derivatives. -/
theorem strainFreeVelocity_of_contDiff {ψ : ℝ^2 → ℝ} (hψ : ContDiff ℝ 2 ψ) {x : ℝ^2}
    (hx : 0 ≤ x 1) :
    strainFreeVelocity ψ .u x = -(∂[1] ψ) x - streamStrain ψ * x 0 ∧
      strainFreeVelocity ψ .v x = (∂[0] ψ) x + streamStrain ψ * x 1 ∧
      strainFreeVelocity ψ .ux x = -(∂[0] (∂[1] ψ)) x - streamStrain ψ ∧
      strainFreeVelocity ψ .uy x = -(∂[1] (∂[1] ψ)) x ∧
      strainFreeVelocity ψ .vx x = (∂[0] (∂[0] ψ)) x := by
  have hU : UniqueDiffOn ℝ {y : ℝ^2 | 0 ≤ y 1} :=
    PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hd : ∀ y, DifferentiableAt ℝ ψ y := fun y ↦ (hψ.differentiable (by norm_num)) y
  have hd' : ∀ i : Fin 2, ∀ y, DifferentiableAt ℝ (∂[i] ψ) y := fun i y ↦
    ((contDiff_partialDeriv_of_succ (m := 1) hψ).differentiable (by norm_num)) y
  have h1 : ∀ i : Fin 2, EqOn (partialDerivWithin i ψ {y : ℝ^2 | 0 ≤ y 1}) (∂[i] ψ)
      {y : ℝ^2 | 0 ≤ y 1} := fun i y hy ↦ (hd y).partialDerivWithin_eq i (hU y hy)
  have h2 : ∀ i j : Fin 2, partialDerivWithin j (partialDerivWithin i ψ {y : ℝ^2 | 0 ≤ y 1})
      {y : ℝ^2 | 0 ≤ y 1} x = (∂[j] (∂[i] ψ)) x := fun i j ↦ by
    rw [partialDerivWithin_congr j (h1 i) hx]
    exact (hd' i x).partialDerivWithin_eq j (hU x hx)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change -partialDerivWithin 1 ψ {y : ℝ^2 | 0 ≤ y 1} x - streamStrain ψ * x 0 = _
    rw [h1 1 hx]
  · change partialDerivWithin 0 ψ {y : ℝ^2 | 0 ≤ y 1} x + streamStrain ψ * x 1 = _
    rw [h1 0 hx]
  · change -partialDerivWithin 0 (partialDerivWithin 1 ψ {y : ℝ^2 | 0 ≤ y 1})
      {y : ℝ^2 | 0 ≤ y 1} x - streamStrain ψ = _
    rw [h2 1 0]
  · change -partialDerivWithin 1 (partialDerivWithin 1 ψ {y : ℝ^2 | 0 ≤ y 1})
      {y : ℝ^2 | 0 ≤ y 1} x = _
    rw [h2 1 1]
  · change partialDerivWithin 0 (partialDerivWithin 0 ψ {y : ℝ^2 | 0 ≤ y 1})
      {y : ℝ^2 | 0 ≤ y 1} x = _
    rw [h2 0 0]

/-- The velocity quantities of `ψ₀` vanish to the orders of (4.59b). -/
theorem vanishesToOrder_strainFreeVelocity_quadraticStream :
    VanishesToOrder 3 (strainFreeVelocity quadraticStream .u) ∧
      VanishesToOrder 3 (strainFreeVelocity quadraticStream .v) ∧
      VanishesToOrder 2 (strainFreeVelocity quadraticStream .ux) ∧
      VanishesToOrder 2 (strainFreeVelocity quadraticStream .uy) ∧
      VanishesToOrder 2 (strainFreeVelocity quadraticStream .vx) := by
  have hψ : ContDiff ℝ 2 quadraticStream := contDiff_quadraticStream.of_le (by norm_cast)
  obtain ⟨e0, e1⟩ := partialDeriv_quadraticStream_eventuallyEq
  have hb := e0.eventually_nhds
  have hb' := e1.eventually_nhds
  -- second derivatives near the origin
  have f01 : ∀ᶠ y in 𝓝 (0 : ℝ^2), (∂[0] (∂[1] quadraticStream)) y = -(1 / 2) * (y 1 * y 1) := by
    filter_upwards [hb'] with y hy
    rw [partialDeriv_congr_nhds 0 hy]
    have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).differentiableAt
    simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
  have f11 : ∀ᶠ y in 𝓝 (0 : ℝ^2), (∂[1] (∂[1] quadraticStream)) y = -(y 0 * y 1) := by
    filter_upwards [hb'] with y hy
    rw [partialDeriv_congr_nhds 1 hy]
    have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).differentiableAt
    simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
    ring
  have f00 : ∀ᶠ y in 𝓝 (0 : ℝ^2), (∂[0] (∂[0] quadraticStream)) y = 0 := by
    filter_upwards [hb] with y hy
    rw [partialDeriv_congr_nhds 0 hy]
    have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).differentiableAt
    simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord, partialDeriv_const]
    simp
  have hev : ∀ᶠ y in 𝓝[{x : ℝ^2 | 0 ≤ x 1}] (0 : ℝ^2),
      0 ≤ y 1 ∧ (∂[0] quadraticStream) y = -(1 / 6) * (y 1 * y 1 * y 1) ∧
      (∂[1] quadraticStream) y = -(1 / 2) * (y 0 * (y 1 * y 1)) ∧
      (∂[0] (∂[1] quadraticStream)) y = -(1 / 2) * (y 1 * y 1) ∧
      (∂[1] (∂[1] quadraticStream)) y = -(y 0 * y 1) ∧ (∂[0] (∂[0] quadraticStream)) y = 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds e0, nhdsWithin_le_nhds e1,
      nhdsWithin_le_nhds f01, nhdsWithin_le_nhds f11, nhdsWithin_le_nhds f00]
      with y hy h0 h1 h2 h3 h4
    exact ⟨hy, h0, h1, h2, h3, h4⟩
  have m3 : ∀ y : ℝ^2, |y 0 * (y 1 * y 1)| ≤ ‖y‖ ^ 3 := fun y ↦ by
    rw [abs_mul, abs_mul, pow_succ, pow_two]
    have a0 := abs_apply_le_norm y 0
    have a1 := abs_apply_le_norm y 1
    have := mul_le_mul a1 a1 (abs_nonneg _) (norm_nonneg _)
    nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), norm_nonneg y,
      mul_nonneg (abs_nonneg (y 1)) (abs_nonneg (y 1))]
  have m3' : ∀ y : ℝ^2, |y 1 * y 1 * y 1| ≤ ‖y‖ ^ 3 := fun y ↦ by
    rw [abs_mul, abs_mul, pow_succ, pow_two]
    have a1 := abs_apply_le_norm y 1
    have := mul_le_mul a1 a1 (abs_nonneg _) (norm_nonneg _)
    nlinarith [abs_nonneg (y 1), norm_nonneg y, mul_nonneg (abs_nonneg (y 1)) (abs_nonneg (y 1))]
  have m2 : ∀ y : ℝ^2, |y 0 * y 1| ≤ ‖y‖ ^ 2 := fun y ↦ by
    rw [abs_mul, pow_two]
    exact mul_le_mul (abs_apply_le_norm y 0) (abs_apply_le_norm y 1) (abs_nonneg _) (norm_nonneg _)
  have m2' : ∀ y : ℝ^2, |y 1 * y 1| ≤ ‖y‖ ^ 2 := fun y ↦ by
    rw [abs_mul, pow_two]
    exact mul_le_mul (abs_apply_le_norm y 1) (abs_apply_le_norm y 1) (abs_nonneg _) (norm_nonneg _)
  refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound 1 ?_, IsBigO.of_bound 1 ?_,
    IsBigO.of_bound 1 ?_, IsBigO.of_bound 1 ?_⟩
  all_goals
    filter_upwards [hev] with y ⟨hy, h0, h1, h2, h3, h4⟩
    obtain ⟨v1, v2, v3, v4, v5⟩ := strainFreeVelocity_of_contDiff hψ hy
    simp only [Real.norm_eq_abs, norm_pow, abs_norm, one_mul]
  · rw [v1, h1, streamStrain_quadraticStream]
    have := m3 y
    calc |-(-(1 / 2) * (y 0 * (y 1 * y 1))) - 0 * y 0| = 1 / 2 * |y 0 * (y 1 * y 1)| := by
          rw [zero_mul, sub_zero, neg_mul, neg_neg, abs_mul]; norm_num
      _ ≤ ‖y‖ ^ 3 := by nlinarith [abs_nonneg (y 0 * (y 1 * y 1))]
  · rw [v2, h0, streamStrain_quadraticStream]
    have := m3' y
    calc |-(1 / 6) * (y 1 * y 1 * y 1) + 0 * y 1| = 1 / 6 * |y 1 * y 1 * y 1| := by
          rw [zero_mul, add_zero, abs_mul]; norm_num
      _ ≤ ‖y‖ ^ 3 := by nlinarith [abs_nonneg (y 1 * y 1 * y 1)]
  · rw [v3, h2, streamStrain_quadraticStream]
    have := m2' y
    calc |-(-(1 / 2) * (y 1 * y 1)) - 0| = 1 / 2 * |y 1 * y 1| := by
          rw [sub_zero, neg_mul, neg_neg, abs_mul]; norm_num
      _ ≤ ‖y‖ ^ 2 := by nlinarith [abs_nonneg (y 1 * y 1)]
  · rw [v4, h3, neg_neg]
    exact m2 y
  · rw [v5, h4, abs_zero]
    positivity

/-- A function `O(|x|²)` on the closed half-plane and differentiable at the origin has zero value
and zero partial derivatives there. It converts an order of vanishing into conditions on the
jets. Proof: the bound at the origin itself gives `f(0) = 0`; the derivative along a coordinate
axis is a limit of difference quotients at points of the closed half-plane, where
`|f| ≤ C |x|²`, so it is zero. -/
theorem VanishesToOrder.eq_zero_of_two {f : ℝ^2 → ℝ} (hf : VanishesToOrder 2 f)
    (hd : DifferentiableAt ℝ f 0) : f 0 = 0 ∧ ∀ a : Fin 2, (∂[a] f) 0 = 0 := by
  obtain ⟨C, hC⟩ := hf.bound
  have h0 : ‖f 0‖ ≤ C * ‖‖(0 : ℝ^2)‖ ^ 2‖ := (mem_of_mem_nhdsWithin (by simp) hC :)
  have hf0 : f 0 = 0 := by simpa using h0
  refine ⟨hf0, fun a ↦ ?_⟩
  set e : ℝ^2 := EuclideanSpace.single a 1
  have hray : HasDerivAt (fun t : ℝ ↦ f (t • e)) ((∂[a] f) 0) 0 := by
    have hd' : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • e) := by
      rw [zero_smul]; exact hd.hasFDerivAt
    have h := hd'.comp_hasDerivAt (0 : ℝ) (by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e)
    exact h
  have hslope := hray.tendsto_slope_zero_right
  have hzero : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (((0 : ℝ) + t) • e) - f ((0 : ℝ) • e)))
      (𝓝[>] 0) (𝓝 0) := by
    simp only [zero_add, zero_smul, hf0, sub_zero, smul_eq_mul]
    have hmap : Tendsto (fun t : ℝ ↦ t • e) (𝓝[>] 0) (𝓝[{x : ℝ^2 | 0 ≤ x 1}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ ↦ t • e) (𝓝 0) (𝓝 ((0 : ℝ) • e)) :=
          (continuous_id.smul continuous_const).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        change 0 ≤ (t • e) 1
        by_cases ha : a = 1
        · simp [e, ha, ht.le]
        · simp [e, Ne.symm ha]
    have hC' := hmap.eventually hC
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hC', Ioo_mem_nhdsGT (show (0 : ℝ) < ε / (|C| + 1) by positivity)]
      with t ht htε
    have hnorm : ‖t • e‖ = t := by
      simp [e, norm_smul, abs_of_pos htε.1]
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos htε.1]
    have hb : |f (t • e)| ≤ |C| * t ^ 2 := by
      have := ht
      rw [hnorm, Real.norm_eq_abs, norm_pow, Real.norm_eq_abs, abs_of_pos htε.1] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have htpos := htε.1
    calc t⁻¹ * |f (t • e)| ≤ t⁻¹ * (|C| * t ^ 2) := by gcongr
      _ = |C| * t := by field_simp
      _ < ε := by
        have := htε.2
        rw [lt_div_iff₀ (by positivity)] at this
        nlinarith [abs_nonneg C]
  exact tendsto_nhds_unique hslope hzero

/-- A `Cⁿ` function whose derivative words of length less than `n` vanish at the origin vanishes to
order `n`. -/
theorem vanishesToOrder_of_words {f : ℝ^2 → ℝ} {n : ℕ} (hf : ContDiff ℝ n f)
    (hw : ∀ w : List (Fin 2), w.length < n → iteratedPartialDeriv w f 0 = 0) :
    VanishesToOrder n f := by
  have h0 : ∀ j < n, iteratedFDeriv ℝ j f 0 = 0 := fun j hj ↦ by
    have := norm_iteratedFDeriv_le_of_forall_word j (f := f) (x := 0)
      ((hf.of_le (by exact_mod_cast hj.le)).contDiffAt) (η := 0) fun w hw' ↦ by
        rw [hw w (hw' ▸ hj), norm_zero]
    simpa using this
  obtain ⟨δ, hδ⟩ := (isCompact_closedBall (0 : ℝ^2) 1).exists_bound_of_continuousOn
    ((hf.continuous_iteratedFDeriv le_rfl).continuousOn (s := Metric.closedBall 0 1))
  refine IsBigO.of_bound δ ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ^2) one_pos)] with y hy
  have := PDE.Analysis.norm_le_mul_pow_of_vanishing hf ((convex_closedBall (0 : ℝ^2) 1).starConvex
    (Metric.mem_closedBall_self zero_le_one)) h0 hδ hy
  simpa using this

/-- The jets of `g₀` at the origin: zero value and gradient, `∂ₓ∂ᵧ g₀(0) = 1`, and zero pure
second derivatives. -/
theorem quadraticVorticity_jets :
    quadraticVorticity 0 = 0 ∧ (∀ a : Fin 2, (∂[a] quadraticVorticity) 0 = 0) ∧
      (∂[0] (∂[0] quadraticVorticity)) 0 = 0 ∧ (∂[1] (∂[1] quadraticVorticity)) 0 = 0 ∧
      (∂[0] (∂[1] quadraticVorticity)) 0 = 1 ∧ (∂[1] (∂[0] quadraticVorticity)) 0 = 1 := by
  have hg : quadraticVorticity =ᶠ[𝓝 0] fun x ↦ x 0 * x 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ^2) one_pos] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact quadraticVorticity_eq hx
  have hb := hg.eventually_nhds
  have hp : ∀ a : Fin 2, ∀ᶠ y in 𝓝 (0 : ℝ^2), (∂[a] quadraticVorticity) y =
      (if a = 0 then 1 else 0) * y 1 + y 0 * (if a = 1 then 1 else 0) := fun a ↦ by
    filter_upwards [hb] with y hy
    rw [partialDeriv_congr_nhds a hy]
    have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).differentiableAt
    simp (disch := fun_prop) only [partialDeriv_mul, partialDeriv_coord]
  have hsecond : ∀ a b : Fin 2, (∂[a] (∂[b] quadraticVorticity)) 0 =
      (if b = 0 then 1 else 0) * (if a = 1 then 1 else 0) +
        (if a = 0 then 1 else 0) * (if b = 1 then 1 else 0) := fun a b ↦ by
    rw [partialDeriv_congr_nhds a (hp b)]
    have dc (i : Fin 2) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : ℝ^2) i).differentiableAt
    simp (disch := fun_prop) only [partialDeriv_add, partialDeriv_mul, partialDeriv_coord,
      partialDeriv_const]
    fin_cases a <;> fin_cases b <;> simp
  refine ⟨?_, fun a ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simp [hg.eq_of_nhds]
  · rw [Filter.Eventually.self_of_nhds (hp a)]
    simp
  · rw [hsecond]; simp
  · rw [hsecond]; simp
  · rw [hsecond]; simp
  · rw [hsecond]; simp

/-- For a `C³` function on the plane that is odd in `x₁` on the closed upper half-plane, every
partial derivative of order at most three with an even number of derivatives in `x₁` vanishes at the
origin. -/
theorem tendsto_zero_of_odd {w : ℝ^2 → ℝ} (hw : ContDiff ℝ 3 w) (hodd : IsTangentiallyOdd w)
    (l : List (Fin 2)) (hl : l.length ≤ 3) (he : Even (l.count 0)) :
    iteratedPartialDeriv l w 0 = 0 := by
  have hs : Boussinesq.IsSmoothToBoundary 3 w := Boussinesq.IsSmoothToBoundary.of_contDiff hw
  have hpar : PDE.Common.IsReflectionEigenfunctionOn upperHalfPlane 0 (-1) w := fun x hx ↦ by
    rw [hodd x (le_of_lt (show 0 < x 1 from hx)), neg_one_mul]
  have ht := hs.tendsto_zero_of_parity l hl hpar (by rw [he.neg_one_pow]; ring)
  have hc : ContinuousAt (iteratedPartialDeriv l w) 0 :=
    ((contDiffOn_iteratedPartialDeriv isOpen_univ l (m := 0)
      ((hw.of_le (by exact_mod_cast (by omega : l.length + 0 ≤ 3))).contDiffOn)).continuousOn
      ).continuousAt (by simp)
  have := Boussinesq.neBot_upperHalfPlane
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) ht

/-- **Part I (4.59b) for a quadratic jet**: for a half-plane stream function of a `C³` decaying
vorticity odd in `x₁` and vanishing to second order at the origin, `ũ, ṽ = O(|x|³)` and
`ũ_x, ũ_y, ṽ_x = O(|x|²)` on the closed upper half-plane. Proof: subtract `ω_xy(0) g₀` from the
vorticity and `ω_xy(0) ψ₀` from the stream function. The remainder vanishes to third order (its
pure second derivatives vanish by oddness), is decaying, and has the remaining stream function,
so the theorems for decaying vorticities apply; the velocity of `ψ₀` vanishes to the same
orders, and the velocity quantities are linear in the stream function. -/
theorem IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_of_quadratic {w ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream w ψ) (hw : ContDiff ℝ 3 w) (hodd : IsTangentiallyOdd w)
    {C β : ℝ} (hβ : 0 < β) (hdecay : ∀ x : ℝ^2, 0 < x 1 → |w x| ≤ C * (1 + ‖x‖) ^ (-β))
    (h2 : VanishesToOrder 2 w) :
    VanishesToOrder 3 (strainFreeVelocity ψ .u) ∧ VanishesToOrder 3 (strainFreeVelocity ψ .v) ∧
      VanishesToOrder 2 (strainFreeVelocity ψ .ux) ∧
      VanishesToOrder 2 (strainFreeVelocity ψ .uy) ∧
      VanishesToOrder 2 (strainFreeVelocity ψ .vx) := by
  set p := (∂[0] (∂[1] w)) 0
  set rest : ℝ^2 → ℝ := fun x ↦ w x - p * quadraticVorticity x with hrest
  set ψr : ℝ^2 → ℝ := fun x ↦ ψ x - p * quadraticStream x with hψr
  have hg := contDiff_quadraticVorticity
  have hg3 : ContDiff ℝ 3 quadraticVorticity := hg.of_le (by norm_cast)
  have hr3 : ContDiff ℝ 3 rest := hw.sub (contDiff_const.mul hg3)
  obtain ⟨hw0, hw1⟩ := h2.eq_zero_of_two ((hw.differentiable (by norm_num)) 0)
  obtain ⟨hg0, hg1, hg00, hg11, hg01, hg10⟩ := quadraticVorticity_jets
  have hw00 := tendsto_zero_of_odd hw hodd [0, 0] (by simp) (by decide)
  have hw11 := tendsto_zero_of_odd hw hodd [1, 1] (by simp) (by decide)
  have hw10 : (∂[1] (∂[0] w)) 0 = p :=
    partialDeriv_partialDeriv_comm_at 1 0 ((hw.of_le (by norm_num)).contDiffAt)
  -- the derivative words of `rest` vanish at the origin
  have hd : ∀ y, DifferentiableAt ℝ w y := fun y ↦ (hw.differentiable (by norm_num)) y
  have hdg : ∀ y, DifferentiableAt ℝ quadraticVorticity y := fun y ↦
    (hg3.differentiable (by norm_num)) y
  have hr1 : ∀ a : Fin 2, ∂[a] rest = fun y ↦ (∂[a] w) y - p * (∂[a] quadraticVorticity) y :=
    fun a ↦ funext fun y ↦ by
      rw [hrest]
      rw [partialDeriv_sub (hd y) ((hdg y).const_mul p)]
      congr 1
      simpa [smul_eq_mul] using partialDeriv_const_smul (i := a) (f := quadraticVorticity)
        (x := y) p
  have hd1 : ∀ a : Fin 2, ∀ y, DifferentiableAt ℝ (∂[a] w) y := fun a y ↦
    ((contDiff_partialDeriv_of_succ (m := 2) hw).differentiable (by norm_num)) y
  have hdg1 : ∀ a : Fin 2, ∀ y, DifferentiableAt ℝ (∂[a] quadraticVorticity) y := fun a y ↦
    ((contDiff_partialDeriv_of_succ (m := 2) hg3).differentiable (by norm_num)) y
  have hr2 : ∀ a b : Fin 2, (∂[a] (∂[b] rest)) 0 =
      (∂[a] (∂[b] w)) 0 - p * (∂[a] (∂[b] quadraticVorticity)) 0 := fun a b ↦ by
    rw [hr1 b, partialDeriv_sub (hd1 b 0) ((hdg1 b 0).const_mul p)]
    congr 1
    simpa [smul_eq_mul] using partialDeriv_const_smul (i := a)
      (f := ∂[b] quadraticVorticity) (x := (0 : ℝ^2)) p
  have hpair : ∀ a b : Fin 2, (∂[a] (∂[b] w)) 0 - p * (∂[a] (∂[b] quadraticVorticity)) 0 = 0 := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [show (∂[0] (∂[0] w)) 0 = 0 from hw00, hg00]; ring
    · rw [hg01]; ring
    · rw [hw10, hg10]; ring
    · rw [show (∂[1] (∂[1] w)) 0 = 0 from hw11, hg11]; ring
  have hwords : ∀ l : List (Fin 2), l.length < 3 → iteratedPartialDeriv l rest 0 = 0 := by
    intro l hl
    match l, hl with
    | [], _ => simp [iteratedPartialDeriv, hrest, hw0, hg0]
    | [a], _ =>
      change (∂[a] rest) 0 = 0
      rw [hr1 a]
      simp [hw1 a, hg1 a]
    | [a, b], _ =>
      change (∂[a] (∂[b] rest)) 0 = 0
      rw [hr2 a b]
      exact hpair a b
  have h3 : VanishesToOrder 3 rest := vanishesToOrder_of_words hr3 hwords
  have h2r : VanishesToOrder 2 rest :=
    vanishesToOrder_of_words (hr3.of_le (by norm_num)) fun l hl ↦ hwords l (by omega)
  -- the tangential derivative within the closed half-plane vanishes to second order
  have hU : UniqueDiffOn ℝ {y : ℝ^2 | 0 ≤ y 1} := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hdr : ∀ y, DifferentiableAt ℝ rest y := fun y ↦ (hr3.differentiable (by norm_num)) y
  have h2' : VanishesToOrder 2 (partialDerivWithin 0 rest {y | 0 ≤ y 1}) := by
    have hc2 : ContDiff ℝ 2 (∂[0] rest) := contDiff_partialDeriv_of_succ (m := 2) hr3
    have hv : VanishesToOrder 2 (∂[0] rest) := vanishesToOrder_of_words hc2 fun l hl ↦ by
      match l, hl with
      | [], _ => exact hwords [0] (by simp)
      | [a], _ => exact hwords [a, 0] (by simp)
    refine hv.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ((hdr y).partialDerivWithin_eq 0 (hU y hy)).symm
  -- the decaying class
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ^2) 2).exists_bound_of_continuousOn
    hg3.continuous.continuousOn
  have hD : IsDecayingVorticity rest := by
    refine ⟨hr3.contDiffOn.of_le (by norm_num), fun y hy ↦ ?_, C + |p| * M * 3 ^ β, β, hβ,
      fun y hy ↦ ?_⟩
    · simp only [hrest, hodd y hy, quadraticVorticity_reflection]
      ring
    · have hw' := hdecay y hy
      have hpos : 0 < (1 + ‖y‖) ^ (-β) := Real.rpow_pos_of_pos (by positivity) _
      have hg' : |p * quadraticVorticity y| ≤ |p| * M * 3 ^ β * (1 + ‖y‖) ^ (-β) := by
        rw [abs_mul]
        by_cases hy2 : ‖y‖ ≤ 2
        · have hgy : |quadraticVorticity y| ≤ M := by
            simpa using hM y (by simpa using hy2)
          have h3b : 1 ≤ 3 ^ β * (1 + ‖y‖) ^ (-β) := by
            have : (3 : ℝ) ^ (-β) ≤ (1 + ‖y‖) ^ (-β) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
            have h33 : (3 : ℝ) ^ β * 3 ^ (-β) = 1 := by
              rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
            nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 3 by norm_num) β]
          have hM0 : 0 ≤ M := (abs_nonneg _).trans hgy
          calc |p| * |quadraticVorticity y| ≤ |p| * M := by gcongr
            _ = |p| * M * 1 := by ring
            _ ≤ |p| * M * (3 ^ β * (1 + ‖y‖) ^ (-β)) := by gcongr
            _ = _ := by ring
        · rw [quadraticVorticity_of_two_lt (by linarith), abs_zero, mul_zero]
          have hM0 : 0 ≤ M := (abs_nonneg _).trans (by simpa using hM 0 (by simp))
          positivity
      calc |rest y| ≤ |w y| + |p * quadraticVorticity y| := by
            simp only [hrest]; exact abs_sub _ _
        _ ≤ C * (1 + ‖y‖) ^ (-β) + |p| * M * 3 ^ β * (1 + ‖y‖) ^ (-β) := add_le_add hw' hg'
        _ = (C + |p| * M * 3 ^ β) * (1 + ‖y‖) ^ (-β) := by ring
  -- the stream function of the remainder
  have hq := isHalfPlaneStream_quadraticStream
  have hq2 : ContDiff ℝ 2 quadraticStream := contDiff_quadraticStream.of_le (by norm_cast)
  have hr : IsHalfPlaneStream rest ψr := by
    refine ⟨hψ.contDiffOn.sub (contDiffOn_const.mul hq.contDiffOn), fun x hx ↦ ?_,
      fun x₁ ↦ ?_, fun x hx ↦ ?_, hψ.growth.sub (hq.growth.const_mul_left p)⟩
    · have hψx : ContDiffAt ℝ 2 ψ x := hψ.contDiffOn.contDiffAt
        (mem_of_superset (isOpen_upperHalfPlane.mem_nhds hx)
          fun y (hy : 0 < y 1) ↦ (le_of_lt hy : 0 ≤ y 1))
      have := laplacian_sub ψ (fun y ↦ p * quadraticStream y) x hψx
        (contDiffAt_const.mul hq2.contDiffAt)
      simp only [hψr]
      rw [this, laplacian_const_smul]
      have hp := hψ.poisson x hx
      simp only [hrest, quadraticVorticity]
      linarith
    · simp only [hψr, hψ.boundary, hq.boundary, mul_zero, sub_zero]
    · simp only [hψr, hψ.odd x hx, quadraticStream_reflection]
      ring
  have ru := IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_u_of_decay hD hr h3
  have rv := IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_v_of_decay hD hr h3
  have rux := IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_ux_of_decay hD hr h2'
  have rvx := IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_vx_of_decay hD hr h2'
  have ruy := IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_uy_of_decay hD hr h2' h2r
  obtain ⟨qu, qv, qux, quy, qvx⟩ := vanishesToOrder_strainFreeVelocity_quadraticStream
  -- linearity of the velocity quantities
  have hlin : ∀ f x, strainFreeVelocity ψ f x =
      strainFreeVelocity ψr f x + p * strainFreeVelocity quadraticStream f x := by
    intro f x
    have hsum : (∑ k : Fin 2, (![1, p] : Fin 2 → ℝ) k • (![ψr, quadraticStream] k)) = ψ := by
      funext y
      simp [Fin.sum_univ_two, hψr]
    have := strainFreeVelocity_sum_smul Finset.univ (![1, p] : Fin 2 → ℝ)
      (![ψr, quadraticStream]) (by intro k _; fin_cases k; exacts [hr.contDiffOn, hq.contDiffOn])
      f x
    rw [hsum] at this
    simpa [Fin.sum_univ_two] using this
  have hcomb : ∀ (f : VelocityComponent) {n : ℕ}, VanishesToOrder n (strainFreeVelocity ψr f) →
      VanishesToOrder n (strainFreeVelocity quadraticStream f) →
      VanishesToOrder n (strainFreeVelocity ψ f) := fun f _ h₁ h₂ ↦
    (h₁.add (h₂.const_mul_left p)).congr_left fun x ↦ (hlin f x).symm
  exact ⟨hcomb _ ru qu, hcomb _ rv qv, hcomb _ rux qux, hcomb _ ruy quy, hcomb _ rvx qvx⟩

end Boussinesq.BoundaryBlowup
