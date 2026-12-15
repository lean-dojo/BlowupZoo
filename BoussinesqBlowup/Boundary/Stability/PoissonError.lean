/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.ModifiedSystem
public import BoussinesqBlowup.Boundary.Stream.DecayingStream
import BoussinesqBlowup.Boundary.Stream.ProfileStream
import PDE.FDeriv.Calculus
import PDE.FDeriv.Laplacian.Bound
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Laplacian.Regularity
import PDE.FDeriv.PartialDeriv.OpenSet
import PDE.FDeriv.PartialDeriv.WithinVanishing
import PDE.FDeriv.Reflection.Coordinate
import PDE.Analysis.Calculus.HalfSpaceGluing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

/-!
# The stream function of the Poisson error

## Motivation

The profile solves `-Δψ̄ = ω̄` exactly, but its numerical stream function `φ̄^N` does not. Is the
strain at the origin of the stream of the Poisson error the functional `c_ω` of that error? This
module proves it for the part `ε̄₁` of the error, a hypothesis of the modified system (step 3 of
the outline, the energy; question `bb-steps`).

## The idea

For a profile with `FrozenProfile.Spec`, the part `ε̄₁ = ε̄ - ε̄_xy(0) Δ((x y³/6) χ_ε̄)` of the
Poisson error `ε̄ = ω̄ + Δφ̄^N` (Part I (5.92), Part II (C.19)) is a decaying vorticity in the
sense of `IsDecayingVorticity`, and `ψ̄ - φ̄^N + ε̄_xy(0) (x y³/6) χ_ε̄` is its half-plane stream
function. Hence the strain of that stream is the functional `c_ω(ε̄₁)` of Part I (5.67), the
hypothesis `hε` of `FrozenProfile.Spec.modifiedSystem_eq`.

The decay `|ε̄₁| ≤ C (1 + |x|)^{ᾱ₁}` comes from the decay of `ω̄` and of `∇²φ̄^N` (Part I (Decay))
and the compact support of the corrector `(x y³/6) χ_ε̄`. The stream function is in the
uniqueness class: it solves the Poisson equation, vanishes on the boundary, is odd in `x₁`, and
is `o(|x|²)` at infinity, because the gradient of `φ̄^N` grows like `|x|^{1 + ᾱ₁}` with
`1 + ᾱ₁ < 1`. For a decaying vorticity the strain of the stream function in this class is the
integral `c_ω`.

## Main results

* `poissonCorrector_coordinateReflection`, `poissonCorrector_boundary`,
  `hasCompactSupport_poissonCorrector`: the corrector `(x y³/6) χ_ε̄` is odd in `x₁`, vanishes on
  the boundary and has compact support (one explicit function).
* `FrozenProfile.Spec.contDiffOn_poissonErrorRemainder`,
  `FrozenProfile.Spec.isTangentiallyOdd_poissonErrorRemainder`: `ε̄₁` is `C²` up to the boundary
  and odd in `x₁` (all profiles with `P.Spec`).
* `FrozenProfile.Spec.abs_poissonErrorRemainder_le`: `|ε̄₁| ≤ C (1 + |x|)^{ᾱ₁}` (all profiles with
  `P.Spec`; the constant is not computed).
* `FrozenProfile.Spec.isDecayingVorticity_poissonErrorRemainder`: the regularity, parity and
  decay hypotheses of the half-plane potential hold for this same error (construction).
* `FrozenProfile.Spec.isHalfPlaneStream_poissonErrorRemainder`: the stream function is in the
  uniqueness class `IsHalfPlaneStream` (all profiles with `P.Spec`).
* `FrozenProfile.Spec.streamStrain_poissonErrorRemainderStream`:
  `streamStrain ψ_ε̄₁ = strainAtOrigin ε̄₁` (all profiles with `P.Spec`).

## Relations

The Poisson error, its part `ε̄₁`, the corrector and the cutoff are defined in
`Interfaces/Profile.lean`; the regularity of `ψ̄ - φ̄^N` and of the corrector is in
`Stability/ModifiedSystem.lean`. The decay of the profile and of `φ̄^N` are fields of
`FrozenProfile.Spec` (`Interfaces/ProfileSpec.lean`). The last step is
`IsHalfPlaneStream.streamStrain_eq_of_decay` with `isDecayingVorticity_of_decay`
(`Stream/DecayingStream.lean`).

`Stability/SplitEvolution.lean` and `Stability/StrainRegularity.lean` use
`FrozenProfile.Spec.streamStrain_poissonErrorRemainderStream` as the hypothesis of the modified
system. `Stability/PoissonErrorSplit.lean`, `Stability/PoissonErrorVelocity.lean`,
`Stability/JetDefect.lean` and `Stability/CombinedVelocity.lean` use the regularity, the
symmetry, the decay and the stream function of `ε̄₁`. For 3D Euler,
`EulerBlowup/Boundary/Stability/ForcingComparison.lean` and
`EulerBlowup/Boundary/Stability/TwoPointBounds.lean` use the strain identity.

## What stays open

Nothing in this module beyond `P.Spec`, which is a hypothesis. The size of the Poisson error is
not bounded here: its bounds are hypotheses of the bundle (`NumericalBounds.poissonError`).
-/
@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter Asymptotics IncompressibleFlow PDE PDE.Common
open PDE (laplacian laplacianWithin partialDerivWithin)
open scoped Topology

set_option linter.missingDocs true

/-! ### The corrector `(x y³/6) χ_ε̄` -/

/-- For `ν₂ > 0` the cutoff `κ(t; ν₁, ν₂)` vanishes where `|t| ≥ ν₂`. -/
theorem nearCutoff_eq_zero {ν₁ ν₂ t : ℝ} (hν₂ : 0 < ν₂) (ht : ν₂ ≤ |t|) :
    nearCutoff ν₁ ν₂ t = 0 := by
  rw [nearCutoff, Real.smoothTransition.one_of_one_le ((one_le_div hν₂).2 ht), sub_self,
    mul_zero]

/-- The cutoff `κ(t; ν₁, ν₂)` is even in `t`. -/
theorem nearCutoff_neg (ν₁ ν₂ t : ℝ) : nearCutoff ν₁ ν₂ (-t) = nearCutoff ν₁ ν₂ t := by
  simp only [nearCutoff, abs_neg]

/-- The corrector is odd in `x₁`. -/
theorem poissonCorrector_coordinateReflection (x : ℝ^2) :
    poissonCorrector (coordinateReflection 0 x) = -poissonCorrector x := by
  simp only [poissonCorrector, poissonCutoff, coordinateReflection_apply_same,
    coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide), nearCutoff_neg]
  ring

/-- The corrector vanishes on the boundary. -/
theorem poissonCorrector_boundary (x₁ : ℝ) : poissonCorrector (horizontalBoundaryPoint x₁) = 0 := by
  simp [poissonCorrector]

/-- The corrector vanishes outside the ball of radius `3`. -/
theorem poissonCorrector_eq_zero {x : ℝ^2} (hx : 3 < ‖x‖) : poissonCorrector x = 0 := by
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [sq_abs]
  by_cases h0 : 3 / 2 ≤ |x 0|
  · simp [poissonCorrector, poissonCutoff, nearCutoff_eq_zero (by norm_num : (0 : ℝ) < 3 / 2) h0]
  · by_cases h1 : 3 / 2 ≤ |x 1|
    · simp [poissonCorrector, poissonCutoff,
        nearCutoff_eq_zero (by norm_num : (0 : ℝ) < 3 / 2) h1]
    · exfalso
      rw [not_le] at h0 h1
      have a0 : x 0 ^ 2 < (3 / 2) ^ 2 := by nlinarith [abs_nonneg (x 0), sq_abs (x 0)]
      have a1 : x 1 ^ 2 < (3 / 2) ^ 2 := by nlinarith [abs_nonneg (x 1), sq_abs (x 1)]
      nlinarith [norm_nonneg x]

/-- The corrector `(x₁ x₂³/6) χ_ε̄` has compact support: it vanishes outside the closed ball of
radius `3`. -/
theorem hasCompactSupport_poissonCorrector : HasCompactSupport poissonCorrector :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) 3) fun x hx ↦
    poissonCorrector_eq_zero (by simpa using hx)

/-- The Laplacian of the corrector is `C²`. -/
theorem contDiff_laplacian_poissonCorrector : ContDiff ℝ 2 (laplacian poissonCorrector) :=
  contDiff_poissonCorrector.coordinate_laplacian (by simp)

/-- The Laplacian of the corrector has compact support. -/
theorem hasCompactSupport_laplacian_poissonCorrector :
    HasCompactSupport (laplacian poissonCorrector) :=
  hasCompactSupport_poissonCorrector.coordinate_laplacian

/-- The Laplacian of the corrector vanishes outside the ball of radius `3`. -/
theorem laplacian_poissonCorrector_eq_zero {x : ℝ^2} (hx : 3 < ‖x‖) :
    laplacian poissonCorrector x = 0 := by
  refine EuclideanLaplacian.laplacian_eq_zero_of_notMem_tsupport ?_
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact poissonCorrector_eq_zero hy

/-- The Laplacian of the corrector is odd in `x₁`. -/
theorem laplacian_poissonCorrector_coordinateReflection (x : ℝ^2) :
    laplacian poissonCorrector (coordinateReflection 0 x) = -laplacian poissonCorrector x := by
  have h : (fun y ↦ poissonCorrector (coordinateReflection 0 y)) = -poissonCorrector := by
    funext y
    simp [poissonCorrector_coordinateReflection]
  rw [← laplacian_comp_coordinateReflection 0 poissonCorrector x
    (contDiff_poissonCorrector.of_le (by simp)), h, laplacian_neg]

namespace FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec)
include hP

/-! ### Regularity, symmetry and decay of `ε̄₁` -/

/-- The Poisson error `ε̄ = ω̄ + Δφ̄^N` is `C²` on the closed upper half-plane. -/
theorem contDiffOn_poissonError : ContDiffOn ℝ 2 P.poissonError {y | 0 ≤ y 1} := by
  have hu : UniqueDiffOn ℝ {y : ℝ^2 | 0 ≤ y 1} :=
    PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hφ := hP.numericalStream_regular.contDiffOn
  have hΔ : ContDiffOn ℝ 2 (laplacianWithin P.numericalStream {y | 0 ≤ y 1}) {y | 0 ≤ y 1} := by
    change ContDiffOn ℝ 2 (fun x ↦ ∑ i : Fin 2, partialDerivWithin i
      (partialDerivWithin i P.numericalStream {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x) _
    exact ContDiffOn.sum fun i _ ↦
      (hφ.partialDerivWithin i hu (m := 3) (by norm_num)).partialDerivWithin i hu (by norm_num)
  exact (hP.vorticity_regular.contDiffOn.of_le (by norm_num)).add hΔ

/-- `ε̄₁` is `C²` on the closed upper half-plane. -/
theorem contDiffOn_poissonErrorRemainder :
    ContDiffOn ℝ 2 P.poissonErrorRemainder {y | 0 ≤ y 1} :=
  hP.contDiffOn_poissonError.sub
    (contDiffOn_const.mul contDiff_laplacian_poissonCorrector.contDiffOn)

/-- `ε̄₁` is odd in `x₁`. -/
theorem isTangentiallyOdd_poissonErrorRemainder : IsTangentiallyOdd P.poissonErrorRemainder := by
  intro x hx
  have hs : ∀ y ∈ {y : ℝ^2 | 0 ≤ y 1}, coordinateReflection 0 y ∈ {y : ℝ^2 | 0 ≤ y 1} :=
    fun y hy ↦ by simpa [coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)] using hy
  have hΔ := laplacianWithin_coordinateReflection_of_odd hs hP.numericalStream_odd
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1)
    (hP.numericalStream_regular.contDiffOn.of_le (by norm_num)) hx
  simp only [FrozenProfile.poissonErrorRemainder, FrozenProfile.poissonError,
    FrozenProfile.poissonErrorMixed, hP.symmetric.vorticity_odd x hx, hΔ,
    laplacian_poissonCorrector_coordinateReflection]
  ring

/-- **The decay of `ε̄₁`**: `|ε̄₁(x)| ≤ C (1 + |x|)^{ᾱ₁}` on the open upper half-plane, from the
decay of `ω̄` and of `∇²φ̄^N` (Part I (Decay)) and the compact support of the corrector. With it
`ε̄₁` is a decaying vorticity, for which the strain of the stream is the integral `c_ω`. Proof:
`ε̄₁ = ω̄ + Δφ̄^N - ε̄_xy(0) Δ((x y³/6) χ_ε̄)`; the first two terms decay by `P.Spec`, the third is
bounded and vanishes outside the ball of radius `3`. -/
theorem abs_poissonErrorRemainder_le : ∃ C, ∀ x ∈ upperHalfPlane,
    |P.poissonErrorRemainder x| ≤ C * (1 + ‖x‖) ^ P.farFieldExponent := by
  obtain ⟨C₁, hC₁⟩ := hP.vorticity_decay
  obtain ⟨C₂, hC₂⟩ := hP.numericalStream_decay
  obtain ⟨M, hM⟩ := contDiff_laplacian_poissonCorrector.continuous.bounded_above_of_compact_support
    hasCompactSupport_laplacian_poissonCorrector
  set α := P.farFieldExponent with hα_def
  have hα : α < 0 := by linarith [hP.farFieldExponent_mem.2]
  set c := mixedDerivAtOrigin P.poissonError
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨C₁ + 2 * C₂ + |c| * M * 4 ^ (-α), fun x hx ↦ ?_⟩
  have hpos : 0 < 1 + ‖x‖ := by positivity
  have hw : 0 < (1 + ‖x‖) ^ α := Real.rpow_pos_of_pos hpos α
  -- the vorticity of the profile decays
  have h0 : |P.vorticity x| ≤ C₁ * (1 + ‖x‖) ^ α := by
    have h := hC₁ 0 (by norm_num) x hx
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at h
  have hφ : ContDiffAt ℝ 2 P.numericalStream x :=
    (hP.numericalStream_regular.contDiffOn.contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx)).of_le (by norm_num)
  -- the Laplacian of `φ̄^N` decays with its second derivatives
  have h1 : |laplacianWithin P.numericalStream {y | 0 ≤ y 1} x| ≤ 2 * C₂ * (1 + ‖x‖) ^ α := by
    rw [laplacianWithin_eq_laplacian hφ (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1)
      (Boussinesq.upperHalfPlane_subset_closed hx)]
    have h := hC₂ 2 (by norm_num) x hx
    have e : (2 : ℝ) + α - ((2 : ℕ) : ℝ) = α := by push_cast; ring
    rw [e] at h
    calc |laplacian P.numericalStream x|
        ≤ 2 * ‖iteratedFDeriv ℝ 2 P.numericalStream x‖ := by simpa using hφ.abs_laplacian_le
      _ ≤ 2 * (C₂ * (1 + ‖x‖) ^ α) := by gcongr
      _ = 2 * C₂ * (1 + ‖x‖) ^ α := by ring
  -- the corrector term is bounded inside the ball of radius `3` and vanishes outside it
  have h2 : |c * laplacian poissonCorrector x| ≤ |c| * M * 4 ^ (-α) * (1 + ‖x‖) ^ α := by
    rw [abs_mul]
    by_cases hx3 : ‖x‖ ≤ 3
    · have h4 : (4 : ℝ) ^ α ≤ (1 + ‖x‖) ^ α :=
        Real.rpow_le_rpow_of_nonpos hpos (by linarith) hα.le
      have h44 : (4 : ℝ) ^ (-α) * 4 ^ α = 1 := by
        rw [Real.rpow_neg (by norm_num), inv_mul_cancel₀ (by positivity)]
      have hL : |laplacian poissonCorrector x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
      calc |c| * |laplacian poissonCorrector x| ≤ |c| * M :=
            mul_le_mul_of_nonneg_left hL (abs_nonneg c)
        _ = |c| * M * (4 ^ (-α) * 4 ^ α) := by rw [h44, mul_one]
        _ ≤ |c| * M * (4 ^ (-α) * (1 + ‖x‖) ^ α) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity))
              (mul_nonneg (abs_nonneg c) hM0)
        _ = |c| * M * 4 ^ (-α) * (1 + ‖x‖) ^ α := by ring
    · rw [laplacian_poissonCorrector_eq_zero (not_le.mp hx3), abs_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg c) hM0) (by positivity)) hw.le
  have hsplit : P.poissonErrorRemainder x = P.vorticity x +
      laplacianWithin P.numericalStream {y | 0 ≤ y 1} x - c * laplacian poissonCorrector x := rfl
  have e : (C₁ + 2 * C₂ + |c| * M * 4 ^ (-α)) * (1 + ‖x‖) ^ α =
      C₁ * (1 + ‖x‖) ^ α + 2 * C₂ * (1 + ‖x‖) ^ α + |c| * M * 4 ^ (-α) * (1 + ‖x‖) ^ α := by
    ring
  rw [hsplit, e, abs_le]
  have a0 := abs_le.mp h0
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2]

/-! ### The stream function of `ε̄₁` -/

/-- `φ̄^N = o(|x|²)` on the closed upper half-plane: its gradient grows like `|x|^{1 + ᾱ₁}`
with `1 + ᾱ₁ < 1`. -/
theorem numericalStream_isLittleO :
    P.numericalStream =o[cocompact (ℝ^2) ⊓ 𝓟 {x | 0 ≤ x 1}] fun x ↦ ‖x‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hP.numericalStream_decay
  set α := P.farFieldExponent with hα_def
  have hα : α < 0 := by linarith [hP.farFieldExponent_mem.2]
  refine isLittleO_sq_of_norm_fderiv_le
    (hP.numericalStream_regular.contDiffOn.of_le (by norm_num)) (fun x hx ↦ ?_) fun ε hε ↦ ?_
  · have hxb : x = horizontalBoundaryPoint (x 0) := by
      ext i; fin_cases i <;> simp [horizontalBoundaryPoint, hx]
    rw [hxb]
    exact hP.numericalStream_boundary _
  · obtain ⟨r, hr1, hr⟩ : ∃ r : ℝ, 1 ≤ r ∧ 2 * |C| * r ^ α ≤ ε := by
      have ht := (tendsto_rpow_neg_atTop (y := -α) (by linarith)).const_mul (2 * |C|)
      rw [mul_zero] at ht
      obtain ⟨r, hr⟩ := ((ht.eventually (ge_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
      exact ⟨r, hr.2, by simpa only [neg_neg] using hr.1⟩
    refine ⟨r, by linarith, fun x hx hrx ↦ ?_⟩
    have hx0 : 0 < ‖x‖ := by linarith
    have hpos : 0 < 1 + ‖x‖ := by positivity
    have h := hC 1 (by norm_num) x hx
    have e : (2 : ℝ) + α - ((1 : ℕ) : ℝ) = 1 + α := by push_cast; ring
    rw [norm_iteratedFDeriv_one, e, Real.rpow_add hpos, Real.rpow_one] at h
    have h2 : (1 + ‖x‖) ^ α ≤ r ^ α := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hα.le
    calc ‖fderiv ℝ P.numericalStream x‖ ≤ C * ((1 + ‖x‖) * (1 + ‖x‖) ^ α) := h
      _ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x‖) ^ α) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * ((2 * ‖x‖) * r ^ α) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h2 (by positivity) (by positivity))
            (abs_nonneg C)
      _ = 2 * |C| * r ^ α * ‖x‖ := by ring
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hr hx0.le

/-- `ψ̄ - φ̄^N + ε̄_xy(0) (x₁ x₂³/6) χ_ε̄` is the half-plane stream function of `ε̄₁`. The velocity
estimates and the strain identity use the stream of `ε̄₁` in this class. Proof: the Poisson
equation by linearity of the Laplacian, the boundary values and the oddness term by term, and the
growth `o(|x|²)` from `numericalStream_isLittleO` and the compact support of the corrector. -/
theorem isHalfPlaneStream_poissonErrorRemainder :
    IsHalfPlaneStream P.poissonErrorRemainder P.poissonErrorRemainderStream where
  contDiffOn := (hP.poissonErrorStream_contDiffOn.of_le (by norm_num)).add
    (contDiffOn_const.mul (contDiff_poissonCorrector.of_le (by simp)).contDiffOn)
  poisson x hx := by
    have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
    have hψ : ContDiffAt ℝ 2 P.streamFunction x :=
      (hP.streamFunction_regular.contDiffAt hH).of_le (by norm_num)
    have hφ : ContDiffAt ℝ 2 P.numericalStream x :=
      (hP.numericalStream_regular.contDiffOn.contDiffAt hH).of_le (by norm_num)
    have hQ : ContDiffAt ℝ 2 poissonCorrector x :=
      (contDiff_poissonCorrector.of_le (by simp)).contDiffAt
    have hcQ : ContDiffAt ℝ 2 (fun y ↦ mixedDerivAtOrigin P.poissonError * poissonCorrector y) x :=
      contDiffAt_const.mul hQ
    change -laplacian (fun y ↦ P.streamFunction y - P.numericalStream y +
      mixedDerivAtOrigin P.poissonError * poissonCorrector y) x = P.poissonErrorRemainder x
    rw [laplacian_add _ _ x (hψ.sub hφ) hcQ, laplacian_sub _ _ x hψ hφ, laplacian_const_smul]
    have hω := hP.stream.poisson x hx
    have hW := laplacianWithin_eq_laplacian hφ (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1)
      (Boussinesq.upperHalfPlane_subset_closed hx)
    simp only [FrozenProfile.poissonErrorRemainder, FrozenProfile.poissonError,
      FrozenProfile.poissonErrorMixed, hW, ← hω]
    ring
  boundary x₁ := by
    simp only [FrozenProfile.poissonErrorRemainderStream, FrozenProfile.poissonErrorStream,
      hP.stream.boundary, hP.numericalStream_boundary, poissonCorrector_boundary, sub_self,
      mul_zero, add_zero]
  odd x hx := by
    simp only [FrozenProfile.poissonErrorRemainderStream, FrozenProfile.poissonErrorStream,
      hP.stream.odd x hx, hP.numericalStream_odd x hx, poissonCorrector_coordinateReflection]
    ring
  growth := by
    have hQ : (fun y ↦ mixedDerivAtOrigin P.poissonError * poissonCorrector y) =o[cocompact (ℝ^2) ⊓
        𝓟 {x | 0 ≤ x 1}] fun x ↦ ‖x‖ ^ 2 := by
      have h := hasCompactSupport_iff_eventuallyEq.mp hasCompactSupport_poissonCorrector
      rw [coclosedCompact_eq_cocompact] at h
      refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [h.filter_mono inf_le_left] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy, mul_zero]
    exact (hP.stream.growth.sub hP.numericalStream_isLittleO).add hQ

/-- The corrected frozen Poisson error is a decaying vorticity, since its profile exponent
is negative. This gives access to the Green representation even without finite energy. -/
theorem isDecayingVorticity_poissonErrorRemainder :
    IsDecayingVorticity P.poissonErrorRemainder := by
  obtain ⟨C, hC⟩ := hP.abs_poissonErrorRemainder_le
  exact isDecayingVorticity_of_decay hP.contDiffOn_poissonErrorRemainder
    hP.isTangentiallyOdd_poissonErrorRemainder (C := C) (β := -P.farFieldExponent)
    (by linarith [hP.farFieldExponent_mem.2]) fun x hx ↦ by simpa using hC x hx

/-- **The strain of the Poisson-error stream** is the functional `c_ω(ε̄₁)` of Part I (5.67): the
hypothesis `hε` of `modifiedSystem_eq`. Proof: `ε̄₁` is a decaying vorticity
(`abs_poissonErrorRemainder_le`, with its regularity and oddness), and for such a vorticity the
strain of the half-plane stream is `c_ω` (`IsHalfPlaneStream.streamStrain_eq_of_decay`). -/
theorem streamStrain_poissonErrorRemainderStream :
    streamStrain P.poissonErrorRemainderStream = strainAtOrigin P.poissonErrorRemainder :=
  hP.isHalfPlaneStream_poissonErrorRemainder.streamStrain_eq_of_decay
    hP.isDecayingVorticity_poissonErrorRemainder

end FrozenProfile.Spec

end Boussinesq.BoundaryBlowup
