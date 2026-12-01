/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.Incompressible.DistributionalDivergence
public import PDE.Fluid.Incompressible.DivergenceLimits
public import PDE.Fluid.Incompressible.RemovableDivergence
public import PDE.Fluid.NavierStokes.Stationary.DilationDrift
public import PDE.Fluid.NavierStokes.Nonuniqueness.UnstableProfile
public import PDE.Fluid.NavierStokes.Stationary.FarFieldDecay
public import PDE.Analysis.Calculus.SymbolDecay.Global
public import PDE.Elliptic.Classical.Poisson.MeanZeroSource
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import PDE.Analysis.Calculus.Divergence
import PDE.Analysis.Calculus.Divergence.Locality
import PDE.Analysis.Calculus.Gradient
import PDE.FDeriv.Calculus

/-!
# The far field `U_far` of Hou, Wang and Yang

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.1, p. 10: the
truncation `χ̃`, (2.1), (2.2), (2.3), (2.5), and the sentence "the far-field asymptotics of
`U_far` give `U_far ∈ L⁴(ℝ³) ∩ W^{∞,∞}(ℝ³)` and `∇U_far ∈ H^∞(ℝ³)`".

## Motivation

The approximate profile `Ū` is singular at the origin and decays only like `|ξ|⁻¹`, so it is not
in `L²`. Which smooth divergence-free field carries its far field, so that what is left of the
exact profile is a finite-energy field? The paper's answer is `U_far = Π(χ̃ Ū)`.

## The idea

Cut `Ū` off near the origin with `χ̃` (zero for `|ξ| ≤ 1`, one for `|ξ| ≥ 2`). The field `χ̃ Ū`
is smooth, and its divergence `Ū · ∇χ̃` is a smooth function supported in the shell
`1 ≤ |ξ| ≤ 2`. Its integral is zero, because `Ū` is divergence free across the origin. Solve
`ΔP_c = Ū · ∇χ̃` with the Newtonian potential and subtract the gradient:
`U_far = χ̃ Ū - ∇P_c` is smooth and divergence free. Since the source has mean zero, `∇ʲP_c`
is `O(|ξ|^{-j-2})`, so `U_far` has the far field of `Ū` up to `O(|ξ|⁻³)` with all derivatives,
which is (2.5). Everything else on p. 10 about `U_far` is a count of exponents: a smooth field
whose `k`th derivative is `O(|ξ|^{-1-k})` is in `L⁴` and `L⁶`, has bounded derivatives, and its
derivatives of positive order are in `L²`.

## Main results

Each statement is for every `Ū` with the hypotheses named, which are clauses of Assumption 1.

* `farCutoff`, `cutoffSource`, `farPotential`, `farField`: `χ̃`, `Ū · ∇χ̃`, `P_c`, `U_far`.
* `integral_cutoffSource` (scope: all distributionally divergence-free `Ū`): the source has
  mean zero.
* `laplacian_farPotential` (all `Ū` smooth off the origin): (2.3), `ΔP_c = Ū · ∇χ̃`.
* `hasSymbolDecay_farPotential`: `∇ʲP_c = O(|ξ|^{-j-2})`.
* `contDiff_farField`, `divergence_farField`: (2.2), `U_far` is smooth and divergence free.
* `hasSymbolDecay_farField_sub`: (2.5), `∇ʲ(U_far - |ξ|⁻¹A) = O(|ξ|^{-j-3})`.
* `hasSymbolDecay_stationaryVelocityOperator_farField`: the stationary operator of `U_far` is
  `O(|ξ|⁻³)` with all derivatives.
* `farField_integrability`, `memLp_four_iteratedFDeriv_farField`,
  `exists_bound_iteratedFDeriv_farField`, `tendsto_iteratedFDeriv_farField`: `U_far ∈ L⁴ ∩ L⁶`,
  `∇U_far ∈ L³`, `DᵏU_far ∈ L²` for `k ≥ 1`, all derivatives bounded, in `L⁴` and tending to
  zero.

## Readings

* (2.1) prints `U_far = Π(χ̃ Ū)`. The field `χ̃ Ū` is not in `L²`, and the Leray projection of
  the library is the `L²` projection. We take (2.2) and (2.3) as the definition, which is how
  the paper computes with `U_far`.
* `P_c` is the solution of (2.3) given by the Newtonian potential, `P_c = -Φ ⋆ (Ū · ∇χ̃)` with
  `-ΔΦ = δ₀`. The paper says "we can invert the Laplacian in 3D".

## Relations

The potential uses `PoissonEquation.hasSymbolDecay_fundamentalSolutionConvolution`, the decay
of the stationary operator uses `NavierStokes.hasSymbolDecay_stationaryVelocityOperator`, and
the integrability uses `PDE.Analysis.HasSymbolDecay.memLp_iteratedFDeriv`. Level 8 has a
different field in the same role, `CandidateCoefficients.referenceField`, which is built for the
candidate only and needs no Poisson equation. `NavierStokes.Nonuniqueness.Exact.nearField` and
the forcing `F` of (2.7) are built on `farField`.

## What stays open

The identification of `U_far` with a Leray projection in `L⁴`, which would be a form of (2.1),
is not proved here.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set PotentialTheory PoissonEquation TopologicalSpace
open IncompressibleFlow (DistributionallyDivergenceFree)
open PDE.Analysis (HasSymbolDecay)
open scoped ContDiff Topology Distributions Gradient

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable {Ubar A : ℝ^3 → ℝ^3}

/-! ### The truncation -/

/-- The truncation `χ̃` of Section 2.1 (p. 10): zero for `|ξ| ≤ 1` and one for `|ξ| ≥ 2`. It is
`1 - unitCutoff`. -/
def farCutoff (ξ : ℝ^3) : ℝ :=
  1 - unitCutoff ξ

/-- The truncation is smooth. -/
theorem contDiff_farCutoff : ContDiff ℝ ∞ farCutoff :=
  contDiff_const.sub contDiff_unitCutoff

/-- "`χ̃(ξ) = 0`, `|ξ| ⩽ 1`". -/
theorem farCutoff_of_norm_le_one {ξ : ℝ^3} (h : ‖ξ‖ ≤ 1) : farCutoff ξ = 0 := by
  rw [farCutoff, unitCutoff_of_norm_le_one h, sub_self]

/-- "`χ̃(ξ) = 1`, `|ξ| ⩾ 2`". -/
theorem farCutoff_of_two_le_norm {ξ : ℝ^3} (h : 2 ≤ ‖ξ‖) : farCutoff ξ = 1 := by
  rw [farCutoff, unitCutoff_of_two_le_norm h, sub_zero]

/-- The derivative of the truncation vanishes inside the unit ball. -/
theorem fderiv_farCutoff_of_norm_lt_one {ξ : ℝ^3} (h : ‖ξ‖ < 1) : fderiv ℝ farCutoff ξ = 0 := by
  have hev : farCutoff =ᶠ[𝓝 ξ] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
    exact farCutoff_of_norm_le_one hy.le
  rw [hev.fderiv_eq, fderiv_fun_const, Pi.zero_apply]

/-- The derivative of the truncation vanishes outside the ball of radius two. -/
theorem fderiv_farCutoff_of_two_lt_norm {ξ : ℝ^3} (h : 2 < ‖ξ‖) : fderiv ℝ farCutoff ξ = 0 := by
  have hev : farCutoff =ᶠ[𝓝 ξ] fun _ ↦ 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
    exact farCutoff_of_two_le_norm hy.le
  rw [hev.fderiv_eq, fderiv_fun_const, Pi.zero_apply]

/-! ### The source and the potential of (2.3) -/

/-- The source `Ū · ∇χ̃ = div(χ̃ Ū)` of the Poisson equation (2.3). -/
def cutoffSource (Ubar : ℝ^3 → ℝ^3) (ξ : ℝ^3) : ℝ :=
  fderiv ℝ farCutoff ξ (Ubar ξ)

/-- The source vanishes inside the unit ball. -/
theorem cutoffSource_of_norm_lt_one (Ubar : ℝ^3 → ℝ^3) {ξ : ℝ^3} (h : ‖ξ‖ < 1) :
    cutoffSource Ubar ξ = 0 := by
  rw [cutoffSource, fderiv_farCutoff_of_norm_lt_one h, zero_apply]

/-- The source vanishes outside the ball of radius two. -/
theorem cutoffSource_of_two_lt_norm (Ubar : ℝ^3 → ℝ^3) {ξ : ℝ^3} (h : 2 < ‖ξ‖) :
    cutoffSource Ubar ξ = 0 := by
  rw [cutoffSource, fderiv_farCutoff_of_two_lt_norm h, zero_apply]

/-- "The source term is of compact support" (p. 10). -/
theorem hasCompactSupport_cutoffSource (Ubar : ℝ^3 → ℝ^3) :
    HasCompactSupport (cutoffSource Ubar) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^3) 2) fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact cutoffSource_of_two_lt_norm Ubar hx

/-- The source is smooth when `Ū` is smooth away from the origin: near the origin it
vanishes. -/
theorem contDiff_cutoffSource (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ) :
    ContDiff ℝ ∞ (cutoffSource Ubar) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : ‖x‖ < 1
  · have hev : cutoffSource Ubar =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact cutoffSource_of_norm_lt_one Ubar hy
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := by
      rintro rfl
      norm_num at hx
    exact (contDiff_farCutoff.fderiv_right (m := ∞) (by simp)).contDiffAt.clm_apply
      (hU.contDiffAt (isOpen_compl_singleton.mem_nhds hx0))

/-- "The source term is [...] mean-zero" (p. 10): `∫ Ū · ∇χ̃ = 0`, because `Ū` is divergence
free in the sense of distributions and `1 - χ̃` is a test function. -/
theorem integral_cutoffSource (hdiv : DistributionallyDivergenceFree Ubar) :
    ∫ ξ, cutoffSource Ubar ξ = 0 := by
  have hc : HasCompactSupport (unitCutoff (n := 3)) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^3) 2) fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact unitCutoff_of_two_le_norm hx.le
  have h := hdiv.weakDivergencePairing_eq_zero unitCutoff contDiff_unitCutoff hc
  have hEq : cutoffSource Ubar =
      fun ξ ↦ -IncompressibleFlow.weakDivergencePairingDensity Ubar unitCutoff ξ := by
    funext ξ
    have hd : DifferentiableAt ℝ (unitCutoff (n := 3)) ξ :=
      contDiff_unitCutoff.differentiable (by simp) ξ
    have hf : fderiv ℝ farCutoff ξ = -fderiv ℝ unitCutoff ξ := by
      unfold farCutoff
      rw [fderiv_const_sub]
    simp [cutoffSource, hf, IncompressibleFlow.weakDivergencePairingDensity]
  rw [hEq, integral_neg]
  exact neg_eq_zero.mpr h

/-- The source of (2.3) as a compactly supported datum of the Poisson equation. -/
def cutoffSourceDatum (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ) : 𝓓^{2}((⊤ : Opens (ℝ^3)), ℝ) where
  toFun := cutoffSource Ubar
  contDiff' := (contDiff_cutoffSource hU).of_le (by simp)
  hasCompactSupport' := hasCompactSupport_cutoffSource Ubar
  tsupport_subset' := Set.subset_univ _

/-- The potential `P_c` of (2.3), `ΔP_c = Ū · ∇χ̃`: minus the Newtonian potential of the
source. -/
def farPotential (Ubar : ℝ^3 → ℝ^3) (ξ : ℝ^3) : ℝ :=
  -convolution (fundamentalSolution 3) (cutoffSource Ubar) (ContinuousLinearMap.mul ℝ ℝ)
    volume ξ

/-- `P_c` is minus the Newtonian potential of the source datum. -/
theorem farPotential_eq (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ) :
    farPotential Ubar = -fundamentalSolutionConvolution 3 (cutoffSourceDatum hU) :=
  rfl

/-- "The function `P_c` is smooth" (p. 10). -/
theorem contDiff_farPotential (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ) :
    ContDiff ℝ ∞ (farPotential Ubar) := by
  rw [farPotential_eq hU]
  exact (contDiff_fundamentalSolutionConvolution 3 (cutoffSourceDatum hU)
    (contDiff_cutoffSource hU)).neg

/-- **Equation (2.3)** (p. 10): `ΔP_c = div(χ̃ Ū) = Ū · ∇χ̃`. -/
theorem laplacian_farPotential (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ) (ξ : ℝ^3) :
    PDE.laplacian (farPotential Ubar) ξ = cutoffSource Ubar ξ := by
  rw [farPotential_eq hU, PDE.laplacian_neg]
  exact negative_laplacian_fundamentalSolutionConvolution (by norm_num) (cutoffSourceDatum hU) ξ

/-- "`∇ʲP_c` decays sufficiently fast as `O(|ξ|^{-j-2})`" (p. 10): `P_c` has symbol decay of
order `-2`. This is where the mean zero of the source is used. -/
theorem hasSymbolDecay_farPotential (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ)
    (hdiv : DistributionallyDivergenceFree Ubar) : HasSymbolDecay (-2) (farPotential Ubar) := by
  rw [farPotential_eq hU]
  exact ((hasSymbolDecay_fundamentalSolutionConvolution (n := 3) (by norm_num)
    (cutoffSourceDatum hU) (contDiff_cutoffSource hU) (integral_cutoffSource hdiv)).mono
      (by norm_num)).neg

/-! ### The far field -/

/-- **The far field `U_far` of (2.1) and (2.2)** (p. 10): `U_far = χ̃ Ū - ∇P_c`. -/
def farField (Ubar : ℝ^3 → ℝ^3) (ξ : ℝ^3) : ℝ^3 :=
  farCutoff ξ • Ubar ξ - ∇ (farPotential Ubar) ξ

/-- The truncated profile `χ̃ Ū` is smooth when `Ū` is smooth away from the origin. -/
theorem contDiff_farCutoff_smul (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ) :
    ContDiff ℝ ∞ (fun ξ ↦ farCutoff ξ • Ubar ξ) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : ‖x‖ < 1
  · have hev : (fun ξ ↦ farCutoff ξ • Ubar ξ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      rw [farCutoff_of_norm_le_one hy.le, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := by
      rintro rfl
      norm_num at hx
    exact contDiff_farCutoff.contDiffAt.smul
      (hU.contDiffAt (isOpen_compl_singleton.mem_nhds hx0))

/-- "`U_far ∈ C^∞`" (p. 10). -/
theorem contDiff_farField (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ) : ContDiff ℝ ∞ (farField Ubar) :=
  (contDiff_farCutoff_smul hU).sub
    (PDE.Analysis.contDiff_top_gradient (contDiff_farPotential hU))

/-- **Equation (2.2)** (p. 10): `div U_far = 0` at every point. Away from the origin
`div(χ̃ Ū) = Ū · ∇χ̃` because `div Ū = 0` there, and `div ∇P_c = ΔP_c` is the same function by
(2.3). Near the origin both terms vanish. -/
theorem divergence_farField (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ)
    (hdiv : DistributionallyDivergenceFree Ubar) (ξ : ℝ^3) :
    PDE.divergence (farField Ubar) ξ = 0 := by
  have hP := contDiff_farPotential hU
  have hcut := contDiff_farCutoff_smul hU
  have hsub : PDE.divergence (farField Ubar) ξ =
      PDE.divergence (fun ξ ↦ farCutoff ξ • Ubar ξ) ξ - PDE.divergence (∇ (farPotential Ubar)) ξ :=
    PDE.divergence_sub
      (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp ξ
        (hcut.differentiable (by simp) ξ))
      (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp ξ
        ((PDE.Analysis.contDiff_top_gradient hP).differentiable (by simp) ξ))
  rw [hsub, ← PDE.laplacian_eq_divergence_gradient, laplacian_farPotential hU, sub_eq_zero]
  by_cases hξ : ‖ξ‖ < 1
  · rw [cutoffSource_of_norm_lt_one Ubar hξ]
    apply Filter.EventuallyEq.divergence_eq_zero
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hξ] with y hy
    rw [farCutoff_of_norm_le_one hy.le, zero_smul]
    rfl
  · have hξ0 : ξ ≠ 0 := by
      rintro rfl
      norm_num at hξ
    have hUd : DifferentiableAt ℝ Ubar ξ :=
      (hU.contDiffAt (isOpen_compl_singleton.mem_nhds hξ0)).differentiableAt (by simp)
    rw [PDE.Analysis.divergence_smul (contDiff_farCutoff.differentiable (by simp) ξ) hUd,
      hdiv.divergence_eq_zero_of_contDiffOn isOpen_compl_singleton (hU.of_le (by simp)) hξ0,
      mul_zero, add_zero]
    rfl

/-- **Equation (2.5)** (p. 10): `∇ʲU_far(ξ) = ∇ʲ(|ξ|⁻¹A(ξ/|ξ|)) + O(|ξ|^{-j-3})` for every `j`,
that is, `U_far - |ξ|⁻¹A` has symbol decay of order `-3`. Outside the ball of radius two
`χ̃ Ū = Ū`, for which this is (1.14) and (1.15), and `∇P_c` is of order `-3`. -/
theorem hasSymbolDecay_farField_sub (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ)
    (hdiv : DistributionallyDivergenceFree Ubar)
    (hfar : HasSymbolDecay (-3) fun ξ ↦ Ubar ξ - ‖ξ‖⁻¹ • A ξ) :
    HasSymbolDecay (-3) fun ξ ↦ farField Ubar ξ - ‖ξ‖⁻¹ • A ξ := by
  have hlead : ContDiffOn ℝ ∞ (fun ξ : ℝ^3 ↦ ‖ξ‖⁻¹ • A ξ) {0}ᶜ :=
    (hU.sub hfar.contDiffOn).congr fun ξ _ ↦ by simp
  have h₁ : HasSymbolDecay (-3) fun ξ ↦ farCutoff ξ • Ubar ξ - ‖ξ‖⁻¹ • A ξ :=
    hfar.of_eqOn_far (R := 2) ((contDiff_farCutoff.contDiffOn.smul hU).sub hlead) fun x hx ↦ by
      rw [farCutoff_of_two_le_norm hx.le, one_smul]
  have h₂ : HasSymbolDecay (-3) (∇ (farPotential Ubar)) :=
    (hasSymbolDecay_farPotential hU hdiv).gradient
  exact (h₁.sub h₂).congr fun ξ _ ↦ by
    simp only [farField]
    abel

/-- The angular datum `A`, homogeneous of degree zero and smooth away from the origin, has
symbol decay of order zero. -/
theorem hasSymbolDecay_angularDatum (hA : ∀ x (c : ℝ), 0 < c → A (c • x) = A x)
    (hAs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ A x) : HasSymbolDecay 0 A :=
  PDE.Analysis.hasSymbolDecay_of_homogeneous (fun x hx ↦ (hAs x hx).contDiffWithinAt)
    fun x c hc ↦ by rw [hA x c hc, zpow_zero, one_smul]

/-- The far field has symbol decay of order `-1`: its `k`th derivative is `O(|ξ|^{-1-k})`. -/
theorem hasSymbolDecay_farField (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ)
    (hdiv : DistributionallyDivergenceFree Ubar)
    (hA : ∀ x (c : ℝ), 0 < c → A (c • x) = A x) (hAs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ A x)
    (hfar : HasSymbolDecay (-3) fun ξ ↦ Ubar ξ - ‖ξ‖⁻¹ • A ξ) :
    HasSymbolDecay (-1) (farField Ubar) := by
  have hlead : HasSymbolDecay (-1) (fun ξ : ℝ^3 ↦ ‖ξ‖⁻¹ • A ξ) :=
    (PDE.Analysis.hasSymbolDecay_inv_norm.smul (hasSymbolDecay_angularDatum hA hAs)).mono
      (by norm_num)
  exact (hlead.add ((hasSymbolDecay_farField_sub hU hdiv hfar).mono (by norm_num))).congr
    fun ξ _ ↦ by simp

/-- The stationary operator of the far field has symbol decay of order `-3`: the operator
`½ + ½ ξ·∇` annihilates the leading term `|ξ|⁻¹A`, which is homogeneous of degree `-1`. -/
theorem hasSymbolDecay_stationaryVelocityOperator_farField (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ)
    (hdiv : DistributionallyDivergenceFree Ubar)
    (hA : ∀ x (c : ℝ), 0 < c → A (c • x) = A x) (hAs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ A x)
    (hfar : HasSymbolDecay (-3) fun ξ ↦ Ubar ξ - ‖ξ‖⁻¹ • A ξ) :
    HasSymbolDecay (-3) (stationaryVelocityOperator (farField Ubar)) :=
  hasSymbolDecay_stationaryVelocityOperator hA (hasSymbolDecay_angularDatum hA hAs)
    (hasSymbolDecay_farField_sub hU hdiv hfar)

/-! ### Integrability and bounds of the far field -/

section Integrability

variable (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ) (hdiv : DistributionallyDivergenceFree Ubar)
  (hA : ∀ x (c : ℝ), 0 < c → A (c • x) = A x) (hAs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ A x)
  (hfar : HasSymbolDecay (-3) fun ξ ↦ Ubar ξ - ‖ξ‖⁻¹ • A ξ)
include hU hdiv hA hAs hfar

/-- "`U_far ∈ W^{∞,∞}(ℝ³)`" (p. 10): every derivative of the far field is bounded. -/
theorem exists_bound_iteratedFDeriv_farField (k : ℕ) :
    ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k (farField Ubar) ξ‖ ≤ C :=
  (hasSymbolDecay_farField hU hdiv hA hAs hfar).exists_bound_iteratedFDeriv
    (contDiff_farField hU) (by omega)

/-- Every derivative of the far field tends to zero at infinity. -/
theorem tendsto_iteratedFDeriv_farField (k : ℕ) :
    Tendsto (iteratedFDeriv ℝ k (farField Ubar)) (cocompact (ℝ^3)) (𝓝 0) :=
  (hasSymbolDecay_farField hU hdiv hA hAs hfar).tendsto_iteratedFDeriv_cocompact
    (contDiff_farField hU) (by omega)

/-- Every derivative of the far field lies in `L⁴`; for `k = 0` this is "`U_far ∈ L⁴(ℝ³)`"
(p. 10). -/
theorem memLp_four_iteratedFDeriv_farField (k : ℕ) :
    MemLp (iteratedFDeriv ℝ k (farField Ubar)) 4 volume :=
  (hasSymbolDecay_farField hU hdiv hA hAs hfar).memLp_iteratedFDeriv (contDiff_farField hU) k (by
    simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

/-- The far field lies in `L⁶`, its derivative in `L³`, its derivatives of positive order in
`L²` ("`∇U_far ∈ H^∞(ℝ³)`", p. 10), every derivative of its stationary operator in `L²`, and
the field in `L⁴`. These are the hypotheses on the background field in the regularity of the
exact profile. -/
theorem farField_integrability :
    MemLp (farField Ubar) 6 volume ∧ MemLp (fderiv ℝ (farField Ubar)) 3 volume ∧
      (∀ k, 1 ≤ k → MemLp (iteratedFDeriv ℝ k (farField Ubar)) 2 volume) ∧
      (∀ k, MemLp (iteratedFDeriv ℝ k (stationaryVelocityOperator (farField Ubar))) 2
        volume) ∧
      MemLp (farField Ubar) 4 volume := by
  have hW := hasSymbolDecay_farField hU hdiv hA hAs hfar
  have hWc := contDiff_farField hU
  have hdim : (Module.finrank ℝ (ℝ^3) : ℝ) = 3 := by simp
  refine ⟨hW.memLp hWc (by rw [hdim]; norm_num),
    hW.fderiv.memLp (hWc.fderiv_right (by simp)) (by rw [hdim]; norm_num),
    fun k hk ↦ hW.memLp_iteratedFDeriv hWc k ?_,
    fun k ↦ (hasSymbolDecay_stationaryVelocityOperator_farField hU hdiv hA hAs hfar
      ).memLp_iteratedFDeriv (contDiff_stationaryVelocityOperator hWc) k ?_,
    hW.memLp hWc (by rw [hdim]; norm_num)⟩
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [hdim]
    simp only [ENNReal.toReal_ofNat]
    push_cast
    linarith
  · rw [hdim]
    simp only [ENNReal.toReal_ofNat]
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- **The constraint (1.8)** (p. 3) for the angular datum of a profile with the clauses of
Assumption 1: `div(|x|⁻¹ A(x/|x|)) = 0` in the sense of distributions. The far field `U_far` is
smooth and divergence-free, is bounded by `C/|ξ|`, and differs from `|ξ|⁻¹ A` by `O(|ξ|⁻³)`. So
the datum is the limit, dominated by `C/|x|`, of the dilations `R U_far(R x)` as `R → ∞`, and
these are divergence-free. -/
theorem distributionallyDivergenceFree_datum :
    DistributionallyDivergenceFree fun x ↦ ‖x‖⁻¹ • A x := by
  have hW : ContDiff ℝ ∞ (farField Ubar) := contDiff_farField hU
  have hWdiv := divergence_farField hU hdiv
  obtain ⟨C, hC0, hC⟩ := (hasSymbolDecay_farField hU hdiv hA hAs hfar).exists_bound_one_add_norm
    hW (k := 0) (by norm_num)
  have hCb : ∀ y, ‖farField Ubar y‖ ≤ C / (1 + ‖y‖) := fun y ↦ by simpa using hC y
  obtain ⟨C3, -, hC3⟩ := (hasSymbolDecay_farField_sub (A := A) hU hdiv hfar).exists_bound_nonneg
  obtain ⟨R, hRpos, hRtop⟩ : ∃ R : ℕ → ℝ, (∀ k, 0 < R k) ∧ Tendsto R atTop atTop :=
    ⟨fun k ↦ (k : ℝ) + 1, fun k ↦ by positivity,
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))⟩
  -- The dilations are divergence-free.
  have hc (k : ℕ) : Continuous fun x : ℝ^3 ↦ R k • farField Ubar (R k • x) :=
    (hW.continuous.comp (continuous_const_smul (R k))).const_smul (R k)
  have hv (k : ℕ) : DistributionallyDivergenceFree fun x ↦ R k • farField Ubar (R k • x) := by
    refine IncompressibleFlow.distributionallyDivergenceFree_of_continuous_off_countable (n := 2)
      (s := ∅) (hc k) Set.countable_empty (fun x _ ↦ ?_) (fun x _ ↦ ?_)
    · exact (((hW.differentiable (by simp)).comp (differentiable_id.const_smul (R k))) x).const_smul
        (R k)
    · rw [PDE.divergence_const_smul, NavierStokes.Stationary.divergence_comp_smul hW hWdiv,
        mul_zero]
  have hg : LocallyIntegrable (fun x : ℝ^3 ↦ C * ‖x‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := C) (α := 1) (by simp) (by simp) ?_
      (by fun_prop)
    filter_upwards with x
    rw [Real.rpow_neg_one, Real.norm_of_nonneg (by positivity)]
  -- They are bounded by `C/|x|`.
  have hvb (k : ℕ) : ∀ᵐ x : ℝ^3, ‖R k • farField Ubar (R k • x)‖ ≤ C * ‖x‖⁻¹ := by
    filter_upwards [(volume : Measure (ℝ^3)).ae_ne 0] with x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hRne := (hRpos k).ne'
    have hxne := hx0.ne'
    have hn : ‖R k • x‖ = R k * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (hRpos k).le]
    rw [norm_smul, Real.norm_of_nonneg (hRpos k).le]
    calc R k * ‖farField Ubar (R k • x)‖ ≤ R k * (C / (1 + ‖R k • x‖)) :=
          mul_le_mul_of_nonneg_left (hCb _) (hRpos k).le
      _ ≤ R k * (C / (R k * ‖x‖)) := by
          refine mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hC0 (mul_pos (hRpos k) hx0) ?_) (hRpos k).le
          rw [hn]
          linarith
      _ = C * ‖x‖⁻¹ := by
          field_simp
  -- They converge to the datum away from the origin.
  have hlim : ∀ᵐ x : ℝ^3, Tendsto (fun k ↦ R k • farField Ubar (R k • x)) atTop
      (𝓝 (‖x‖⁻¹ • A x)) := by
    filter_upwards [(volume : Measure (ℝ^3)).ae_ne 0] with x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hxne := hx0.ne'
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ᶠ k in atTop, ‖R k • farField Ubar (R k • x) - ‖x‖⁻¹ • A x‖ ≤
        C3 0 * ‖x‖⁻¹ ^ 3 * (R k)⁻¹ ^ 2 := by
      filter_upwards [hRtop.eventually_ge_atTop ‖x‖⁻¹] with k hk
      have hR := hRpos k
      have hRne := hR.ne'
      have hn : ‖R k • x‖ = R k * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
      have h1 : 1 ≤ ‖R k • x‖ := by
        rw [hn]
        calc 1 = ‖x‖⁻¹ * ‖x‖ := (inv_mul_cancel₀ hxne).symm
          _ ≤ R k * ‖x‖ := mul_le_mul_of_nonneg_right hk hx0.le
      have h := hC3 0 (R k • x) h1
      simp only [norm_iteratedFDeriv_zero] at h
      rw [Nat.cast_zero, sub_zero, hA x _ hR, hn] at h
      have e : R k • farField Ubar (R k • x) - ‖x‖⁻¹ • A x =
          R k • (farField Ubar (R k • x) - (R k * ‖x‖)⁻¹ • A x) := by
        rw [smul_sub, smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hRne, one_mul]
      rw [e, norm_smul, Real.norm_of_nonneg hR.le]
      calc R k * ‖farField Ubar (R k • x) - (R k * ‖x‖)⁻¹ • A x‖
          ≤ R k * (C3 0 * (R k * ‖x‖) ^ (-3 : ℤ)) := mul_le_mul_of_nonneg_left h hR.le
        _ = C3 0 * ‖x‖⁻¹ ^ 3 * (R k)⁻¹ ^ 2 := by
            rw [zpow_neg, zpow_ofNat]
            field_simp
    have hzero : Tendsto (fun k ↦ C3 0 * ‖x‖⁻¹ ^ 3 * (R k)⁻¹ ^ 2) atTop (𝓝 0) := by
      have h : Tendsto (fun k ↦ (R k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hRtop
      have h2 := (h.pow 2).const_mul (C3 0 * ‖x‖⁻¹ ^ 3)
      rwa [zero_pow two_ne_zero, mul_zero] at h2
    exact squeeze_zero' (.of_forall fun k ↦ norm_nonneg _) hbound hzero
  exact DistributionallyDivergenceFree.of_tendsto_of_norm_le hv
    (fun k ↦ (hc k).aestronglyMeasurable) hg hvb hlim

end Integrability

end NavierStokes.Nonuniqueness.Exact
