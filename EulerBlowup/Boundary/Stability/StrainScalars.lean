/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.JetScalars
public import EulerBlowup.Boundary.Stability.EnergyRegularity
public import EulerBlowup.Boundary.Stability.RemainderTendency
public import EulerBlowup.Boundary.Stability.GradientBound
public import BoussinesqBlowup.Boundary.Stability.StrainComponents
import PDE.Analysis.Calculus.ParametricIntegral.RightDerivative
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The strain scalars of the Euler inner estimate along their evolution

## Motivation

Six components of the energy `E_{4,m}` are numbers, not functions: four strain functionals and
two jets at the origin. The energy estimate needs an equation in time for each of them. Do the
strain functionals have right time derivatives along the Euler solution, also at the stopping
times of the modes, and which integrals are they? (step 4 of the Euler outline, the scalars of
Part I (5.68), (5.74)-(5.80); question `bb-steps`)

## The idea

The first four scalars of `E_{4,m}` (Part I (5.80)) are the strain functionals
`c_ω(ω₁ χ_ode)`, `c_ω(η₁ χ_ode)`, `c_ω(ω)` and `c_ω(η₁)`, pairings `-(4/π) ⟨g, q f_*⟩` of the
components of `W₁` (and of the vorticity of the full perturbation `W`) with the strain kernel
and the weights `q = χ_ode, 1`. Along a supported history of the rescaled Euler system they
have right time derivatives at every time of `(0, T₀)`, the stopping times of the modes
included:

* the pairings of `W₁` are differentiated from the right under the integral sign. The right
  time derivative of `W₁ = W - Ŵ₂` is `∂ₜW - ∂ₜ⁺Ŵ₂` (`SplitHistory.remainderDeriv`); the time
  derivative of the solution is its tendency written with the particle field, a smooth family
  of order two whose slices vanish on the axis `x₁ = 0` (the components `ω`, `θ_x` vanish there
  at all times), so it is `O(x₁)` on the quadrant uniformly on compact time intervals; the
  right derivative of `Ŵ₂` is a combination of the separated fields with bounded coefficients,
  and the combination vanishes on the axis because `Ŵ₂ω`, `Ŵ₂η` do. Beyond the supports of the
  solution and of the modes nothing changes in time. Hence `C |y|⁻¹ 1_{|y| < R}` dominates;
* the strain `c_ω(ω) = c_ω(ω₁) + c_ω(ω̂₂)` adds the strain response
  `∑_m (b_m(t) k_m(0) + ∫₀ᵗ b_m(s) k'_m(t - s) ds + 1_{T_m ≤ t} b_m(t - T_m) J_m)` of the modes
  with the coefficients `b_m` of the Euler split (`SplitHistory.finiteRankStrainDeriv`).

With the jet equations of `JetScalars.lean`, this gives the evolution of the six scalars
(`SplitHistory.IsBootstrapHistory.hasScalarEvolution`), with the right derivatives
`SplitHistory.scalarTendency` at the times of `(0, T₀)`; at `t = 0` and `t = T₀`, where no
derivative is used, `scalarTendency` is `-d_k s_k`, so that the forcing `G_k + d_k s_k` of the
component estimate vanishes there.

## Main results

* `SplitHistory.remainderDeriv` (definition): `∂ₜ⁺W₁ = ∂ₜW - ∂ₜ⁺Ŵ₂`;
  `SplitHistory.IsSupportedHistory.hasDerivWithinAt_remainderDeriv`: it is the right time
  derivative of `W₁` at every time of `(0, T₀)` and every point of the open upper half-plane
  (all supported histories).
* `SplitHistory.finiteRankStrainDeriv` (definition): the strain response of the modes;
  `SplitHistory.scalarTendency` (definition): the right derivatives of the six scalars.
* `SplitHistory.IsSupportedHistory.exists_abs_remainderDeriv_le`: the `O(x₁)` majorant on
  compact time intervals of `(0, T₀)`, with vanishing beyond a radius; it follows from
  `SplitHistory.IsSupportedHistory.exists_abs_perturbationTendency_le` and
  `SplitHistory.IsSupportedHistory.exists_abs_finiteRankTendency_le`.
* `SplitHistory.IsSupportedHistory.exists_abs_remainder_le`: `|W₁ⱼ(t)| ≤ K x₁` for `j = ω, η`
  on a disc; `SplitHistory.IsSupportedHistory.integrableOn_strainPairing`: the strain pairings
  of `ω₁`, `η₁` converge on `[0, T₀]`.
* `SplitHistory.IsSupportedHistory.hasDerivWithinAt_strainPairing`: the right derivative of the
  pairings of `ω₁`, `η₁` at the times of `(0, T₀)`.
* `SplitHistory.IsSupportedHistory.strainAtOrigin_perturbation_eq`,
  `SplitHistory.IsSupportedHistory.hasDerivWithinAt_strainAtOrigin`: the split
  `c_ω(ω) = c_ω(ω₁) + c_ω(ω̂₂)` and the right derivative of `c_ω(ω)`.
* `SplitHistory.IsBootstrapHistory.hasScalarEvolution`: the six scalars are continuous on
  `[0, T₀]` and have the right derivatives `SplitHistory.scalarTendency` on `(0, T₀)`, given a
  bound of the 3D strain of the profile stream on the horizon (all bootstrap histories, all
  profiles with `P.Spec`, all data and budgets with the bundle `Certificates P D B`).
* `abs_le_mul_of_foot`: a function with `‖Dg‖ ≤ M` that vanishes at the foot `(0, y₁)` of a
  point `y` of the quadrant is at most `M y₀` there.

## Relations

The scalars `SplitHistory.scalarValue` and the structure `SplitHistory.HasScalarEvolution` are
defined in `ScalarComponents.lean`. The jets come from `JetScalars.lean`, the continuity from
`SplitHistory.IsBootstrapHistory.isModifiedEnergyRegularOn` (`EnergyRegularity.lean`), the
time derivatives of `W` and of `Ŵ₂` from `SplitEvolution.lean` and `RemainderTendency.lean`.
The derivative under the integral is
`PDE.Analysis.hasDerivWithinAt_integral_of_dominated_of_right_deriv_le` of PDEAtlas.

`ScalarBounds.lean` uses the evolution, the definitions and the convergence of the pairings;
`StrainForcingEstimate.lean` uses the pairings and `exists_abs_remainder_le`;
`StrainForcingIdentity.lean`, `StrainForcingComparison.lean` and `InnerInputs.lean` use
`SplitHistory.remainderDeriv`.

## What stays open

Nothing in this module beyond its hypotheses. The bound of the strain of the profile stream in
`SplitHistory.IsBootstrapHistory.hasScalarEvolution` is a hypothesis here. No size of the
derivatives is proved here: the bounds are in `ScalarBounds.lean` and
`StrainForcingEstimate.lean`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.68), (5.74)-(5.80), (6.13),
  (6.89) and Lemma A.2.
-/

@[expose] public noncomputable section

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Metric MeasureTheory Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Analysis
open PDE.Analysis.Evolution
open Boussinesq.HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

/-! ### The axis bound -/

/-- The foot `(0, y₁)` of a point `y` on the axis. -/
private theorem foot_segment {y : ℝ^2} (hy : y ∈ quadrant) :
    ∀ w ∈ segment ℝ (EuclideanSpace.single 1 (y 1)) y, 0 < w 1 ∧ ‖w‖ ≤ ‖y‖ := by
  intro w hw
  have hp : (EuclideanSpace.single (1 : Fin 2) (y 1) : ℝ^2) ∈ closedBall (0 : ℝ^2) ‖y‖ := by
    rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_apply_le_norm y 1
  have hwb := (convex_closedBall (0 : ℝ^2) ‖y‖).segment_subset hp
    (mem_closedBall_zero_iff.2 le_rfl) hw
  refine ⟨?_, mem_closedBall_zero_iff.1 hwb⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have : (EuclideanSpace.single (1 : Fin 2) (y 1) : ℝ^2) 1 = y 1 := by simp
  rw [this, ← add_mul, hab, one_mul]
  exact hy.2

/-- **The axis bound**: a function differentiable on the open upper half-plane with
`‖Dg‖ ≤ M` on `{w₁ > 0, |w| ≤ R}` that vanishes at the foot `(0, y₁)` of a point `y` of the
quadrant with `|y| ≤ R` is at most `M y₀` there. -/
theorem abs_le_mul_of_foot {g : ℝ^2 → ℝ} {y : ℝ^2} (hy : y ∈ quadrant) {M R : ℝ}
    (hyR : ‖y‖ ≤ R)
    (hg : ∀ w : ℝ^2, 0 < w 1 → ‖w‖ ≤ R → DifferentiableAt ℝ g w ∧ ‖fderiv ℝ g w‖ ≤ M)
    (hfoot : g (EuclideanSpace.single 1 (y 1)) = 0) : |g y| ≤ M * y 0 := by
  have hseg := foot_segment hy
  have h := abs_le_mul_abs_of_foot (g := g) (x := y)
    (fun w hw ↦ (hg w (hseg w hw).1 ((hseg w hw).2.trans hyR)).1) hfoot
    (fun w hw ↦ (hg w (hseg w hw).1 ((hseg w hw).2.trans hyR)).2)
  rwa [abs_of_pos hy.1] at h

/-! ### The right time derivative of `W₁` -/

namespace SplitHistory

variable (S : SplitHistory) (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ) (ν : ℝ)

/-- The right time derivative `∂ₜ⁺W₁ = ∂ₜW - ∂ₜ⁺Ŵ₂` of the energy component, Part I (6.89): the
time derivative `perturbationTendency` of the perturbation minus the Duhamel derivative
`finiteRankTendency` of the modes with the coefficients of the Euler split. -/
def remainderDeriv (t : ℝ) : PerturbationState :=
  S.perturbationTendency t - S.finiteRankTendency P D χ ν t

/-- The right derivative of the strain `c_ω(ω̂₂)` of the finite-rank part, Part I (5.74)-(5.77):
`∑_m (b_m(t) k_m(0) + ∫₀ᵗ b_m(s) k'_m(t - s) ds + 1_{T_m ≤ t} b_m(t - T_m) J_m)` with the
coefficients `b_m` of the Euler split, the strain kernels `k_m = c_ω(ω̂_m)` and the strains `J_m` of
the jumps of the modes at their stopping times. -/
def finiteRankStrainDeriv (t : ℝ) : ℝ :=
  ∑ m, (S.coefficient P D χ ν m t * D.kernel none m 0 +
    (∫ s in 0..t, S.coefficient P D χ ν m s * deriv (D.kernel none m) (t - s)) +
    if D.stoppingTime m ≤ t then
      S.coefficient P D χ ν m (t - D.stoppingTime m) * strainAtOrigin (D.jump m).omega
    else 0)

/-- **The right derivatives of the six scalars of `E_{4,m}`** at the times of `(0, T₀)`: the
pairings `-(4/π) ⟨∂ₜ⁺W₁ⱼ, q f_*⟩` for `c_ω(ω₁ χ_ode)`, `c_ω(η₁ χ_ode)`, `c_ω(η₁)`, the pairing of
`∂ₜ⁺ω₁` plus the strain response of the modes for `c_ω(ω)`, and the right sides of the jet
equations for `θ_xyx(0)` and `ω_xy(0)`. At `t = 0` and `t = T₀`, where the equations along paths
use no derivative, the value is `-d_k s_k` with the Boussinesq dampings `d_k` of strain damping
`λ̄`, so that the forcing `G_k + d_k s_k` of the component estimate vanishes there. -/
def scalarTendency (lbar : ℝ) (k : Fin 6) (t : ℝ) : ℝ :=
  if t ∈ Ioo 0 S.horizon then
    ![-(4 / Real.pi) * strainPairing odeCutoff (S.remainderDeriv P D χ ν t).omega,
      -(4 / Real.pi) * strainPairing odeCutoff (S.remainderDeriv P D χ ν t).eta,
      -(4 / Real.pi) * strainPairing 1 (S.remainderDeriv P D χ ν t).omega +
        S.finiteRankStrainDeriv P D χ ν t,
      -(4 / Real.pi) * strainPairing 1 (S.remainderDeriv P D χ ν t).eta,
      S.etaJetTendency t, S.omegaJetTendency t] k
  else -(P.scalarDamping lbar k * S.scalarValue P χ ν k t)

variable {S P D χ ν} {ν₂ δ : ℝ}

namespace IsSupportedHistory

variable (h : S.IsSupportedHistory P D χ ν ν₂ δ)
include h

/-- **`remainderDeriv` is the right time derivative of `W₁`** at every time of `(0, T₀)` and every
point of the open upper half-plane. -/
theorem hasDerivWithinAt_remainderDeriv (hP : P.Spec) {B : Budgets D} (C : Certificates P D B)
    {t : ℝ} (ht : t ∈ Ioo 0 S.horizon) {x : ℝ^2} (hx : x ∈ upperHalfPlane) (j : Fin 3) :
    HasDerivWithinAt (fun τ ↦ (S.remainder τ).component j x)
      ((S.remainderDeriv P D χ ν t).component j x) (Ici t) t := by
  have hd := h.hasDerivWithinAt_remainder hP C.spaceTime.hasWeakEvolution ht hx j
  convert hd using 1
  simp [remainderDeriv, finiteRankTendency, PerturbationState.sub_component]

/-- **The time derivative of the solution part is `O(x₁)`**: on a compact interval `[a, b]` of
`(0, T₀)` and the disc `|y| ≤ R`, `|∂ₜWⱼ(τ, y)| ≤ M y₀` on the quadrant for `j = ω, η`. -/
theorem exists_abs_perturbationTendency_le {a b : ℝ} (ha : 0 < a) (hb : b < S.horizon)
    (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ τ ∈ Icc a b, ∀ y ∈ quadrant, ‖y‖ ≤ R → ∀ j : Fin 2,
      |(S.perturbationTendency τ).component j.castSucc y| ≤ M * y 0 := by
  obtain ⟨_, k, _, _, _, T, hA, hT⟩ := h.admissible
  obtain ⟨v, hv⟩ := hA.particleField
  have hk := hA.order
  have hsub := Icc_subset_lifeSpan hT
  have hI : Icc a b ⊆ Ioo 0 S.horizon := fun τ hτ ↦ ⟨ha.trans_le hτ.1, hτ.2.trans_lt hb⟩
  have hGω := hA.isSmoothFamilyOn_vorticityParticleTendency hT hv
  have hGθ := hA.isSmoothFamilyOn_temperatureParticleTendency hT hv
  set gθ : ℝ → ℝ^2 → ℝ := fun τ z ↦ (∂[(0 : Fin 2)] (temperatureParticleTendency S v τ)) z
  have hgθ : IsSmoothFamilyOn 1 gθ (Ioo 0 S.horizon) :=
    ((isSmoothFamilyOn_succ_iff.mp hGθ).2.2.clm_comp
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))).congr
        fun _ _ ↦ rfl
  obtain ⟨Mω, hMω0, hMω⟩ := (hGω.mono (n := 0 + 1) (by norm_num)).exists_norm_fderiv_le
    isCompact_Icc hI (isCompact_closedBall (0 : ℝ^2) R)
  obtain ⟨Mθ, hMθ0, hMθ⟩ := (hgθ.mono (n := 0 + 1) le_rfl).exists_norm_fderiv_le
    isCompact_Icc hI (isCompact_closedBall (0 : ℝ^2) R)
  refine ⟨max Mω Mθ, le_max_of_le_left hMω0, fun τ hτ y hy hyR j ↦ ?_⟩
  have hτI := hI hτ
  have hτI' : τ ∈ Icc 0 S.horizon := Ioo_subset_Icc_self hτI
  set p : ℝ^2 := EuclideanSpace.single 1 (y 1) with hp
  have hp0 : p 0 = 0 := by simp [hp]
  have hp1 : 0 < p 1 := by simpa [hp] using hy.2
  -- the axis points stay on the axis for nearby times
  have hnear : ∀ᶠ s in 𝓝 τ, s ∈ Icc 0 S.horizon := Icc_mem_nhds hτI.1 hτI.2
  have c0 : |(S.perturbationTendency τ).omega y| ≤ max Mω Mθ * y 0 := by
    have heq : (S.perturbationTendency τ).omega y = vorticityParticleTendency S v τ y :=
      (h.hasDerivAt_vorticity hτI hA hT hv hy.2).deriv
    rw [heq]
    refine (abs_le_mul_of_foot hy hyR (fun w hw1 hwR ↦ ⟨((hGω.contDiff hτI).differentiable
      (by norm_num)) w, (hMω τ hτ w (mem_closedBall_zero_iff.2 hwR)).trans
        (le_max_left _ _)⟩) ?_)
    have h0 : HasDerivAt (fun s ↦ S.sol.vorticity p s) 0 τ := by
      refine (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with s hs
      exact ((hA.symmetric s (hsub hs)).1.apply_eq_zero hp0 hp1.le)
    exact (h.hasDerivAt_vorticity hτI hA hT hv hp1).unique h0
  have c1 : |(S.perturbationTendency τ).eta y| ≤ max Mω Mθ * y 0 := by
    have heq : (S.perturbationTendency τ).eta y = gθ τ y :=
      (h.partialDeriv_temperatureParticleTendency hτI hA hT hv hy.2 0).symm
    rw [heq]
    refine (abs_le_mul_of_foot hy hyR (fun w hw1 hwR ↦ ⟨((hgθ.contDiff hτI).differentiable
      one_ne_zero) w, (hMθ τ hτ w (mem_closedBall_zero_iff.2 hwR)).trans
        (le_max_right _ _)⟩) ?_)
    have h0 : HasDerivAt (fun s ↦ (∂[(0 : Fin 2)] fun z ↦ S.sol.temperature z s) p) 0 τ := by
      refine (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with s hs
      exact (hA.symmetric s (hsub hs)).2.partialDeriv_zero_eq_zero hp0 hp1.le
        ((((hA.slices s (hsub hs)).2.1).differentiable (by exact_mod_cast Nat.succ_ne_zero k)) p)
    have hd := h.hasDerivAt_partialDeriv_temperature hτI hp1 0
    rw [← h.partialDeriv_temperatureParticleTendency hτI hA hT hv hp1 0] at hd
    exact hd.unique h0
  fin_cases j
  · simpa using c0
  · simpa using c1

/-- **The right time derivative of `Ŵ₂ω`, `Ŵ₂η` is `O(x₁)`**: on the disc `|y| ≤ R` there is `K`
with `|∂ₜ⁺Ŵ₂ⱼ(τ, y)| ≤ K y₀` on the quadrant at every `τ ∈ [0, T₀)`, `j = ω, η`. In a separated
representation the derivative is `∑ C'_{mn}(τ) G_{mn,j}` with bounded coefficients `C'_{mn}`; the
combination vanishes on the axis, where `Ŵ₂ⱼ` vanishes at all times. -/
theorem exists_abs_finiteRankTendency_le {B : Budgets D} (C : Certificates P D B) (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ τ ∈ Ico 0 S.horizon, ∀ y ∈ quadrant, ‖y‖ ≤ R → ∀ j : Fin 2,
      |(S.finiteRankTendency P D χ ν τ).component j.castSucc y| ≤ K * y 0 := by
  obtain ⟨Rs, hfield, hcoef, -, -⟩ := C.separated.exists_separated
  choose J hJ using hcoef.hasDerivWithJump
  have hT := C.spaceTime.stoppingTime_pos
  have hE := C.spaceTime.hasWeakEvolution
  obtain ⟨Kc, hKc0, hKc⟩ := Rs.exists_abs_coeffDeriv_le hJ hT h.split.continuousOn_coefficient
  have hG1 : ∀ m (n : Fin (Rs.size m)) (j : Fin 3), ∃ G, ∀ z ∈ closedBall (0 : ℝ^2) R,
      ‖fderiv ℝ ((Rs.field m n).component j) z‖ ≤ G := fun m n j ↦
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (((hfield m n j).continuous_fderiv (by norm_num)).continuousOn)
  choose G hG using hG1
  set KG : ℝ := ∑ m, ∑ n, ∑ j, |G m n j|
  have hKG : ∀ m n j, ∀ z ∈ closedBall (0 : ℝ^2) R,
      ‖fderiv ℝ ((Rs.field m n).component j) z‖ ≤ KG := by
    intro m n j z hz
    refine (hG m n j z hz).trans ((le_abs_self _).trans ?_)
    calc |G m n j| ≤ ∑ j', |G m n j'| :=
          Finset.single_le_sum (f := fun j' ↦ |G m n j'|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ j)
      _ ≤ ∑ n', ∑ j', |G m n' j'| :=
          Finset.single_le_sum (f := fun n' ↦ ∑ j', |G m n' j'|) (fun _ _ ↦ by positivity)
            (Finset.mem_univ n)
      _ ≤ KG := Finset.single_le_sum (f := fun m' ↦ ∑ n', ∑ j', |G m' n' j'|)
            (fun _ _ ↦ by positivity) (Finset.mem_univ m)
  have hKG0 : 0 ≤ KG := by positivity
  set K₂ : ℝ := ∑ m : D.Mode, ∑ _n : Fin (Rs.size m), Kc * KG
  refine ⟨K₂, by positivity, fun τ hτ y hy hyR j ↦ ?_⟩
  set a := S.coefficient P D χ ν
  have hd₁ := h.split.hasDerivWithinAt_finiteRankPart hE hτ.1 hτ.2 j.castSucc y
  have hd₂ := h.split.hasDerivWithinAt_finiteRankPart_coeffDeriv Rs hJ hT hτ.1 hτ.2 j.castSucc y
  have e : (S.finiteRankTendency P D χ ν τ).component j.castSucc y =
      ∑ m, ∑ n, Rs.coeffDeriv a J m n τ * (Rs.field m n).component j.castSucc y :=
    (uniqueDiffWithinAt_Ici τ).eq_deriv _ hd₁ hd₂
  rw [e]
  set g : ℝ^2 → ℝ := fun z ↦ ∑ m, ∑ n, Rs.coeffDeriv a J m n τ *
    (Rs.field m n).component j.castSucc z with hgdef
  have hgd : ∀ z, HasFDerivAt g (∑ m, ∑ n, Rs.coeffDeriv a J m n τ •
      fderiv ℝ ((Rs.field m n).component j.castSucc) z) z := fun z ↦
    HasFDerivAt.fun_sum fun m _ ↦ HasFDerivAt.fun_sum fun n _ ↦
      ((((hfield m n _).differentiable (by norm_num)) z).hasFDerivAt.const_mul _)
  have hpar : componentParity j.castSucc = -1 := by fin_cases j <;> rfl
  refine abs_le_mul_of_foot (g := g) hy hyR (fun w _ hwR ↦ ⟨(hgd w).differentiableAt, ?_⟩) ?_
  · rw [(hgd w).fderiv]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun n _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hKc m n τ ⟨hτ.1, hτ.2.le⟩) (hKG m n _ w (mem_closedBall_zero_iff.2 hwR))
      (norm_nonneg _) hKc0
  · -- the combination vanishes at the foot, where `Ŵ₂ⱼ` vanishes at all times
    set p : ℝ^2 := EuclideanSpace.single 1 (y 1) with hp
    have hp0 : p 0 = 0 := by simp [hp]
    have hp1 : 0 ≤ p 1 := by simpa [hp] using hy.2.le
    have hzero : ∀ σ, 0 ≤ σ → (S.finiteRankPart P D χ ν σ).component j.castSucc p = 0 := by
      intro σ hσ
      have hr := FiniteRankData.duhamelSum_component_reflection C.spaceTime (a := a) hσ
        j.castSucc hp1
      rw [(PDE.Common.coordinateReflection_eq_self_iff 0 p).2 hp0, hpar] at hr
      change (D.duhamelSum a σ).component j.castSucc p = 0
      linarith
    have h0 : HasDerivWithinAt (fun σ ↦ (S.finiteRankPart P D χ ν σ).component j.castSucc p) 0
        (Ici τ) τ :=
      (hasDerivWithinAt_const τ (Ici τ) (0 : ℝ)).congr (fun σ hσ ↦ hzero σ (hτ.1.trans hσ))
        (hzero τ hτ.1)
    have hd := h.split.hasDerivWithinAt_finiteRankPart_coeffDeriv Rs hJ hT hτ.1 hτ.2
      j.castSucc p
    exact (uniqueDiffWithinAt_Ici τ).eq_deriv _ hd h0

/-- **The `O(x₁)` majorant of `∂ₜ⁺W₁`**: on a compact interval `[a, b]` of `(0, T₀)` there are
`K ≥ 0` and a radius `R ≥ 0` with `|∂ₜ⁺W₁ⱼ(τ, y)| ≤ K y₀` on the quadrant and `∂ₜ⁺W₁ⱼ(τ, y) = 0` for
`|y| > R`, `j = ω, η`: beyond the supports of the solution and of the modes nothing changes in
time. -/
theorem exists_abs_remainderDeriv_le {B : Budgets D} (C : Certificates P D B) {a b : ℝ}
    (ha : 0 < a) (hb : b < S.horizon) :
    ∃ K R : ℝ, 0 ≤ K ∧ 0 ≤ R ∧ ∀ τ ∈ Icc a b, ∀ y ∈ quadrant, ∀ j : Fin 2,
      |(S.remainderDeriv P D χ ν τ).component j.castSucc y| ≤ K * y 0 ∧
        (R < ‖y‖ → (S.remainderDeriv P D χ ν τ).component j.castSucc y = 0) := by
  obtain ⟨ρ, hρ0, hρ⟩ := h.exists_support_radius
  set R := max ρ (2 * max B.spaceTime.support 0) with hRdef
  obtain ⟨M, hM0, hM⟩ := h.exists_abs_perturbationTendency_le ha hb R
  obtain ⟨K, hK0, hK⟩ := h.exists_abs_finiteRankTendency_le C R
  have hsplit : ∀ τ (y : ℝ^2) (j : Fin 2), (S.remainderDeriv P D χ ν τ).component j.castSucc y =
      (S.perturbationTendency τ).component j.castSucc y -
        (S.finiteRankTendency P D χ ν τ).component j.castSucc y := fun τ y j ↦ by
    simp [remainderDeriv, PerturbationState.sub_component]
  -- vanishing beyond the radius
  have hvan : ∀ τ ∈ Icc a b, ∀ y ∈ quadrant, ∀ j : Fin 2, R < ‖y‖ →
      (S.remainderDeriv P D χ ν τ).component j.castSucc y = 0 := by
    intro τ hτ y hy j hyR
    have hτI : τ ∈ Ioo 0 S.horizon := ⟨ha.trans_le hτ.1, hτ.2.trans_lt hb⟩
    have hτI' : τ ∈ Icc 0 S.horizon := Ioo_subset_Icc_self hτI
    have hρy : ρ < ‖y‖ := (le_max_left _ _).trans_lt hyR
    have hLy : 2 * B.spaceTime.support < ‖y‖ :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans_lt
        ((le_max_right _ _).trans_lt hyR)
    have hU : IsOpen {z : ℝ^2 | 0 < z 1 ∧ ρ < ‖z‖} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
        ℝ^2 →L[ℝ] ℝ).continuous).inter (isOpen_lt continuous_const continuous_norm)
    have hθ0 : ∀ s ∈ Icc 0 S.horizon,
        (fun z ↦ S.sol.temperature z s) =ᶠ[𝓝 y] fun _ ↦ 0 := fun s hs ↦ by
      filter_upwards [hU.mem_nhds ⟨hy.2, hρy⟩] with z hz
      exact (hρ s hs z hz.1.le hz.2.le).1
    have hP0 : (S.perturbationTendency τ).component j.castSucc y = 0 := by
      fin_cases j
      · change deriv (fun s ↦ S.sol.vorticity y s) τ = 0
        have hev : (fun s ↦ S.sol.vorticity y s) =ᶠ[𝓝 τ] fun _ ↦ 0 := by
          filter_upwards [Icc_mem_nhds hτI.1 hτI.2] with s hs
          exact (hρ s hs y hy.2.le hρy.le).2
        rw [hev.deriv_eq, deriv_const]
      · change (∂[(0 : Fin 2)] (S.temperatureTendency τ)) y = 0
        have hev : S.temperatureTendency τ =ᶠ[𝓝 y] fun _ ↦ 0 := by
          filter_upwards [hU.mem_nhds ⟨hy.2, hρy⟩] with z hz
          have hz0 := hθ0 τ hτI'
          have hzz : (fun z' ↦ S.sol.temperature z' τ) =ᶠ[𝓝 z] fun _ ↦ 0 := by
            filter_upwards [hU.mem_nhds hz] with z' hz'
            exact (hρ τ hτI' z' hz'.1.le hz'.2.le).1
          simp [temperatureTendency, hzz.fderiv_eq, (hρ τ hτI' z hz.1.le hz.2.le).1]
        rw [(hev.partialDeriv 0).eq_of_nhds]
        simp [PDE.partialDeriv]
    rw [hsplit, hP0, h.finiteRankTendency_eq_zero C.spaceTime hτI' _ hy.2 hLy, sub_zero]
  refine ⟨M + K, R, add_nonneg hM0 hK0, le_max_of_le_left hρ0.le,
    fun τ hτ y hy j ↦ ⟨?_, hvan τ hτ y hy j⟩⟩
  rcases le_or_gt ‖y‖ R with hyR | hyR
  · have hτI : τ ∈ Ioo 0 S.horizon := ⟨ha.trans_le hτ.1, hτ.2.trans_lt hb⟩
    rw [hsplit, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hM τ hτ y hy hyR j)
      (hK τ ⟨hτI.1.le, hτI.2⟩ y hy hyR j))
  · rw [hvan τ hτ y hy j hyR, abs_zero]
    exact mul_nonneg (add_nonneg hM0 hK0) hy.1.le

/-- **`ω₁`, `η₁` vanish on the axis to first order** at every time of the horizon: on the disc
`|y| ≤ R` there is `K` with `|W₁ⱼ(t, y)| ≤ K y₀` on the quadrant, `j = ω, η`. The solution parts
are odd, or have odd gradients; the truncated profile is Lipschitz up to the wall with odd
vorticity and even temperature; and `Ŵ₂ⱼ(t)` is a `C³` combination of the separated fields that
vanishes on the axis. -/
theorem exists_abs_remainder_le (hP : P.Spec) {B : Budgets D} (C : Certificates P D B)
    (hν : 0 < ν) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ y ∈ quadrant, ‖y‖ ≤ R → ∀ j : Fin 2,
      |(S.remainder t).component j.castSucc y| ≤ K * y 0 := by
  obtain ⟨_, k, _, _, _, T, hA, hT⟩ := h.admissible
  have hk := hA.order
  have htL := Icc_subset_lifeSpan hT ht
  have hχ := hA.cutoff
  have hω : ContDiff ℝ 2 (fun z ↦ S.sol.vorticity z t) :=
    ((hA.slices t htL).1.1).of_le (by exact_mod_cast (by omega))
  have hθ : ContDiff ℝ 3 (fun z ↦ S.sol.temperature z t) :=
    ((hA.slices t htL).2.1).of_le (by exact_mod_cast (by omega))
  have hθx : ContDiff ℝ 2 (∂[(0 : Fin 2)] fun z ↦ S.sol.temperature z t) :=
    contDiff_partialDeriv_of_succ (m := 2) (by exact_mod_cast hθ)
  obtain ⟨Rs, hfield, -, -, -⟩ := C.separated.exists_separated
  set a := S.coefficient P D χ ν
  have hW₂ : ∀ j : Fin 3, ContDiff ℝ 3 (Rs.remainderField a t j) := fun j ↦
    Rs.contDiff_remainderField hfield a t j
  -- gradient bounds on the closed disc
  have hbound : ∀ {g : ℝ^2 → ℝ}, ContDiff ℝ 1 g →
      ∃ M, 0 ≤ M ∧ ∀ z ∈ closedBall (0 : ℝ^2) R, ‖fderiv ℝ g z‖ ≤ M := by
    intro g hg
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ^2) R).exists_bound_of_continuousOn
      (hg.continuous_fderiv one_ne_zero).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun z hz ↦ (hM z hz).trans (le_max_left _ _)⟩
  obtain ⟨M₁, hM₁, hb₁⟩ := hbound (hω.of_le (by norm_num))
  obtain ⟨M₂, hM₂, hb₂⟩ := hbound (hθx.of_le (by norm_num))
  obtain ⟨M₃, hM₃, hb₃⟩ := hbound ((hW₂ 0).of_le (by norm_num))
  obtain ⟨M₄, hM₄, hb₄⟩ := hbound ((hW₂ 1).of_le (by norm_num))
  obtain ⟨L₁, hL₁, hlip₁⟩ := exists_lipschitz_truncatedProfile_fst hP hχ hν
  -- the gradient of the truncated temperature, up to the wall
  set H : Set (ℝ^2) := {x | 0 ≤ x 1} with hH
  have hU : UniqueDiffOn ℝ H := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  set g₀ := PDE.partialDerivWithin 0 (truncatedProfile P χ ν).2 H with hg₀def
  have hg₀ : ContDiffOn ℝ 1 g₀ H :=
    (contDiffOn_truncatedProfile_snd hP hχ hν).partialDerivWithin 0 hU (by norm_num)
  have hg₀ρ : ∀ x : ℝ^2, 2 * ν < ‖x‖ → g₀ x = 0 := by
    intro x hx
    have hev : (truncatedProfile P χ ν).2 =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
      exact (truncatedProfile_eq_zero hχ hν (le_of_lt hz)).2
    by_cases hxH : x ∈ H
    · rw [hg₀def, (hev.differentiableAt_iff.2 (differentiableAt_const 0)).partialDerivWithin_eq
        0 (hU x hxH), (hev.partialDeriv 0).eq_of_nhds]
      simp [PDE.partialDeriv]
    · have hc : IsClosed H :=
        isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous
      exact PDE.partialDerivWithin_of_notMem_closure 0 (by rwa [hc.closure_eq])
  obtain ⟨L₂, hL₂, hlip₂⟩ := exists_lipschitz_of_eq_zero hg₀ hg₀ρ
  refine ⟨(M₁ + L₁ + M₃) + (M₂ + L₂ + M₄), by positivity, fun y hy hyR j ↦ ?_⟩
  set p : ℝ^2 := EuclideanSpace.single 1 (y 1) with hp
  have hp0 : p 0 = 0 := by simp [hp]
  have hp1 : 0 < p 1 := by simpa [hp] using hy.2
  have hyp : ‖y - p‖ = y 0 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [hp, abs_of_pos hy.1, Real.sqrt_sq_eq_abs]
  have hfoot : ∀ {g : ℝ^2 → ℝ} {M : ℝ}, ContDiff ℝ 1 g →
      (∀ z ∈ closedBall (0 : ℝ^2) R, ‖fderiv ℝ g z‖ ≤ M) → g p = 0 → |g y| ≤ M * y 0 :=
    fun hg hgb hgp ↦ abs_le_mul_of_foot hy hyR
      (fun w _ hwR ↦ ⟨hg.differentiable one_ne_zero w, hgb w (mem_closedBall_zero_iff.2 hwR)⟩) hgp
  -- the finite-rank part vanishes on the axis
  have hpar : ∀ i : Fin 2, componentParity i.castSucc = -1 := fun i ↦ by fin_cases i <;> rfl
  have hW₂p : ∀ i : Fin 2, Rs.remainderField a t i.castSucc p = 0 := by
    intro i
    have hr := FiniteRankData.duhamelSum_component_reflection C.spaceTime (a := a) ht.1
      i.castSucc hp1.le
    rw [(PDE.Common.coordinateReflection_eq_self_iff 0 p).2 hp0, hpar,
      congrFun (Rs.duhamelSum_component_eq ht.1 (fun m ↦ (h.split.continuousOn_coefficient
        m).mono (Icc_subset_Icc_right ht.2)) i.castSucc) p] at hr
    linarith
  have hrem : (S.remainder t).component j.castSucc y =
      (S.perturbation P χ ν t).component j.castSucc y -
        Rs.remainderField a t j.castSucc y := by
    rw [h.split.eq_sub t ht, PerturbationState.sub_component, Pi.sub_apply,
      congrFun (h.split.finiteRankPart_component_eq Rs ht j.castSucc) y]
  rw [hrem]
  fin_cases j
  · -- the vorticity: `ω(t) - ω̄₀ - ω̂₂`
    have h1 : |S.sol.vorticity y t| ≤ M₁ * y 0 :=
      hfoot (hω.of_le (by norm_num)) hb₁
        ((hA.symmetric t htL).1.apply_eq_zero hp0 hp1.le)
    have h2 : |(truncatedProfile P χ ν).1 y| ≤ L₁ * y 0 := by
      have hz : (truncatedProfile P χ ν).1 p = 0 :=
        (isTangentiallyOdd_truncatedProfile_fst hP).apply_eq_zero hp0 hp1.le
      have := hlip₁ y p hy.2.le hp1.le
      rwa [hz, sub_zero, hyp] at this
    have h3 : |Rs.remainderField a t 0 y| ≤ M₃ * y 0 :=
      hfoot ((hW₂ 0).of_le (by norm_num)) hb₃ (hW₂p 0)
    change |S.sol.vorticity y t - (truncatedProfile P χ ν).1 y - Rs.remainderField a t 0 y| ≤ _
    have e : |S.sol.vorticity y t - (truncatedProfile P χ ν).1 y - Rs.remainderField a t 0 y| ≤
        |S.sol.vorticity y t| + |(truncatedProfile P χ ν).1 y| + |Rs.remainderField a t 0 y| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    nlinarith [hy.1]
  · -- the horizontal temperature gradient: `θ_x(t) - θ̄₀_x - η̂₂`
    have hθe := h.perturbation_component_succ_eq hP ht hy.2 0
    have h1 : |(∂[(0 : Fin 2)] fun z ↦ S.sol.temperature z t) y| ≤ M₂ * y 0 :=
      hfoot (hθx.of_le (by norm_num)) hb₂
        ((hA.symmetric t htL).2.partialDeriv_zero_eq_zero hp0 hp1.le
          ((hθ.differentiable (by norm_num)) p))
    have h2 : |(∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) y| ≤ L₂ * y 0 := by
      have hyH : H ∈ 𝓝 y := Filter.mem_of_superset ((isOpen_lt continuous_const
        (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous).mem_nhds hy.2)
        fun z (hz : 0 < z 1) ↦ hz.le
      have hpH : H ∈ 𝓝 p := Filter.mem_of_superset ((isOpen_lt continuous_const
        (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous).mem_nhds hp1)
        fun z (hz : 0 < z 1) ↦ hz.le
      have hgy : g₀ y = (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) y :=
        PDE.partialDerivWithin_of_mem_nhds 0 hyH
      have hgp : g₀ p = 0 := by
        rw [hg₀def, PDE.partialDerivWithin_of_mem_nhds 0 hpH]
        exact (isTangentiallyEven_truncatedProfile_snd hP).partialDeriv_zero_eq_zero hp0 hp1.le
          ((h.contDiffAt_truncatedProfile hP (show p ∈ upperHalfPlane from hp1)).2.differentiableAt
            (by norm_num))
      have := hlip₂ y p hy.2.le hp1.le
      rwa [hgp, sub_zero, hyp, hgy] at this
    have h3 : |Rs.remainderField a t 1 y| ≤ M₄ * y 0 :=
      hfoot ((hW₂ 1).of_le (by norm_num)) hb₄ (hW₂p 1)
    simp only [Fin.mk_one, Fin.castSucc_one]
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, hθe]
    have e : |(∂[(0 : Fin 2)] fun z ↦ S.sol.temperature z t) y -
        (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) y - Rs.remainderField a t (0 : Fin 2).succ y| ≤
        |(∂[(0 : Fin 2)] fun z ↦ S.sol.temperature z t) y| +
          |(∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) y| + |Rs.remainderField a t 1 y| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    nlinarith [hy.1]

/-- **The strain pairings of `ω₁`, `η₁` converge**: `q f_* W₁ⱼ(t)` is integrable on the quadrant
for `j = ω, η`, every weight `q` continuous on the quadrant with `|q| ≤ 1` and `t ∈ [0, T₀]`:
`|f_*| ≤ |y|⁻²`, `|W₁ⱼ(t, y)| ≤ K y₀` and `W₁(t)` vanishes beyond `2 S(t)`. -/
theorem integrableOn_strainPairing (hP : P.Spec) {B : Budgets D} (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) {q : ℝ^2 → ℝ}
    (hq : ContinuousOn q quadrant) (hq1 : ∀ y, |q y| ≤ 1) (j : Fin 2) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) :
    IntegrableOn (fun y ↦ q y * strainKernel y * (S.remainder t).component j.castSucc y)
      quadrant := by
  set R := 2 * S.support t
  obtain ⟨K, hK0, hK⟩ := h.exists_abs_remainder_le hP C hν0 ht R
  obtain ⟨Rs, hfield, -, -, -⟩ := C.separated.exists_separated
  have hm := isOpen_quadrant.measurableSet
  have hcont : ContinuousOn (fun y ↦ (S.remainder t).component j.castSucc y) quadrant :=
    (h.continuousOn_remainder hP Rs hfield _).comp
      (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦ ⟨hy.2, ht⟩
  refine Integrable.mono' ((integrableOn_indicator_ball_inv_norm (R + 1)).const_mul K)
    (((hq.mul continuousOn_strainKernel).mul hcont).aestronglyMeasurable hm)
    ((ae_restrict_iff' hm).2 (Eventually.of_forall fun y hy ↦ ?_))
  have hn : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  rcases le_or_gt ‖y‖ R with hyR | hyR
  · rw [indicator_of_mem (mem_ball_zero_iff.2 (by linarith))]
    have hy0 : y 0 ≤ ‖y‖ := (le_abs_self _).trans (abs_apply_le_norm y 0)
    calc |q y| * |strainKernel y| * |(S.remainder t).component j.castSucc y|
        ≤ 1 * (‖y‖ ^ 2)⁻¹ * (K * ‖y‖) := by
          gcongr
          · exact hq1 y
          · exact abs_strainKernel_le hy
          · exact (hK y hy hyR j).trans (mul_le_mul_of_nonneg_left hy0 hK0)
      _ = K * ‖y‖⁻¹ := by field_simp
  · rw [h.remainder_eq_zero C.spaceTime hν hν0 ht hy.2 hyR, abs_zero, mul_zero]
    exact mul_nonneg hK0 (indicator_nonneg (fun _ _ ↦ inv_nonneg.2 (norm_nonneg _)) _)

/-- **The right time derivative of a strain pairing** of `ω₁` or `η₁`: at every `s ∈ (0, T₀)`,
`τ ↦ ⟨W₁ⱼ(τ), q f_*⟩` has the right derivative `⟨∂ₜ⁺W₁ⱼ(s), q f_*⟩`, which converges; the weight
`q` is continuous on the quadrant with `|q| ≤ 1`. This is the equation of the strain scalars.
Proof: differentiation from the right under the integral sign, with the majorant `K |y|⁻¹` on a
ball, from `|f_*| ≤ |y|⁻²` and `|∂ₜ⁺W₁ⱼ| ≤ K y₀`. -/
theorem hasDerivWithinAt_strainPairing (hP : P.Spec) {B : Budgets D} (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) {q : ℝ^2 → ℝ}
    (hq : ContinuousOn q quadrant) (hq1 : ∀ y, |q y| ≤ 1) (j : Fin 2) {s : ℝ}
    (hs : s ∈ Ioo 0 S.horizon) :
    IntegrableOn (fun y ↦ q y * strainKernel y *
        (S.remainderDeriv P D χ ν s).component j.castSucc y) quadrant ∧
      HasDerivWithinAt (fun τ ↦ strainPairing q ((S.remainder τ).component j.castSucc))
        (strainPairing q ((S.remainderDeriv P D χ ν s).component j.castSucc)) (Ici s) s := by
  set δ' := (S.horizon - s) / 2 with hδdef
  have hδ : 0 < δ' := by rw [hδdef]; linarith [hs.2]
  have hsδ : s + δ' < S.horizon := by rw [hδdef]; linarith [hs.2]
  -- the `O(x₁)` majorant of `∂ₜ⁺W₁` on `[s, s + δ']`
  obtain ⟨K, R, hK0, hR0, hKb⟩ := h.exists_abs_remainderDeriv_le C hs.1 hsδ
  obtain ⟨Rs, hfield, -, -, -⟩ := C.separated.exists_separated
  have hq0 : MeasurableSet quadrant := isOpen_quadrant.measurableSet
  have hmem : ∀ τ ∈ Icc s (s + δ'), τ ∈ Icc 0 S.horizon := fun τ hτ ↦
    ⟨hs.1.le.trans hτ.1, hτ.2.trans hsδ.le⟩
  have hcont : ∀ τ ∈ Icc 0 S.horizon,
      ContinuousOn (fun y ↦ (S.remainder τ).component j.castSucc y) quadrant := fun τ hτ ↦
    (h.continuousOn_remainder hP Rs hfield _).comp
      (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦ ⟨hy.2, hτ⟩
  have hKb' : ∀ τ ∈ Icc s (s + δ'), ∀ y ∈ quadrant,
      |(S.remainderDeriv P D χ ν τ).component j.castSucc y| ≤ K * y 0 ∧
        (R < ‖y‖ → (S.remainderDeriv P D χ ν τ).component j.castSucc y = 0) :=
    fun τ hτ y hy ↦ hKb τ ⟨hτ.1, hτ.2⟩ y hy j
  -- the right derivative under the integral, dominated by `K |y|⁻¹` on the ball of radius `R + 1`
  refine PDE.Analysis.hasDerivWithinAt_integral_of_dominated_of_right_deriv_le
    (μ := volume.restrict quadrant)
    (F := fun τ y ↦ q y * strainKernel y * (S.remainder τ).component j.castSucc y)
    (F' := fun τ y ↦ q y * strainKernel y * (S.remainderDeriv P D χ ν τ).component j.castSucc y)
    (bound := fun y ↦ K * (ball (0 : ℝ^2) (R + 1)).indicator (fun y ↦ ‖y‖⁻¹) y) hδ
    (fun τ hτ ↦ ((hq.mul continuousOn_strainKernel).mul
      (hcont τ (hmem τ hτ))).aestronglyMeasurable hq0)
    (h.integrableOn_strainPairing hP C hν hν0 hq hq1 j ⟨hs.1.le, hs.2.le⟩) ?_ ?_ ?_
    ((integrableOn_indicator_ball_inv_norm (R + 1)).const_mul K)
  -- the integrand is continuous in time on `[s, s + δ']`
  · refine (ae_restrict_iff' hq0).2 (Eventually.of_forall fun y hy ↦ ?_)
    have h1 := (h.continuousOn_remainder hP Rs hfield j.castSucc).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (s := Icc s (s + δ')) (t := upperHalfPlane ×ˢ Icc 0 S.horizon) (f := fun τ ↦ (y, τ))
      fun τ hτ ↦ ⟨hy.2, hmem τ hτ⟩
    exact continuousOn_const.mul h1
  -- its right derivative in time
  · refine (ae_restrict_iff' hq0).2 (Eventually.of_forall fun y hy τ hτ ↦ ?_)
    exact (h.hasDerivWithinAt_remainderDeriv hP C ⟨hs.1.trans_le hτ.1, hτ.2.trans hsδ⟩ hy.2
      _).const_mul _
  -- the derivative is below the majorant
  · refine (ae_restrict_iff' hq0).2 (Eventually.of_forall fun y hy τ hτ ↦ ?_)
    obtain ⟨hb, hz⟩ := hKb' τ (Ico_subset_Icc_self hτ) y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hyR : R < ‖y‖
    · rw [hz hyR, abs_zero, mul_zero]
      exact mul_nonneg hK0 (indicator_nonneg (fun _ _ ↦ inv_nonneg.2 (norm_nonneg _)) _)
    push Not at hyR
    have hn : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
    rw [indicator_of_mem (mem_ball_zero_iff.2 (by linarith))]
    have hy0 : y 0 ≤ ‖y‖ := (le_abs_self _).trans (abs_apply_le_norm y 0)
    calc |q y| * |strainKernel y| * |(S.remainderDeriv P D χ ν τ).component j.castSucc y|
        ≤ 1 * (‖y‖ ^ 2)⁻¹ * (K * ‖y‖) := by
          gcongr
          · exact hq1 y
          · exact abs_strainKernel_le hy
          · exact hb.trans (mul_le_mul_of_nonneg_left hy0 hK0)
      _ = K * ‖y‖⁻¹ := by field_simp

/-- **The split of the strain** on `[0, T₀]`:
`c_ω(ω) = c_ω(ω₁) + c_ω(ω̂₂) = c_ω(ω₁) + ∑_m ∫₀ᵗ b_m(s) k_m(t - s) ds` with the coefficients `b_m`
of the Euler split and the strain kernels `k_m = c_ω(ω̂_m)`; both pairings converge. -/
theorem strainAtOrigin_perturbation_eq (hP : P.Spec) {B : Budgets D} (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) {τ : ℝ} (hτ : τ ∈ Icc 0 S.horizon) :
    strainAtOrigin (S.perturbation P χ ν τ).omega = strainAtOrigin (S.remainder τ).omega +
      ∑ m, ∫ s in 0..τ, S.coefficient P D χ ν m s * D.kernel none m (τ - s) := by
  obtain ⟨Rs, -, -, hstrain, -⟩ := C.separated.exists_separated
  set Rv := Rs.toSeparatedVorticity hstrain
  set a := S.coefficient P D χ ν with hadef
  have h1 : ContinuousOn (1 : ℝ^2 → ℝ) quadrant := continuousOn_const
  have h11 : ∀ y, |(1 : ℝ^2 → ℝ) y| ≤ 1 := fun _ ↦ by simp
  have hcτ : ∀ m, ContinuousOn (a m) (Icc 0 τ) := fun m ↦
    (h.split.continuousOn_coefficient m).mono (Icc_subset_Icc_right hτ.2)
  rw [← Rv.strainAtOrigin_duhamelSum hτ.1 hcτ]
  have he : (S.perturbation P χ ν τ).omega =
      fun y ↦ (S.remainder τ).omega y + (D.duhamelSum a τ).omega y := by
    funext y
    have := congrArg (fun W : PerturbationState ↦ W.omega y) (h.split.eq_sub τ hτ)
    simp only [PerturbationState.sub_omega, Pi.sub_apply] at this
    change _ = _ + (S.finiteRankPart P D χ ν τ).omega y
    linarith
  have hi₁ : IntegrableOn (fun y ↦ strainKernel y * (S.remainder τ).omega y) quadrant :=
    (h.integrableOn_strainPairing hP C hν hν0 h1 h11 0 hτ).congr_fun (fun y _ ↦ by simp)
      isOpen_quadrant.measurableSet
  have hi₂ : IntegrableOn (fun y ↦ strainKernel y * (D.duhamelSum a τ).omega y) quadrant := by
    have hfr : (D.duhamelSum a τ).omega = ∑ m, (duhamel (a m) (D.solution m) τ).omega := by
      rw [FiniteRankData.duhamelSum, PerturbationState.sum_omega]
    rw [hfr]
    have : (fun y ↦ strainKernel y * (∑ m, (duhamel (a m) (D.solution m) τ).omega) y) =
        fun y ↦ ∑ m, strainKernel y * (duhamel (a m) (D.solution m) τ).omega y := by
      funext y; simp only [Finset.sum_apply, Finset.mul_sum]
    rw [this]
    exact integrable_finsetSum _ fun m _ ↦ Rv.integrableOn_strain_duhamel hτ.1 (hcτ m) m
  rw [he]
  unfold strainAtOrigin
  rw [← mul_add, ← integral_add hi₁ hi₂]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only; ring)

/-- **The right time derivative of `c_ω(ω)`** at every `t ∈ (0, T₀)`, the stopping times included:
`c_ω(ω) = c_ω(ω₁) + c_ω(ω̂₂)` on `[0, T₀]`, and the derivative is that of the pairing of `ω₁` plus
the strain response `finiteRankStrainDeriv` of the modes with the coefficients of the Euler
split. -/
theorem hasDerivWithinAt_strainAtOrigin (hP : P.Spec) {B : Budgets D} (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) {t : ℝ} (ht : t ∈ Ioo 0 S.horizon) :
    HasDerivWithinAt (fun τ ↦ strainAtOrigin (S.perturbation P χ ν τ).omega)
      (-(4 / Real.pi) * strainPairing 1 (S.remainderDeriv P D χ ν t).omega +
        S.finiteRankStrainDeriv P D χ ν t) (Ici t) t := by
  have hT := C.spaceTime.stoppingTime_pos
  have hk := C.hasDerivWithJump_kernel
  set a := S.coefficient P D χ ν with hadef
  have h1 : ContinuousOn (1 : ℝ^2 → ℝ) quadrant := continuousOn_const
  have h11 : ∀ y, |(1 : ℝ^2 → ℝ) y| ≤ 1 := fun _ ↦ by simp
  -- the strain of `ω₁`
  have hd₁ : HasDerivWithinAt (fun τ ↦ strainAtOrigin (S.remainder τ).omega)
      (-(4 / Real.pi) * strainPairing 1 (S.remainderDeriv P D χ ν t).omega) (Ici t) t := by
    have hf : (fun τ ↦ strainAtOrigin (S.remainder τ).omega) =
        fun τ ↦ -(4 / Real.pi) * strainPairing 1 (S.remainder τ).omega :=
      funext fun τ ↦ strainAtOrigin_eq _
    rw [hf]
    exact (h.hasDerivWithinAt_strainPairing hP C hν hν0 h1 h11 0 ht).2.const_mul _
  -- the strain response of the modes
  have hd₂ : HasDerivWithinAt (fun τ ↦ ∑ m, ∫ s in 0..τ, a m s * D.kernel none m (τ - s))
      (S.finiteRankStrainDeriv P D χ ν t) (Ici t) t := by
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun m _ ↦
      hasDerivWithinAt_integral_smul_of_hasDerivWithJump (hk m) (hT m)
        (h.split.continuousOn_coefficient m) ht.1.le ht.2
    simp only [smul_eq_mul] at hsum
    exact hsum
  refine (hd₁.add hd₂).congr_of_eventuallyEq ?_
    (h.strainAtOrigin_perturbation_eq hP C hν hν0 (Ioo_subset_Icc_self ht))
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2))]
    with τ hτ
  exact h.strainAtOrigin_perturbation_eq hP C hν hν0 ⟨ht.1.le.trans hτ.1, (mem_Iio.1 hτ.2).le⟩

end IsSupportedHistory

namespace IsBootstrapHistory

/-- **The evolution of the six scalars of `E_{4,m}`** along a bootstrap history (Part I (5.68),
(5.74)-(5.79)): continuity on `[0, T₀]`, from the regularity behind the continuity of `E_{4,m}`
given a bound of the 3D strain of the profile stream on the horizon, and the right derivatives
`scalarTendency` at the times of `(0, T₀)`. The scalar estimates of `ScalarBounds.lean` start
from this evolution. Proof: the continuity is read from the regularity of the energy; the
derivatives are those of the four strain pairings and of the two jets. -/
theorem hasScalarEvolution (h : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec)
    {B : Budgets D} (C : Certificates P D B) (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν)
    (hd : ∃ K, ∀ t ∈ Icc 0 S.horizon, |rescaledStrain (S.scale t) (S.profileStream t)| ≤ K)
    (lbar : ℝ) : S.HasScalarEvolution P χ ν (S.scalarTendency P D χ ν lbar) where
  continuousOn k := by
    -- the regularity of the energy bounds the increments of the scalar in time
    obtain ⟨R, hR⟩ := h.isModifiedEnergyRegularOn hP C hν0 hd
    have hR1 := hR.mono_radius (le_max_left R 1)
    intro t ht
    obtain ⟨Cv, hCv⟩ := hR1.exists_value_sub_le (lt_of_lt_of_le one_pos (le_max_right _ _))
      (.scalar k) ht
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hε' : 0 < ε / (2 * (|Cv| + 1)) := by positivity
    filter_upwards [hCv _ hε'] with s hs
    have h1 := hs () (mem_univ _)
    rw [Real.dist_eq]
    calc |S.scalarValue P χ ν k s - S.scalarValue P χ ν k t|
        ≤ Cv * (ε / (2 * (|Cv| + 1))) := h1
      _ ≤ |Cv| * (ε / (2 * (|Cv| + 1))) := mul_le_mul_of_nonneg_right (le_abs_self _) hε'.le
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg Cv]
  hasDerivWithinAt k t ht := by
    have hs := h.toIsSupportedHistory
    have hχ : ContinuousOn odeCutoff quadrant := continuous_odeCutoff.continuousOn
    have h1 : ContinuousOn (1 : ℝ^2 → ℝ) quadrant := continuousOn_const
    have h11 : ∀ y, |(1 : ℝ^2 → ℝ) y| ≤ 1 := fun _ ↦ by simp
    have hG : S.scalarTendency P D χ ν lbar k t =
        ![-(4 / Real.pi) * strainPairing odeCutoff (S.remainderDeriv P D χ ν t).omega,
          -(4 / Real.pi) * strainPairing odeCutoff (S.remainderDeriv P D χ ν t).eta,
          -(4 / Real.pi) * strainPairing 1 (S.remainderDeriv P D χ ν t).omega +
            S.finiteRankStrainDeriv P D χ ν t,
          -(4 / Real.pi) * strainPairing 1 (S.remainderDeriv P D χ ν t).eta,
          S.etaJetTendency t, S.omegaJetTendency t] k := ite_eq_left ht
    rw [hG]
    -- the six scalars in turn: three strain pairings of `W₁`, the strain of `ω`, and two jets
    fin_cases k
    · have hf : S.scalarValue P χ ν 0 = fun τ ↦
          -(4 / Real.pi) * strainPairing odeCutoff (S.remainder τ).omega :=
        funext fun τ ↦ strainAtOrigin_mul_eq _ _
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [hf]
      exact (hs.hasDerivWithinAt_strainPairing hP C hν hν0 hχ abs_odeCutoff_le_one 0
        ht).2.const_mul _
    · have hf : S.scalarValue P χ ν 1 = fun τ ↦
          -(4 / Real.pi) * strainPairing odeCutoff (S.remainder τ).eta :=
        funext fun τ ↦ strainAtOrigin_mul_eq _ _
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hf]
      exact (hs.hasDerivWithinAt_strainPairing hP C hν hν0 hχ abs_odeCutoff_le_one 1
        ht).2.const_mul _
    · exact hs.hasDerivWithinAt_strainAtOrigin hP C hν hν0 ht
    · have hf : S.scalarValue P χ ν 3 = fun τ ↦
          -(4 / Real.pi) * strainPairing 1 (S.remainder τ).eta :=
        funext fun τ ↦ strainAtOrigin_eq _
      change HasDerivWithinAt (S.scalarValue P χ ν 3) _ _ _
      rw [hf]
      exact (hs.hasDerivWithinAt_strainPairing hP C hν hν0 h1 h11 1 ht).2.const_mul _
    · exact (h.hasDerivAt_scalarValue_four hP hν0 ht).hasDerivWithinAt
    · exact (hs.hasDerivAt_scalarValue_five hP hν0 ht).hasDerivWithinAt

end IsBootstrapHistory

end SplitHistory

end Euler.BoundaryBlowup
