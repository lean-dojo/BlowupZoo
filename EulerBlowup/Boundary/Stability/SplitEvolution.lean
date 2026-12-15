/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.StateEvolution
public import EulerBlowup.Boundary.Stability.HistoryRegularity
public import BoussinesqBlowup.Boundary.Stability.RemainderTendency
public import BoussinesqBlowup.Boundary.FiniteRank.Evolution

/-!
# Space and time regularity of the energy component in wall coordinates

## Motivation

The components of the energy are differentiated along characteristics, so the energy component
`W₁ = W - Ŵ₂` must have derivatives in space and time. The modes of `Ŵ₂` are only piecewise
smooth in time. Which regularity in space and time does `W₁` have, and what is its right time
derivative? (step 4 of the Euler outline, the split of Part I (6.89)-(6.90); question
`bb-steps`)

## The idea

Along a supported history of the rescaled Euler system split as `W = W₁ + Ŵ₂` on `[0, T₀]`
(Part I (6.89)), `Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` is the Duhamel sum of the Boussinesq modes
with the modified coefficients `a_m` of (6.89)-(6.90), which are continuous on `[0, T₀]`. With a
separated representation of the modes `Ŵ₂(t) = ∑_{m,k} C_{mk}(t) G_{mk}`, and the coefficients
`C_{mk}` have right derivatives at every time, the stopping times of the modes included. This gives
the regularity in space and time of `W₁ = W - Ŵ₂` on the open upper half-plane that the
characteristic forms of the components of `E_{4,m}` use.

## Main results

* `SplitHistory.IsSupportedHistory.hasDerivWithinAt_remainder`: the right time derivative of
  `W₁`, `∂ₜW - ∂ₜ⁺Ŵ₂`, at every `t ∈ (0, T₀)` and every point of the open upper half-plane,
  the stopping times included (all supported histories, profiles with `P.Spec`, data with the
  weak evolution of the modes); `SplitHistory.IsSupportedHistory.continuousOn_remainder`: `W₁`
  is jointly continuous on the open upper half-plane over `[0, T₀]`.
* `SplitHistory.perturbationTendency` (definition): the time derivative `∂ₜW` of the
  perturbation, `(∂ₜω, ∂ₓ(c_θ θ - (c_l x + u_tot)·∇θ), ∂ᵧ(c_θ θ - (c_l x + u_tot)·∇θ))`.
* `SplitHistory.IsSplit.hasDerivWithinAt_finiteRankPart`: the right derivative of `Ŵ₂`,
  `∑_m a_m(t) F̄_m + ∑_m ∫₀ᵗ a_m(s) 𝓛F̂_m(t - s) ds + 𝓡(t)` (Part I (4.21b) with the modified
  coefficients); `SplitHistory.IsSplit.hasDerivWithinAt_finiteRankPart_coeffDeriv`: the same as
  `∑_{m,k} C'_{mk}(t) G_{mk}` in a separated representation (all split histories).
* `SplitHistory.IsSplit.differentiableWithinAt_finiteRankPart`,
  `SplitHistory.IsSplit.continuousOn_finiteRankPart`,
  `SplitHistory.IsSplit.finiteRankPart_component_eq`: `Ŵ₂` is jointly differentiable within
  `ℝ² × [t, ∞)`, jointly continuous, and a finite combination of the spatial states.
* `SplitHistory.IsSupportedHistory.hasDerivAt_perturbation`,
  `SplitHistory.IsSupportedHistory.continuousOn_perturbation`,
  `SplitHistory.IsSupportedHistory.perturbation_component_succ_eq`,
  `SplitHistory.IsSupportedHistory.contDiffAt_truncatedProfile`: the perturbation on the open
  upper half-plane.

## Relations

The time derivatives of the solution are in `StateEvolution.lean`. The Duhamel derivative of
the modes and the separated representation are those of
`BoussinesqBlowup/Boundary/FiniteRank/Evolution.lean` and of
`BoussinesqBlowup/Boundary/Stability/RemainderTendency.lean`.

`RemainderTendency.lean` uses the regularity of `Ŵ₂` and of `W₁` for the equation of `W₁` along
the particle field. `StrainScalars.lean` uses the right derivatives for the strain scalars, and
`HolderComponents.lean`, `ForcingComparison.lean` and `StrainForcingEstimate.lean` use the
continuity and the identities of the perturbation.

## What stays open

Nothing in this module. The weak evolution of the modes and their separated representation are
hypotheses, taken from the bundle by the modules that use the results.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (4.19)-(4.21), (6.13), (6.73),
  (6.89)-(6.90).
-/

@[expose] public noncomputable section

open PDE (partialDeriv_sub)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Analysis.Evolution
open Boussinesq.HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

namespace SplitHistory

/-- The time derivative `∂ₜW` of the perturbation at the time `t`:
`(∂ₜω, ∂ₓ(c_θ θ - (c_l x + u_tot)·∇θ), ∂ᵧ(c_θ θ - (c_l x + u_tot)·∇θ))`; the truncated profile
does not depend on time. -/
def perturbationTendency (S : SplitHistory) (t : ℝ) : PerturbationState where
  omega x := deriv (fun s ↦ S.sol.vorticity x s) t
  eta := ∂[(0 : Fin 2)] (S.temperatureTendency t)
  xi := ∂[(1 : Fin 2)] (S.temperatureTendency t)

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ} {ν ν₂ δ : ℝ}

/-! ### The finite-rank part -/

namespace IsSplit

variable (hS : S.IsSplit P D χ ν)
include hS

/-- **`Ŵ₂` is a finite combination of the spatial states** on `[0, T₀]`, with the coefficients
`C_{mk}(t) = ∫₀ᵗ a_m(r) φ_{mk}(t - r) dr` of the modified coefficients of the split. -/
theorem finiteRankPart_component_eq (R : D.SeparatedSolution) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) (j : Fin 3) :
    (S.finiteRankPart P D χ ν t).component j = R.remainderField (S.coefficient P D χ ν) t j :=
  R.duhamelSum_component_eq ht.1
    (fun m ↦ (hS.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2)) j

/-- **The right derivative of `Ŵ₂`**, Part I (4.21b) with the modified coefficients of (6.89): at
every `t ∈ [0, T₀)`, the stopping times included, it is
`∑_m a_m(t) F̄_m + ∑_m ∫₀ᵗ a_m(s) 𝓛F̂_m(t - s) ds + 𝓡(t)`, with the Boussinesq operator `𝓛` of
the modes. -/
theorem hasDerivWithinAt_finiteRankPart (hE : D.HasWeakEvolution P) {t : ℝ} (ht : 0 ≤ t)
    (htT : t < S.horizon) (j : Fin 3) (x : ℝ^2) :
    HasDerivWithinAt (fun τ ↦ (S.finiteRankPart P D χ ν τ).component j x)
      ((D.rangeForcing P (S.coefficient P D χ ν) t + D.linearPart P (S.coefficient P D χ ν) t +
        residualOperator P D (S.coefficient P D χ ν) t).component j x) (Ici t) t :=
  hE.hasDerivWithinAt_sum_duhamel hS.continuousOn_coefficient ht htT j x

/-- **The right derivative of `Ŵ₂` in a separated representation**: `∑_{m,k} C'_{mk}(t) G_{mk}`
at every `t ∈ [0, T₀)`, with the jumps `J` of the time coefficients at the stopping times. -/
theorem hasDerivWithinAt_finiteRankPart_coeffDeriv (R : D.SeparatedSolution)
    {J : ∀ m, Fin (R.size m) → ℝ}
    (hJ : ∀ m n, HasDerivWithJump (R.coeff m n) (deriv (R.coeff m n)) (D.stoppingTime m) (J m n))
    (hT : ∀ m, 0 < D.stoppingTime m) {t : ℝ} (ht : 0 ≤ t) (htT : t < S.horizon) (j : Fin 3)
    (x : ℝ^2) :
    HasDerivWithinAt (fun τ ↦ (S.finiteRankPart P D χ ν τ).component j x)
      (∑ m, ∑ n, R.coeffDeriv (S.coefficient P D χ ν) J m n t * (R.field m n).component j x)
      (Ici t) t := by
  refine (R.hasDerivWithinAt_remainderField hJ hT hS.continuousOn_coefficient ht htT j
    x).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds htT))]
      with τ hτ
    exact congrFun (hS.finiteRankPart_component_eq R ⟨ht.trans hτ.1, (mem_Iio.1 hτ.2).le⟩ j) x
  · exact congrFun (hS.finiteRankPart_component_eq R ⟨ht, htT.le⟩ j) x

/-- **`Ŵ₂` is jointly differentiable from the right in time**: `(x, τ) ↦ Ŵ₂ⱼ(τ, x)` is
differentiable within `ℝ² × [t, ∞)` at every `(x, t)` with `t ∈ [0, T₀)`. -/
theorem differentiableWithinAt_finiteRankPart (R : D.SeparatedSolution)
    (hcoef : R.HasCoefficientDerivatives)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hT : ∀ m, 0 < D.stoppingTime m) {t : ℝ} (ht : 0 ≤ t) (htT : t < S.horizon) (j : Fin 3)
    (x : ℝ^2) :
    DifferentiableWithinAt ℝ (fun q : ℝ^2 × ℝ ↦ (S.finiteRankPart P D χ ν q.2).component j q.1)
      (univ ×ˢ Ici t) (x, t) := by
  refine (R.differentiableWithinAt_remainderField hcoef hfield hT hS.continuousOn_coefficient ht
    htT j x).congr_of_eventuallyEq ?_ ?_
  · have hU : {q : ℝ^2 × ℝ | q.2 < S.horizon} ∈ 𝓝 ((x, t) : ℝ^2 × ℝ) :=
      (isOpen_lt continuous_snd continuous_const).mem_nhds htT
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU] with q hq hqT
    exact congrFun (hS.finiteRankPart_component_eq R
      ⟨ht.trans hq.2, (show q.2 < S.horizon from hqT).le⟩ j) q.1
  · exact congrFun (hS.finiteRankPart_component_eq R ⟨ht, htT.le⟩ j) x

/-- **`Ŵ₂` is jointly continuous** on `ℝ² × [0, T₀]`. -/
theorem continuousOn_finiteRankPart (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) (j : Fin 3) :
    ContinuousOn (fun q : ℝ^2 × ℝ ↦ (S.finiteRankPart P D χ ν q.2).component j q.1)
      (univ ×ˢ Icc 0 S.horizon) :=
  (R.continuousOn_remainderField hfield hS.continuousOn_coefficient j).congr fun q hq ↦
    congrFun (hS.finiteRankPart_component_eq R hq.2 j) q.1

end IsSplit

/-! ### The perturbation -/

namespace IsSupportedHistory

variable (h : S.IsSupportedHistory P D χ ν ν₂ δ)
include h

/-- The truncated profile is `C⁴` near every point of the open upper half-plane. -/
theorem contDiffAt_truncatedProfile (hP : P.Spec) {y : ℝ^2} (hy : y ∈ upperHalfPlane) :
    ContDiffAt ℝ 4 (truncatedProfile P χ ν).1 y ∧ ContDiffAt ℝ 4 (truncatedProfile P χ ν).2 y := by
  obtain ⟨_, _, _, _, _, _, hA, -⟩ := h.admissible
  have hQ := contDiffOn_truncatedProfile (ν := ν) hP hA.cutoff
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  exact ⟨hQ.1.contDiffAt hH, hQ.2.contDiffAt hH⟩

/-- On the open upper half-plane the gradient components of the perturbation are
`∂ᵢθ(τ) - ∂ᵢθ̄₀` at the times of `[0, T₀]`. -/
theorem perturbation_component_succ_eq (hP : P.Spec) {τ : ℝ} (hτ : τ ∈ Icc 0 S.horizon)
    {y : ℝ^2} (hy : y ∈ upperHalfPlane) (i : Fin 2) :
    (S.perturbation P χ ν τ).component i.succ y =
      (∂[i] fun z ↦ S.sol.temperature z τ) y - (∂[i] (truncatedProfile P χ ν).2) y := by
  obtain ⟨_, k, _, _, _, _, hA, hT⟩ := h.admissible
  have hθ : DifferentiableAt ℝ (fun z ↦ S.sol.temperature z τ) y :=
    ((hA.slices τ (Icc_subset_lifeSpan hT hτ)).2.1.differentiable
      (by exact_mod_cast Nat.succ_ne_zero k)) y
  have hθ₀ : DifferentiableAt ℝ (truncatedProfile P χ ν).2 y :=
    (h.contDiffAt_truncatedProfile hP hy).2.differentiableAt (by norm_num)
  have hsub := partialDeriv_sub (i := i) hθ hθ₀
  fin_cases i
  · exact (PerturbationState.ofScalars_eta_eqOn _ _ hy).trans hsub
  · exact (PerturbationState.ofScalars_xi_eqOn _ _ hy).trans hsub

/-- **The time derivative of the perturbation** at every point of the open upper half-plane and
every time of `(0, T₀)`: `∂ₜW = (∂ₜω, ∂ₓ(c_θ θ - (c_l x + u_tot)·∇θ), ∂ᵧ(...))`. -/
theorem hasDerivAt_perturbation (hP : P.Spec) {t : ℝ} (ht : t ∈ Ioo 0 S.horizon) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) (j : Fin 3) :
    HasDerivAt (fun τ ↦ (S.perturbation P χ ν τ).component j x)
      ((S.perturbationTendency t).component j x) t := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have htL : t ∈ lifeSpan T := Icc_subset_lifeSpan hT (Ioo_subset_Icc_self ht)
  have hsucc : ∀ i : Fin 2, HasDerivAt (fun τ ↦ (S.perturbation P χ ν τ).component i.succ x)
      ((∂[i] (S.temperatureTendency t)) x) t := by
    intro i
    refine ((h.hasDerivAt_partialDeriv_temperature ht hx i).sub_const
      ((∂[i] (truncatedProfile P χ ν).2) x)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    exact h.perturbation_component_succ_eq hP (Ioo_subset_Icc_self hτ) hx i
  fin_cases j
  · exact (hA.solution.regularity.vorticity_differentiableAt_time htL).hasDerivAt.sub_const _
  · exact hsucc 0
  · exact hsucc 1

/-- **The perturbation is jointly continuous** on the open upper half-plane over `[0, T₀]`. -/
theorem continuousOn_perturbation (hP : P.Spec) (j : Fin 3) :
    ContinuousOn (fun q : ℝ^2 × ℝ ↦ (S.perturbation P χ ν q.2).component j q.1)
      (upperHalfPlane ×ˢ Icc 0 S.horizon) := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hsub : upperHalfPlane ×ˢ Icc 0 S.horizon ⊆ univ ×ˢ lifeSpan T :=
    prod_mono (subset_univ _) (Icc_subset_lifeSpan hT)
  have hQ : ∀ q ∈ upperHalfPlane ×ˢ Icc 0 S.horizon,
      ContDiffAt ℝ 4 (truncatedProfile P χ ν).1 q.1 ∧
        ContDiffAt ℝ 4 (truncatedProfile P χ ν).2 q.1 :=
    fun q hq ↦ h.contDiffAt_truncatedProfile hP hq.1
  have hsucc : ∀ i : Fin 2, ContinuousOn
      (fun q : ℝ^2 × ℝ ↦ (S.perturbation P χ ν q.2).component i.succ q.1)
      (upperHalfPlane ×ˢ Icc 0 S.horizon) := by
    intro i
    have h₀ : ContinuousOn (fun q : ℝ^2 × ℝ ↦ (∂[i] (truncatedProfile P χ ν).2) q.1)
        (upperHalfPlane ×ˢ Icc 0 S.horizon) := fun q hq ↦
      (((hQ q hq).2.partialDeriv (k := 3) i (by norm_num)).continuousAt.comp
        continuous_fst.continuousAt).continuousWithinAt
    refine (((hA.continuousOn_partialDeriv_temperature i).mono hsub).sub h₀).congr fun q hq ↦ ?_
    exact h.perturbation_component_succ_eq hP hq.2 hq.1 i
  fin_cases j
  · have hω := hA.solution.regularity.vorticity_contDiffOn.continuousOn.mono hsub
    exact hω.sub fun q hq ↦
      ((hQ q hq).1.continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  · exact hsucc 0
  · exact hsucc 1

/-! ### The energy component -/

/-- **The right time derivative of `W₁`**, Part I (6.89): at every `t ∈ (0, T₀)` and every point
of the open upper half-plane, the stopping times included,
`∂ₜ⁺W₁ = ∂ₜW - (∑_m a_m(t) F̄_m + ∑_m ∫₀ᵗ a_m(s) 𝓛F̂_m(t - s) ds + 𝓡(t))` with the modified
coefficients `a_m` of the split. -/
theorem hasDerivWithinAt_remainder (hP : P.Spec) (hE : D.HasWeakEvolution P) {t : ℝ}
    (ht : t ∈ Ioo 0 S.horizon) {x : ℝ^2} (hx : x ∈ upperHalfPlane) (j : Fin 3) :
    HasDerivWithinAt (fun τ ↦ (S.remainder τ).component j x)
      ((S.perturbationTendency t).component j x -
        (D.rangeForcing P (S.coefficient P D χ ν) t + D.linearPart P (S.coefficient P D χ ν) t +
          residualOperator P D (S.coefficient P D χ ν) t).component j x) (Ici t) t := by
  refine ((h.hasDerivAt_perturbation hP ht hx j).hasDerivWithinAt.sub
    (h.split.hasDerivWithinAt_finiteRankPart hE ht.1.le ht.2 j x)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2))]
      with τ hτ
    rw [h.split.eq_sub τ ⟨ht.1.le.trans hτ.1, (mem_Iio.1 hτ.2).le⟩,
      PerturbationState.sub_component, Pi.sub_apply]
    rfl
  · rw [h.split.eq_sub t (Ioo_subset_Icc_self ht), PerturbationState.sub_component, Pi.sub_apply]
    rfl

/-- **`W₁` is jointly continuous** on the open upper half-plane over `[0, T₀]`. -/
theorem continuousOn_remainder (hP : P.Spec) (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) (j : Fin 3) :
    ContinuousOn (fun q : ℝ^2 × ℝ ↦ (S.remainder q.2).component j q.1)
      (upperHalfPlane ×ˢ Icc 0 S.horizon) := by
  refine ((h.continuousOn_perturbation hP j).sub ((h.split.continuousOn_finiteRankPart R hfield
    j).mono (prod_mono (subset_univ _) subset_rfl))).congr fun q hq ↦ ?_
  rw [h.split.eq_sub q.2 hq.2, PerturbationState.sub_component, Pi.sub_apply]
  rfl

end IsSupportedHistory

end SplitHistory

end Euler.BoundaryBlowup
