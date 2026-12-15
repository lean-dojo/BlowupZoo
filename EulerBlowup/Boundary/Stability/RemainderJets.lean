/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.OriginJetEvolution
public import EulerBlowup.Boundary.Stability.JetIdentity
public import EulerBlowup.Boundary.Stability.NonlinearModes
public import EulerBlowup.Boundary.Stability.HistoryRegularity
public import BoussinesqBlowup.Boundary.FiniteRank.JetEvolution
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import BoussinesqBlowup.Boundary.Stability.VelocityModes

/-!
# Vanishing jets of the energy component `W₁` in wall coordinates

## Motivation

The weights of the energy are singular at the origin, and the modes of the split are chosen so
that the second-order jets of the energy component `W₁` vanish there. Do these jets stay zero
along the Euler evolution, whose coefficients are not those of Boussinesq? (step 4 of the Euler
outline, Part I (6.89)-(6.90) and Lemma 4.7; questions `bb-steps` and `bb-euler`)

## The idea

For the split `W = W₁ + Ŵ₂` of a bootstrap history (Part I (6.89)), the second-order jets
`J = (ω_xy(0), η_xy(0), ξ_xx(0))` of `W₁(t)` vanish on the horizon. The jets of the perturbation
`W` are those of the solution minus those of the profile (`tendsto_mixedDeriv_perturbation_omega`,
`tendsto_mixedDeriv_perturbation_eta`), the jets of `Ŵ₂ = ∑_m ∫₀ᵗ b_m F̂_m` are the Duhamel jets of
the modes (`FiniteRankData.SeparatedSolution.remainderJet`), and both evolve:

* the solution by the jet equations at the wall point (`OriginJetEvolution.lean`), with the
  traces `ω_x(0)`, `θ_xx(0)` of the profile;
* the Duhamel sum by the jet equation of the modes,
  `J(Ŵ₂)' = b_strain J(W̄) + b_nl + M J(Ŵ₂) + c_ω(ω̂₂) J(W̄)`
  (`FiniteRankData.SeparatedSolution.hasDerivAt_remainderJet`).

The coefficients of the Euler split are designed for the cancellation: the strain mode carries the
3D strain `u_x(φ₁)(0)` of `ω₁`, and the nonlinear modes carry
`a^E_nl,k = u_x(φ)(0) J_k(W) + J_k(F̄ + (𝓛 - 𝓛_2D) Ŵ₂)`, whose second part is
`J_k(F̄_2D) + d (J_k W̄ + J_k Ŵ₂) + d₂ J_k W̄ + [k = 0] 4 C_l θ̄_xx(0)` by the jet identity of the
residual (`residualJetIdentity_of_certificates`), with `d = u_x(Ψ̄)(0) - c_ω(ω̄)` and
`d₂ = u_x(φ₂)(0) - c_ω(ψ₂)`. The residual `F̄` of the numerical profile is kept: its jets enter
both equations and cancel. The difference `V = J(W) - J(Ŵ₂) = J(W₁)` solves
`V' = (M + d) V`, `M = [[λ₁, 1, 0], [0, λ₂, 0], [0, 0, λ₂]]`, at the times of `(0, T₀)` other
than the stopping times of the modes, and `V(0) = J(W(0)) = 0` for data of finite energy. With
the bound of `d` on the horizon, `V` vanishes
(`PDE.Analysis.Evolution.eqOn_zero_of_norm_deriv_le_off_countable`). The last two nonlinear
directions form one mode (`nonlinearGroup`, Part I, Appendix C.2.1), so both last jets of `Ŵ₂`
are driven by `b_{nl,2}`; their difference solves `V' = λ₂ V` from zero, so they agree, and the
third component of `V` is the second.

The statement proved here is about the total state `A = (ω, ∂ₓθ, ∂ᵧθ)` of the solution:
the jets of `A(t) - Ŵ₂(t)` stay those of the profile `W̄`. Since `W₁ = A - W̄ - Ŵ₂` near the
origin, this is the vanishing of `J(W₁(t))`.

## Main results

* `SplitHistory.IsBootstrapHistory.jets_totalState_sub_finiteRankPart`: the jet words of
  `A(t) - Ŵ₂(t)` at the origin stay `J(W̄)` on `[0, T₀]`, `A = (ω, ∂ₓθ, ∂ᵧθ)` the total state
  (all bootstrap histories with `ν > 0`, all profiles with `P.Spec`, all data and budgets with
  the bundle, with a bound of the strain `u_x(Ψ̄)(0)` on the horizon as a hypothesis).
* `SplitHistory.originJet_perturbation_eq`: the jets of the perturbation `W(t)` are those of the
  solution minus those of the profile (all split histories, for `C²` vorticity and `C³`
  temperature slices).
* `SplitHistory.tendsto_mixedDeriv_perturbation_omega`,
  `SplitHistory.tendsto_mixedDeriv_perturbation_eta`,
  `SplitHistory.tendsto_xxDeriv_perturbation_xi`: the three jets of the perturbation minus a
  `C²` field, as limits from the open upper half-plane.
* `iteratedPartialDeriv_jetWord_totalState_sub`: the jet words of the total state minus a
  field.

## Relations

The jet equations of the solution are `SplitHistory.IsSupportedHistory.hasDerivAt_vorticityXY`,
`SplitHistory.IsBootstrapHistory.hasDerivAt_temperatureXYX` and
`SplitHistory.IsSupportedHistory.traces_eq` (`OriginJetEvolution.lean`). The jet equation of
the Duhamel sum is `FiniteRankData.SeparatedSolution.hasDerivAt_remainderJet`
(`BoussinesqBlowup/Boundary/FiniteRank/JetEvolution.lean`). The jet identity of the residual is
`residualJetIdentity_of_certificates` (`JetIdentity.lean`), with `SplitHistory.residualJet`
(`NonlinearModes.lean`). The uniqueness step is
`PDE.Analysis.Evolution.eqOn_zero_of_norm_deriv_le_off_countable` of PDEAtlas.

`EnergyRegularity.lean` uses `jets_totalState_sub_finiteRankPart` for the continuity of the
energy, and `EnergyRegularity.lean` and `JetScalars.lean` use
`SplitHistory.originJet_perturbation_eq`.

## What stays open

The bound of the 3D strain of the profile stream on the horizon is a hypothesis of
`jets_totalState_sub_finiteRankPart`; `EnergyRegularity.lean` supplies it above a threshold.
`P.Spec` and the bundle are hypotheses.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.73), (6.89)-(6.90), Lemma 4.7.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common PDE.Analysis
open Boussinesq.HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

namespace SplitHistory

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ} {ν ν₂ δ : ℝ}

/-! ### The jets of the perturbation and of the finite-rank part -/

/-- **The vorticity jet of the perturbation minus a `C²` field** `g`:
`∂ₓ∂ᵧ(ω - ω̄₀ - g) → ω_xy(t, 0) - ω̄_xy(0) - g_xy(0)` from the open upper half-plane. -/
theorem tendsto_mixedDeriv_perturbation_omega (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) {t : ℝ} (hω : ContDiff ℝ 2 fun y ↦ S.sol.vorticity y t) {g : ℝ^2 → ℝ}
    (hg : ContDiff ℝ 2 g) :
    Tendsto (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun x ↦ (S.perturbation P χ ν t).omega x - g x))
      (𝓝[upperHalfPlane] 0)
      (𝓝 ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ S.sol.vorticity y t)) 0 -
        mixedDerivAtOrigin P.vorticity - (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] g)) 0)) := by
  have hf : ContDiff ℝ 2 fun y ↦ S.sol.vorticity y t - g y := hω.sub hg
  have h1 := Boussinesq.tendsto_iteratedPartialDeriv_of_contDiff hf [0, 1] (by norm_num)
  have h := tendsto_mixedDeriv_sub 1 0 (f := fun y ↦ S.sol.vorticity y t - g y)
    (g := P.vorticity) (Eventually.of_forall fun y ↦ hf.contDiffAt)
    (hP.oddVorticity.smooth.mono (by norm_num)).eventually_contDiffAt h1
    hP.tendsto_mixedDeriv_vorticity
  have hval : iteratedPartialDeriv [0, 1] (fun y ↦ S.sol.vorticity y t - g y) 0 =
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ S.sol.vorticity y t)) 0 -
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] g)) 0 :=
    secondPartialDeriv_sub 0 1 hω.contDiffAt hg.contDiffAt
  rw [hval] at h
  have h' : Tendsto (∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
      fun x ↦ (S.sol.vorticity x t - g x) - P.vorticity x)) (𝓝[upperHalfPlane] 0)
      (𝓝 ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ S.sol.vorticity y t)) 0 -
        mixedDerivAtOrigin P.vorticity - (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] g)) 0)) := by
    convert h using 2
    ring
  refine tendsto_mixedDeriv_congr_ball hν (fun x hx ↦ ?_) 1 0 h'
  change S.sol.vorticity x t - (truncatedProfile P χ ν).1 x - g x =
    S.sol.vorticity x t - g x - P.vorticity x
  rw [truncatedProfile_fst_eq hχ hν (mem_ball_zero_iff.1 hx.2).le]
  ring

/-- **The `η` jet of the perturbation minus a `C²` field** `g`:
`∂ₓ∂ᵧ(η - g) → θ_xyx(t, 0) - θ̄_xyx(0) - g_xy(0)` from the open upper half-plane. -/
theorem tendsto_mixedDeriv_perturbation_eta (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) {t : ℝ} (hθ : ContDiff ℝ 3 fun y ↦ S.sol.temperature y t) {g : ℝ^2 → ℝ}
    (hg : ContDiff ℝ 2 g) :
    Tendsto (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun x ↦ (S.perturbation P χ ν t).eta x - g x))
      (𝓝[upperHalfPlane] 0)
      (𝓝 ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 -
        mixedDerivAtOrigin P.state.eta - (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] g)) 0)) := by
  have hθx : ContDiff ℝ 2 (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) :=
    hθ.partialDeriv (k := 2) 0 (by norm_num)
  have hf : ContDiff ℝ 2 fun y ↦ (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) y - g y :=
    hθx.sub hg
  have h1 := Boussinesq.tendsto_iteratedPartialDeriv_of_contDiff hf [0, 1] (by norm_num)
  have h := tendsto_mixedDeriv_sub 1 0
    (f := fun y ↦ (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) y - g y)
    (g := ∂[(0 : Fin 2)] P.temperature) (Eventually.of_forall fun y ↦ hf.contDiffAt)
    ((hP.evenTemperature.smooth.partialDeriv 0).mono (by norm_num)).eventually_contDiffAt h1
    hP.tendsto_mixedDeriv_eta
  have hval : iteratedPartialDeriv [0, 1]
      (fun y ↦ (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) y - g y) 0 =
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 -
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] g)) 0 :=
    secondPartialDeriv_sub 0 1 hθx.contDiffAt hg.contDiffAt
  rw [hval] at h
  have h' : Tendsto (∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
      fun x ↦ ((∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) x - g x) -
        (∂[(0 : Fin 2)] P.temperature) x)) (𝓝[upperHalfPlane] 0)
      (𝓝 ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 -
        mixedDerivAtOrigin P.state.eta - (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] g)) 0)) := by
    convert h using 2
    ring
  refine tendsto_mixedDeriv_congr_ball hν (fun x hx ↦ ?_) 1 0 h'
  · have hxU : x ∈ upperHalfPlane := hx.1
    have he := PerturbationState.ofScalars_eta_eqOn
      (fun y ↦ S.sol.vorticity y t - (truncatedProfile P χ ν).1 y)
      (fun y ↦ S.sol.temperature y t - (truncatedProfile P χ ν).2 y) hxU
    change (S.perturbation P χ ν t).eta x - g x = _
    rw [show (S.perturbation P χ ν t).eta x = _ from he]
    -- near `x` the truncated temperature is `m_ν + θ̄`
    have hball : ball (0 : ℝ^2) ν ∈ 𝓝 x := isOpen_ball.mem_nhds hx.2
    have hev : (fun y ↦ S.sol.temperature y t - (truncatedProfile P χ ν).2 y) =ᶠ[𝓝 x]
        fun y ↦ S.sol.temperature y t - (truncationLevel P ν + P.temperature y) := by
      filter_upwards [hball] with y hy
      rw [truncatedProfile_snd_eq hχ hν (mem_ball_zero_iff.1 hy).le]
    have hPd : DifferentiableAt ℝ P.temperature x :=
      (hP.evenTemperature.smooth.differentiableAt [] (by norm_num) hxU)
    rw [(hev.partialDeriv 0).eq_of_nhds]
    rw [partialDeriv_sub (f := fun y ↦ S.sol.temperature y t)
      (g := fun y ↦ truncationLevel P ν + P.temperature y) ((hθ.differentiable (by norm_num)) x)
      ((differentiableAt_const _).fun_add hPd),
      partialDeriv_add (f := fun _ ↦ truncationLevel P ν) (g := P.temperature)
        (differentiableAt_const _) hPd]
    have hc0 : (∂[(0 : Fin 2)] fun _ : ℝ^2 ↦ truncationLevel P ν) x = 0 := by
      simp [PDE.partialDeriv]
    rw [hc0]
    ring

/-- **The `ξ` jet of the perturbation minus a `C²` field** `g`:
`∂ₓ²(ξ - g) → θ_xyx(t, 0) - θ̄_xyx(0) - g_xx(0)` from the open upper half-plane. -/
theorem tendsto_xxDeriv_perturbation_xi (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) {t : ℝ} (hθ : ContDiff ℝ 3 fun y ↦ S.sol.temperature y t) {g : ℝ^2 → ℝ}
    (hg : ContDiff ℝ 2 g) :
    Tendsto (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] fun x ↦ (S.perturbation P χ ν t).xi x - g x))
      (𝓝[upperHalfPlane] 0)
      (𝓝 ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 -
        mixedDerivAtOrigin P.state.eta - (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] g)) 0)) := by
  have hθy : ContDiff ℝ 2 (∂[(1 : Fin 2)] fun y ↦ S.sol.temperature y t) :=
    hθ.partialDeriv (k := 2) 1 (by norm_num)
  have hf : ContDiff ℝ 2 fun y ↦ (∂[(1 : Fin 2)] fun y ↦ S.sol.temperature y t) y - g y :=
    hθy.sub hg
  have h1 := Boussinesq.tendsto_iteratedPartialDeriv_of_contDiff hf [0, 0] (by norm_num)
  have hlim : Tendsto (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P.temperature)))
      (𝓝[upperHalfPlane] 0) (𝓝 (mixedDerivAtOrigin P.state.eta)) := by
    have h := tendsto_originLimit (hP.evenTemperature.smooth.partialDeriv 1 |>.exists_tendsto
      [0, 0] (by norm_num))
    rw [← hP.xxDerivAtOrigin_state_xi, xxDerivAtOrigin_congr P.state_xi_eqOn]
    exact h
  have h := tendsto_mixedDeriv_sub 0 0
    (f := fun y ↦ (∂[(1 : Fin 2)] fun y ↦ S.sol.temperature y t) y - g y)
    (g := ∂[(1 : Fin 2)] P.temperature) (Eventually.of_forall fun y ↦ hf.contDiffAt)
    ((hP.evenTemperature.smooth.partialDeriv 1).mono (by norm_num)).eventually_contDiffAt h1
    hlim
  have hcomm : (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0
      = (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 := by
    have e1 : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ S.sol.temperature y t)) =
        ∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) := by
      funext z
      exact partialDeriv_partialDeriv_comm 0 1 (hθ.of_le (by norm_num)) z
    rw [e1]
  have hval : iteratedPartialDeriv [0, 0]
      (fun y ↦ (∂[(1 : Fin 2)] fun y ↦ S.sol.temperature y t) y - g y) 0 =
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 -
        (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] g)) 0 := by
    rw [← hcomm]
    exact secondPartialDeriv_sub 0 0 hθy.contDiffAt hg.contDiffAt
  rw [hval] at h
  have h' : Tendsto (∂[(0 : Fin 2)] (∂[(0 : Fin 2)]
      fun x ↦ ((∂[(1 : Fin 2)] fun y ↦ S.sol.temperature y t) x - g x) -
        (∂[(1 : Fin 2)] P.temperature) x)) (𝓝[upperHalfPlane] 0)
      (𝓝 ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 -
        mixedDerivAtOrigin P.state.eta - (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] g)) 0)) := by
    convert h using 2
    ring
  refine tendsto_mixedDeriv_congr_ball hν (fun x hx ↦ ?_) 0 0 h'
  · have hxU : x ∈ upperHalfPlane := hx.1
    have he := PerturbationState.ofScalars_xi_eqOn
      (fun y ↦ S.sol.vorticity y t - (truncatedProfile P χ ν).1 y)
      (fun y ↦ S.sol.temperature y t - (truncatedProfile P χ ν).2 y) hxU
    change (S.perturbation P χ ν t).xi x - g x = _
    rw [show (S.perturbation P χ ν t).xi x = _ from he]
    have hball : ball (0 : ℝ^2) ν ∈ 𝓝 x := isOpen_ball.mem_nhds hx.2
    have hev : (fun y ↦ S.sol.temperature y t - (truncatedProfile P χ ν).2 y) =ᶠ[𝓝 x]
        fun y ↦ S.sol.temperature y t - (truncationLevel P ν + P.temperature y) := by
      filter_upwards [hball] with y hy
      rw [truncatedProfile_snd_eq hχ hν (mem_ball_zero_iff.1 hy).le]
    have hPd : DifferentiableAt ℝ P.temperature x :=
      (hP.evenTemperature.smooth.differentiableAt [] (by norm_num) hxU)
    rw [(hev.partialDeriv 1).eq_of_nhds]
    rw [partialDeriv_sub (f := fun y ↦ S.sol.temperature y t)
      (g := fun y ↦ truncationLevel P ν + P.temperature y) ((hθ.differentiable (by norm_num)) x)
      ((differentiableAt_const _).fun_add hPd),
      partialDeriv_add (f := fun _ ↦ truncationLevel P ν) (g := P.temperature)
        (differentiableAt_const _) hPd]
    have hc0 : (∂[(1 : Fin 2)] fun _ : ℝ^2 ↦ truncationLevel P ν) x = 0 := by
      simp [PDE.partialDeriv]
    rw [hc0]
    ring

/-- **The jet words of the total state minus a field**: for `A = (ω, ∂ₓθ, ∂ᵧθ)` with `C²`
vorticity and `C³` temperature slices and a `C²` field `G`, the jet words
`(xy, xy, xx)` of `A_j - G` at the origin are `(ω_xy, θ_xyx, θ_xyx)(0)` minus those of `G`. -/
theorem _root_.Boussinesq.BoundaryBlowup.iteratedPartialDeriv_jetWord_totalState_sub
    {sol : VorticityStreamFields} {t : ℝ} (hω : ContDiff ℝ 2 fun y ↦ sol.vorticity y t)
    (hθ : ContDiff ℝ 3 fun y ↦ sol.temperature y t) {G : ℝ^2 → ℝ} (hG : ContDiff ℝ 2 G)
    (j : Fin 3) :
    iteratedPartialDeriv (jetWord j) (fun y ↦ (totalState sol t).component j y - G y) 0 =
      ![(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ sol.vorticity y t)) 0,
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ sol.temperature y t))) 0,
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ sol.temperature y t))) 0] j -
        iteratedPartialDeriv (jetWord j) G 0 := by
  have hA : ContDiff ℝ 2 ((totalState sol t).component j) := by
    fin_cases j
    · exact hω
    · exact hθ.partialDeriv 0
    · exact hθ.partialDeriv 1
  have hlen : (jetWord j).length = 2 := by fin_cases j <;> rfl
  have e := congrFun (iteratedPartialDeriv_sub_of_contDiff (jetWord j)
    (f := (totalState sol t).component j) (g := G) (by rw [hlen]; exact hA)
    (by rw [hlen]; exact hG)) 0
  refine e.trans ?_
  congr 1
  have hc := partialDeriv_partialDeriv_comm_of_contDiff (0 : Fin 2) 1
    (hθ.of_le (by norm_num) : ContDiff ℝ 2 fun y ↦ sol.temperature y t)
  fin_cases j
  · rfl
  · rfl
  · exact congrArg (fun f : ℝ^2 → ℝ ↦ (∂[(0 : Fin 2)] f) 0) hc

/-- **The jets of the perturbation** of a split history are those of the solution minus those of
the profile: `J(W(t)) = (ω_xy(t, 0) - ω̄_xy(0), θ_xyx(t, 0) - η̄_xy(0), θ_xyx(t, 0) - η̄_xy(0))`
for `C²` vorticity and `C³` temperature slices. -/
theorem originJet_perturbation_eq (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 0 < ν) {t : ℝ}
    (hω : ContDiff ℝ 2 fun y ↦ S.sol.vorticity y t)
    (hθ : ContDiff ℝ 3 fun y ↦ S.sol.temperature y t) :
    (S.perturbation P χ ν t).originJet 0 =
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ S.sol.vorticity y t)) 0 -
          mixedDerivAtOrigin P.vorticity ∧
      (S.perturbation P χ ν t).originJet 1 =
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 -
          mixedDerivAtOrigin P.state.eta ∧
      (S.perturbation P χ ν t).originJet 2 =
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t))) 0 -
          mixedDerivAtOrigin P.state.eta := by
  have e0 := tendsto_mixedDeriv_perturbation_omega (S := S) hP hχ hν hω (g := fun _ ↦ 0)
    contDiff_const
  have e1 := tendsto_mixedDeriv_perturbation_eta (S := S) hP hχ hν hθ (g := fun _ ↦ 0)
    contDiff_const
  have e2 := tendsto_xxDeriv_perturbation_xi (S := S) hP hχ hν hθ (g := fun _ ↦ 0)
    contDiff_const
  simp only [sub_zero] at e0 e1 e2
  have z : ∀ i j : Fin 2, (∂[i] (∂[j] fun _ : ℝ^2 ↦ (0 : ℝ))) 0 = 0 := fun i j ↦ by
    have h0 : (∂[j] fun _ : ℝ^2 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      funext x
      simp [PDE.partialDeriv]
    rw [h0]
    simp [PDE.partialDeriv]
  rw [z, sub_zero] at e0 e1 e2
  exact ⟨originLimit_eq_of_tendsto e0, originLimit_eq_of_tendsto e1,
    originLimit_eq_of_tendsto e2⟩

/-! ### The jets of `W₁` -/

namespace IsBootstrapHistory

variable {B : Budgets D}

/-- **The jets of the perturbation vanish at time zero**: the finite modified energy of the data
forces `J₀(W(0)) = J₁(W(0)) = 0`. -/
private theorem originJet_perturbation_zero_eq_zero (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hE0 : modifiedEnergy ν (S.perturbation P χ ν 0) < ⊤)
    (hω : ContDiff ℝ 2 fun y ↦ S.sol.vorticity y 0)
    (hθ : ContDiff ℝ 3 fun y ↦ S.sol.temperature y 0) :
    (S.perturbation P χ ν 0).originJet 0 = 0 ∧ (S.perturbation P χ ν 0).originJet 1 = 0 := by
  have hw0 : weightedNorm (S.perturbation P χ ν 0).omega (decayWeight 0) < ⊤ :=
    (weightedNorm_le_modifiedEnergy (ν := ν) (S.perturbation P χ ν 0) 0).trans_lt hE0
  have hw1 : weightedNorm (S.perturbation P χ ν 0).eta (decayWeight 1) < ⊤ :=
    (weightedNorm_le_modifiedEnergy (ν := ν) (S.perturbation P χ ν 0) 1).trans_lt hE0
  have hs0 : IsSmoothToBoundary 2 (S.perturbation P χ ν 0).omega :=
    (IsSmoothToBoundary.of_contDiff hω).sub
      ((isSmoothToBoundary_truncatedProfile_fst hP hχ hν).mono (by norm_num))
  have hΘ : IsSmoothToBoundary 3
      (fun x ↦ S.sol.temperature x 0 - (truncatedProfile P χ ν).2 x) :=
    (IsSmoothToBoundary.of_contDiff hθ).sub
      ((isSmoothToBoundary_truncatedProfile_snd hP hχ hν).mono (by norm_num))
  have hs1 : IsSmoothToBoundary 2 (S.perturbation P χ ν 0).eta :=
    (hΘ.partialDeriv 0).congr (PerturbationState.ofScalars_eta_eqOn _ _).symm
  obtain ⟨-, -, j0⟩ := hs0.tendsto_jets_of_isLittleO_quadrant
    (isLittleO_sq_of_weightedNorm_lt_top 0 hw0)
  obtain ⟨-, -, j1⟩ := hs1.tendsto_jets_of_isLittleO_quadrant
    (isLittleO_sq_of_weightedNorm_lt_top 1 hw1)
  exact ⟨originLimit_eq_of_tendsto (j0 1 0), originLimit_eq_of_tendsto (j1 1 0)⟩

/-- **The jets of the residual of the profile** at the origin, from `P.Spec`. -/
private theorem residual_originJet_eq (hP : P.Spec) :
    P.residual.originJet 0 = (P.vorticityRate - 2 * P.spatialRate) *
        mixedDerivAtOrigin P.vorticity - xDerivAtOrigin P.vorticity ^ 2 +
        mixedDerivAtOrigin P.state.eta ∧
      P.residual.originJet 1 = (2 * P.vorticityRate - 2 * P.spatialRate -
          originLimit (P.velocityDeriv 0 0)) * mixedDerivAtOrigin P.state.eta -
        2 * xDerivAtOrigin P.vorticity * xxDerivAtOrigin P.temperature :=
  ⟨originLimit_eq_of_tendsto hP.tendsto_mixedDeriv_residual_omega,
    originLimit_eq_of_tendsto hP.tendsto_mixedDeriv_residual_eta⟩

/-- **The strain of the mode stream** along a bootstrap history is the strain at the origin of
the Duhamel sum `Ŵ₂(t)` of the split. -/
private theorem streamStrain_modeStream_eq (h : S.IsBootstrapHistory P D χ ν ν₂ δ)
    (C : Certificates P D B) {s : ℝ} (hsI : s ∈ Icc 0 S.horizon) :
    streamStrain (S.modeStream s) =
      strainAtOrigin (D.duhamelSum (S.coefficient P D χ ν) s).omega := by
  have hGW : S.perturbation P χ ν s - S.remainder s = D.duhamelSum (S.coefficient P D χ ν) s := by
    rw [h.split.eq_sub s hsI, sub_sub_cancel]
    rfl
  have hψ := h.split.modeStream s hsI
  rw [hGW] at hψ
  have hL0 : 0 < 2 * max B.spaceTime.support 0 + 1 := by
    have := le_max_right B.spaceTime.support 0; linarith
  exact hψ.streamStrain_eq_of_eq_zero (C.contDiff_duhamelSum_component hsI.1
    (fun m ↦ (h.split.continuousOn_coefficient m).mono (Icc_subset_Icc_right hsI.2)) 0
      |>.of_le (by norm_num))
    (FiniteRankData.isTangentiallyOdd_duhamelSum_omega hsI.1 fun m τ hτ ↦
      (C.spaceTime.odd m τ hτ).1) hL0
    fun x hx hxL ↦ C.duhamelSum_component_eq_zero_of_lt_norm hsI.1 0 hx hxL

/-- The jet `J_j` of a state whose component `j` is a `C³` field `G` is the derivative of `G` along
the jet word at the origin. -/
private theorem originJet_eq_of_component_eq {W : PerturbationState} {G : ℝ^2 → ℝ} {j : Fin 3}
    (hGc : ContDiff ℝ 3 G) (hcomp : W.component j = G) :
    W.originJet j = iteratedPartialDeriv (jetWord j) G 0 := by
  have hl := Boussinesq.tendsto_iteratedPartialDeriv_of_contDiff hGc (jetWord j)
    (by simp [jetWord_length])
  fin_cases j
  · change mixedDerivAtOrigin W.omega = _
    rw [show W.omega = G from hcomp]
    exact originLimit_eq_of_tendsto hl
  · change mixedDerivAtOrigin W.eta = _
    rw [show W.eta = G from hcomp]
    exact originLimit_eq_of_tendsto hl
  · change xxDerivAtOrigin W.xi = _
    rw [show W.xi = G from hcomp]
    exact originLimit_eq_of_tendsto hl

/-- `|a + (r - u)| ≤ L` for `|r| ≤ K` and `|a| + K + |u| ≤ L`. -/
private theorem abs_add_sub_le_of_abs_le {a r u K L : ℝ} (hr : |r| ≤ K)
    (hL : |a| + K + |u| ≤ L) : |a + (r - u)| ≤ L :=
  ((abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))).trans (by linarith)

/-- **The jets of `A - Ŵ₂` stay those of the profile**, the dynamic part of Part I, Lemma 4.7,
for the 3D Euler split (6.89): along a bootstrap history with `ν > 0`, under `P.Spec` and the
bundle, and with a bound of the 3D strain `u_x(Ψ̄)(0)` of the profile stream on the horizon, the
jet words `(xy, xy, xx)` of `A_j(t) - Ŵ₂(t)_j` at the origin are the jets `J_j(W̄)` of the
profile for all `t ∈ [0, T₀]`, `A = (ω, ∂ₓθ, ∂ᵧθ)` the total state of the solution. It says that
the second-order jets of `W₁` stay zero, which the weights of the energy need. Proof: the
difference `V` of the jets solves `V' = (M + d) V` off the stopping times of the modes, with
`V(0) = 0`, and a linear equation with a bounded coefficient has only the zero solution from
zero. -/
theorem jets_totalState_sub_finiteRankPart (h : S.IsBootstrapHistory P D χ ν ν₂ δ)
    (hP : P.Spec) (C : Certificates P D B) (hν : 0 < ν)
    (hd : ∃ K, ∀ t ∈ Icc 0 S.horizon, |rescaledStrain (S.scale t) (S.profileStream t)| ≤ K) :
    ∀ t ∈ Icc 0 S.horizon, ∀ j, iteratedPartialDeriv (jetWord j)
      (fun y ↦ (totalState S.sol t).component j y -
        (S.finiteRankPart P D χ ν t).component j y) 0 = P.state.originJet j := by
  obtain ⟨_, kk, _, _, _, T, hA, hT⟩ := h.admissible
  have hχ := hA.cutoff
  have hsub := Icc_subset_lifeSpan hT
  have hk := hA.order
  obtain ⟨R, hfield, hcoef, hstrain, hstream⟩ := C.separated.exists_separated
  have hrange := hP.originJet_modeRange_eq_zero (C.approximation hP)
  have hT₀ := h.horizon_nonneg
  set b := S.coefficient P D χ ν with hbdef
  have hb : ∀ m, ContinuousOn (b m) (Icc 0 S.horizon) := h.split.continuousOn_coefficient
  have hbt : ∀ t ∈ Icc 0 S.horizon, ∀ m, ContinuousOn (b m) (Icc 0 t) := fun t ht m ↦
    (hb m).mono (Icc_subset_Icc_right ht.2)
  have hω : ∀ s ∈ Icc 0 S.horizon, ContDiff ℝ 3 (fun y ↦ S.sol.vorticity y s) := fun s hs ↦
    ((hA.slices s (hsub hs)).1.1).of_le (by exact_mod_cast (by omega))
  have hθ : ∀ s ∈ Icc 0 S.horizon, ContDiff ℝ 4 (fun y ↦ S.sol.temperature y s) := fun s hs ↦
    ((hA.slices s (hsub hs)).2.1).of_le (by exact_mod_cast (by omega))
  -- the finite-rank part
  have hGc : ∀ s j, ContDiff ℝ 3 (R.remainderField b s j) := fun s j ↦
    R.contDiff_remainderField hfield b s j
  have hG : ∀ s ∈ Icc 0 S.horizon, ∀ j,
      (S.finiteRankPart P D χ ν s).component j = R.remainderField b s j :=
    fun s hs j ↦ R.duhamelSum_component_eq hs.1 (hbt s hs) j
  -- the unknowns
  obtain ⟨hr0, hr1⟩ := residual_originJet_eq hP
  set a := mixedDerivAtOrigin P.vorticity with ha
  set c := mixedDerivAtOrigin P.state.eta with hc
  set X : ℝ → ℝ := fun s ↦ (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun y ↦ S.sol.vorticity y s)) 0
    with hX
  set Y : ℝ → ℝ := fun s ↦
    (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y s))) 0 with hY
  set U₀ : ℝ → ℝ := fun s ↦ X s - a - R.remainderJet b 0 s with hU₀
  set U₁ : ℝ → ℝ := fun s ↦ Y s - c - R.remainderJet b 1 s with hU₁
  -- the jets of `W` and of `Ŵ₂`
  have hWjet : ∀ s ∈ Icc 0 S.horizon,
      (S.perturbation P χ ν s).originJet 0 = X s - a ∧
      (S.perturbation P χ ν s).originJet 1 = Y s - c ∧
      (S.perturbation P χ ν s).originJet 2 = Y s - c := fun s hs ↦
    originJet_perturbation_eq hP hχ hν ((hω s hs).of_le (by norm_num))
      ((hθ s hs).of_le (by norm_num))
  have hGjet : ∀ s ∈ Icc 0 S.horizon, ∀ j,
      (S.finiteRankPart P D χ ν s).originJet j = R.remainderJet b j s := fun s hs j ↦
    originJet_eq_of_component_eq (hGc s j) (hG s hs j)
  -- the values at time zero: the finite energy of the data
  have h0I : (0 : ℝ) ∈ Icc 0 S.horizon := ⟨le_rfl, hT₀⟩
  have hE0 : modifiedEnergy ν (S.perturbation P χ ν 0) < ⊤ :=
    hA.energy_lt.trans ENNReal.ofReal_lt_top
  have hW0 := originJet_perturbation_zero_eq_zero hP hχ hν hE0 ((hω 0 h0I).of_le (by norm_num))
    ((hθ 0 h0I).of_le (by norm_num))
  obtain ⟨hX0, hY0, -⟩ := hWjet 0 h0I
  have hU₀0 : U₀ 0 = 0 := by
    simp only [hU₀, remainderJet_zero R b, sub_zero]; rw [← hX0]; exact hW0.1
  have hU₁0 : U₁ 0 = 0 := by
    simp only [hU₁, remainderJet_zero R b, sub_zero]; rw [← hY0]; exact hW0.2
  -- continuity on the horizon
  have hXc : ContinuousOn X (Icc 0 S.horizon) :=
    IsSmoothFamilyOn.continuousOn_iteratedPartialDeriv_apply [0, 1]
      ((hA.isSmoothFamilyOn_vorticity.mono_set hsub).mono (by norm_num)) 0
  have hYc : ContinuousOn Y (Icc 0 S.horizon) :=
    IsSmoothFamilyOn.continuousOn_iteratedPartialDeriv_apply [0, 1, 0]
      ((hA.isSmoothFamilyOn_temperature.mono_set hsub).mono (by norm_num)) 0
  have hZc0 : ContinuousOn (R.remainderJet b 0) (Icc 0 S.horizon) :=
    continuousOn_partialDeriv_partialDeriv_remainderField R hfield hb 0 0 1
  have hZc1 : ContinuousOn (R.remainderJet b 1) (Icc 0 S.horizon) :=
    continuousOn_partialDeriv_partialDeriv_remainderField R hfield hb 1 0 1
  have hZc2 : ContinuousOn (R.remainderJet b 2) (Icc 0 S.horizon) :=
    continuousOn_partialDeriv_partialDeriv_remainderField R hfield hb 2 0 0
  -- the last two jets of `Ŵ₂` solve the same equation from zero, so their difference solves
  -- `V' = λ₂ V` and vanishes
  have hZ21 : EqOn (R.remainderJet b 2) (R.remainderJet b 1) (Icc 0 S.horizon) := by
    intro s hs
    have hV := PDE.Analysis.Evolution.eqOn_zero_of_norm_deriv_le_off_countable (E := ℝ)
      (K := ‖P.jetRateTheta‖) (Set.countable_range D.stoppingTime) (hZc2.sub hZc1)
      (by simp only [Pi.sub_apply, remainderJet_zero R b, sub_self]) fun τ hτ ↦ by
        have hτT : ∀ m, τ ≠ D.stoppingTime m := fun m he ↦ hτ.2 ⟨m, he.symm⟩
        obtain ⟨-, hZ1, hZ2⟩ := R.hasDerivAt_remainderJet hP C.spaceTime hcoef hfield hstrain
          hstream hrange hb hτ.1 hτT
        simp only [nonlinearGroup_one, nonlinearGroup_two] at hZ1 hZ2
        exact ⟨P.jetRateTheta * (R.remainderJet b 2 τ - R.remainderJet b 1 τ),
          (hZ2.sub hZ1).congr_deriv (by ring), (norm_mul _ _).le⟩
    exact sub_eq_zero.mp (hV hs)
  -- the equations at the times of `(0, T₀)` other than the stopping times
  obtain ⟨K, hK⟩ := hd
  set ux := strainAtOrigin P.vorticity with hux
  set L := |P.jetRateOmega| + |P.jetRateTheta| + K + |ux| + 1 with hL
  have hδ := h.toIsSupportedHistory.delta_pos
  have hmin : 0 < min ν δ⁻¹ := lt_min hν (inv_pos.2 hδ)
  have hδmin : δ ≤ (min ν δ⁻¹)⁻¹ := by
    have := inv_anti₀ hmin (min_le_right ν δ⁻¹)
    rwa [inv_inv] at this
  have hRJ := residualJetIdentity_of_certificates hP C (χ := χ) (ν₂ := ν₂) hmin ν
    (min_le_left _ _) δ hδmin S h.toIsSupportedHistory
  have key : ∀ s ∈ Ioo 0 S.horizon \ Set.range D.stoppingTime,
      HasDerivAt U₀ ((P.jetRateOmega + (rescaledStrain (S.scale s) (S.profileStream s) - ux)) *
          U₀ s + U₁ s) s ∧
        HasDerivAt U₁ ((P.jetRateTheta + (rescaledStrain (S.scale s) (S.profileStream s) - ux))
          * U₁ s) s := by
    intro s hs
    have hsI : s ∈ Icc 0 S.horizon := Ioo_subset_Icc_self hs.1
    have hsL := hsub hsI
    have htT : ∀ m, s ≠ D.stoppingTime m := fun m he ↦ hs.2 ⟨m, he.symm⟩
    have hXd := h.toIsSupportedHistory.hasDerivAt_vorticityXY hs.1
    have hYd := h.hasDerivAt_temperatureXYX hν hs.1
    obtain ⟨hZ0, hZ1, -⟩ := R.hasDerivAt_remainderJet hP C.spaceTime hcoef hfield hstrain
      hstream hrange hb hs.1 htT
    obtain ⟨tr1, tr2⟩ := h.toIsSupportedHistory.traces_eq hP hν hsI
    obtain ⟨-, -, hcω, hcθ⟩ := hA.solution.normalization s hsL
    have hcl : S.cl s = P.spatialRate := hA.spatialRate s hsL
    -- the strains
    set c₀ := S.scale s with hc₀
    have hφsol := hA.solution.stream s hsL
    have hΨ := hA.profileStream s hsL
    have hφ : IsRescaledStream c₀ (S.perturbation P χ ν s).omega (S.stream s) :=
      hφsol.sub hΨ
    have hφ₁ := h.split.remainderStream s hsI
    have etot : rescaledStrain c₀ (S.stream s) =
        rescaledStrain c₀ (fun q ↦ S.sol.streamFunction q s) -
          rescaledStrain c₀ (S.profileStream s) := rescaledStrain_sub hφsol hΨ
    have eφ₂ : rescaledStrain c₀ (fun x ↦ S.stream s x - S.remainderStream s x) =
        rescaledStrain c₀ (S.stream s) - rescaledStrain c₀ (S.remainderStream s) :=
      rescaledStrain_sub hφ hφ₁
    have eψ₂ : streamStrain (S.modeStream s) = strainAtOrigin (D.duhamelSum b s).omega :=
      streamStrain_modeStream_eq h C hsI
    -- the coefficients of the split
    have hb0 : b (.inl none) s = rescaledStrain c₀ (S.remainderStream s) := rfl
    have hbk : ∀ k : Fin 2, b (.inr k) s = rescaledStrain c₀ (S.stream s) *
        (S.perturbation P χ ν s).originJet k.castSucc + S.residualJet P χ ν k.castSucc s :=
      fun k ↦ rfl
    have hres : ∀ k, S.residualJet P χ ν k s = P.residual.originJet k +
        ((rescaledStrain c₀ (S.profileStream s) - ux) *
            (P.state.originJet k + (S.finiteRankPart P D χ ν s).originJet k) +
          (rescaledStrain c₀ (fun x ↦ S.stream s x - S.remainderStream s x) -
              streamStrain (S.modeStream s)) * P.state.originJet k +
          if k = 0 then 4 * c₀ * xxDerivAtOrigin P.temperature else 0) := fun k ↦ by
      rw [← hRJ s hsI k]
      ring
    -- the jets of the profile and of its residual
    have hs0 : P.state.originJet 0 = a := rfl
    have hs1 : P.state.originJet 1 = c := rfl
    have hvR : P.vorticityRate = P.spatialRate / 2 + originLimit (P.velocityDeriv 0 0) := rfl
    have hux' : originLimit (P.velocityDeriv 0 0) = ux := hP.strain_eq
    obtain ⟨hW0', hW1', -⟩ := hWjet s hsI
    have hG0 := hGjet s hsI 0
    have hG1 := hGjet s hsI 1
    have hcω' : S.cω s = S.cl s / 2 + rescaledStrain c₀ (fun q ↦ S.sol.streamFunction q s) :=
      hcω
    simp only [nonlinearGroup_zero, nonlinearGroup_one] at hZ0 hZ1
    have d₁ : HasDerivAt U₁ ((P.jetRateTheta + (rescaledStrain c₀ (S.profileStream s) - ux)) *
        U₁ s) s := by
      simp only [FrozenProfile.jetRateTheta] at hZ1 ⊢
      refine ((hYd.sub_const c).sub hZ1).congr_deriv ?_
      have e : (if (1 : Fin 3) = 0 then 4 * c₀ * xxDerivAtOrigin P.temperature else 0) = 0 := by
        simp
      rw [tr1, tr2, hb0, hbk, Fin.castSucc_one, hres, e, hs1, hW1', hG1, hr1, eφ₂, eψ₂, etot, hcθ,
        hcω', hcl, hvR, hux']
      simp only [hU₁]
      ring
    refine ⟨?_, d₁⟩
    · simp only [FrozenProfile.jetRateOmega] at hZ0 ⊢
      refine ((hXd.sub_const a).sub hZ0).congr_deriv ?_
      have e : (if (0 : Fin 3) = 0 then 4 * c₀ * xxDerivAtOrigin P.temperature else 0) =
          4 * c₀ * xxDerivAtOrigin P.temperature := by simp
      rw [tr1, tr2, hb0, hbk, Fin.castSucc_zero, hres, e, hs0, hW0', hG0, hr0, eφ₂, eψ₂, etot,
        hcω', hcl, hvR, hux']
      simp only [hU₀, hU₁]
      ring
  -- the bounded coefficients
  have hcoefθ : ∀ s ∈ Ioo 0 S.horizon,
      |P.jetRateTheta + (rescaledStrain (S.scale s) (S.profileStream s) - ux)| ≤ L := fun s hs ↦
    abs_add_sub_le_of_abs_le (hK s (Ioo_subset_Icc_self hs))
      (by rw [hL]; linarith [abs_nonneg P.jetRateOmega])
  have hcoefω : ∀ s ∈ Ioo 0 S.horizon,
      |P.jetRateOmega + (rescaledStrain (S.scale s) (S.profileStream s) - ux)| ≤ L := fun s hs ↦
    abs_add_sub_le_of_abs_le (hK s (Ioo_subset_Icc_self hs))
      (by rw [hL]; linarith [abs_nonneg P.jetRateTheta])
  have hS : (Set.range D.stoppingTime).Countable := Set.countable_range _
  have hU₁z := PDE.Analysis.Evolution.eqOn_zero_of_norm_deriv_le_off_countable (E := ℝ) (K := L)
    hS ((hYc.sub continuousOn_const).sub hZc1) hU₁0 fun s hs ↦ ⟨_, (key s hs).2, by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hcoefθ s hs.1) (abs_nonneg _)⟩
  have hU₀z := PDE.Analysis.Evolution.eqOn_zero_of_norm_deriv_le_off_countable (E := ℝ) (K := L)
    hS ((hXc.sub continuousOn_const).sub hZc0) hU₀0 fun s hs ↦ ⟨_, (key s hs).1, by
      have h1 : U₁ s = 0 := hU₁z (Ioo_subset_Icc_self hs.1)
      rw [h1, add_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hcoefω s hs.1) (abs_nonneg _)⟩
  intro t ht j
  rw [iteratedPartialDeriv_jetWord_totalState_sub ((hω t ht).of_le (by norm_num))
    ((hθ t ht).of_le (by norm_num)) (by rw [hG t ht j]; exact (hGc t j).of_le (by norm_num))]
  have hw : iteratedPartialDeriv (jetWord j) ((S.finiteRankPart P D χ ν t).component j) 0 =
      R.remainderJet b j t := by
    rw [hG t ht j]
    rfl
  rw [hw]
  have u0 : X t - a - R.remainderJet b 0 t = 0 := hU₀z ht
  have u1 : Y t - c - R.remainderJet b 1 t = 0 := hU₁z ht
  fin_cases j
  · change X t - R.remainderJet b 0 t = a
    linarith
  · change Y t - R.remainderJet b 1 t = c
    linarith
  · change Y t - R.remainderJet b 2 t = P.state.originJet 2
    rw [show P.state.originJet 2 = c from hP.xxDerivAtOrigin_state_xi, hZ21 ht]
    linarith

end IsBootstrapHistory

end SplitHistory

end Euler.BoundaryBlowup
