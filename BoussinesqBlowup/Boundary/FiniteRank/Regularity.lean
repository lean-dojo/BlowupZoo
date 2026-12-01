/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.Split
public import BoussinesqBlowup.Boundary.Interfaces.Statements

/-!
# Support and far field of the finite-rank split

## Motivation

What is the energy component `W₁` of the split `W = W₁ + Ŵ₂` far from the origin? This module
proves that beyond the supports of the solution and of the modes `W₁(t)` is minus the profile at
every time, so that it decays like the profile and does not change in time (step 2 of the
outline: the static part of the regularity of `W₁`, Part I, Lemma 4.7; the far field is also used
in steps 3 and 4, for the strain components of the energy and for the continuity of `E₄`;
question `bb-steps`).

## The idea

This is the static part of Chen and Hou, Part I, Lemma 4.7. The approximate space-time solutions
of the modes vanish outside the box `[-L₂, L₂] × [0, L₂]` (Part I (4.22c), `SpaceTimeSpec.support`),
so the finite-rank part `Ŵ₂(t)` vanishes there too: a time integral of functions that vanish at a
point vanishes at that point. On every `[0, t₀]` inside the life span the total solution vanishes
outside a common ball; this holds in the class of `WellPosedness` (the field `support` of
`IsNormalizedRescaledSolutionOn`). A point of the closed upper half-plane outside the ball of
radius `2 L₂` is outside the box. Beyond both radii the perturbation is minus the profile at every
time,

`W₁(t) = W(t) - Ŵ₂(t) = -W̄ = -(ω̄, θ̄_x, θ̄_y)`,

so the far-field decay (4.61b) of `ω₁`, `η₁`, `ξ₁` is the decay of the profile
(`FrozenProfile.Spec`), with constants independent of time, and the time differences of `W₁` and
of the vorticity of `W` vanish there (the field `eq_of_le_norm` of `IsEnergyRegularOn`).

The vanishing of the jets `∇ⁱ W₁(t, 0)`, `i ≤ 2`, is the dynamic part of Lemma 4.7. The paper
proves it by the local well-posedness of the `W₁` equation (4.63) in its class `Z`, which the
interfaces do not contain. It is not proved in this module.

## Main results

* `FiniteRankData.duhamelSum_component_eq_zero_of_forall`: at a point where every approximate
  solution vanishes at all times, the Duhamel sum vanishes (all finite-rank data, all
  coefficients).
* `FiniteRankData.duhamelSum_component_eq_zero`: `Ŵ₂(t)` vanishes outside the box of the modes
  (all finite-rank data whose modes vanish outside the box, all coefficients).
* `lt_abs_or_lt_of_two_mul_lt_norm`: outside the ball of radius `2L` a point of the closed upper
  half-plane is outside the box `[-L, L] × [0, L]` (all `L` and points).
* `perturbation_component_eq_neg`: beyond the support radius of the solution, `W(t) = -W̄` on the
  open upper half-plane (all profiles and fields that vanish outside the ball).
* `finiteRankRemainder_eq_neg`: beyond both radii, `W₁(t) = -W̄` for all `t ∈ [0, t₀]` (all
  profiles, data and fields with the three hypotheses on the supports and on the split).
* `finiteRankRemainder_sub_eq_zero`: the time differences of `W₁` and of the vorticity of `W`
  vanish there (the same scope).
* `norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt`: `‖Dᵐ(∂ᵢf)(x)‖ ≤ ‖D^{m+1}f(x)‖` (all `f`
  that are `C^{m+1}` near `x`).
* `norm_iteratedFDeriv_finiteRankRemainder_omega_le`,
  `norm_iteratedFDeriv_finiteRankRemainder_temperature_le`: the decay (4.61b) beyond both radii,
  `|∇ⁱ ω₁| ≤ C ⟨x⟩^{ᾱ₁ - i}` (`i ≤ 3`) and `|∇ⁱ (η₁, ξ₁)| ≤ C ⟨x⟩^{2ᾱ₁ - i}` (`i ≤ 2`) (all
  profiles with `P.Spec`, the same hypotheses on the supports and on the split).

## Relations

The Duhamel sum is `FiniteRankData.duhamelSum` and the finite-rank part is `finiteRankPart`
(`Interfaces/FiniteRank.lean`); the perturbation is `perturbation` (`Interfaces/Statements.lean`);
the decay of the profile is `FrozenProfile.Spec.vorticity_decay` and
`FrozenProfile.Spec.temperature_decay` (`Interfaces/ProfileSpec.lean`).
`FiniteRankData.duhamelSum_component_eq_zero` is the corollary of
`FiniteRankData.duhamelSum_component_eq_zero_of_forall` for the box, and
`finiteRankRemainder_sub_eq_zero` and the two decay bounds are corollaries of
`finiteRankRemainder_eq_neg`.

Later modules use the results as follows. `FiniteRank/WellPosedSplit.lean` uses
`finiteRankRemainder_sub_eq_zero` for the field `eq_of_le_norm` of `IsEnergyRegularOn`
(`isEnergyRegularOn_of_solution`), and `FiniteRank/NearField.lean` uses it beyond the common
radius in the bounds of the time differences of `W₁` (`eventually_finiteRankRemainder_sub_le`).
`FiniteRank/RemainderBound.lean` uses `finiteRankRemainder_eq_neg` beyond the common ball; inside
the ball it proves a bound uniform in time from the continuity in time of the spatial derivatives
of the solution (`HasContinuousSpatialJetsOn`, a conclusion of `WellPosedness`).
`Stability/RemainderTendency.lean`, `Stability/SplitEvolution.lean` and
`Stability/StrainComponents.lean` use `finiteRankRemainder_eq_neg` along a split, and
`Stability/StrainRegularity.lean` uses the two decay bounds for the strain pairings. For 3D
Euler, modules of `EulerBlowup/Boundary/Stability/` use the vanishing of the Duhamel sum, among
them `FarFieldBounds.lean`, `FiniteRankVorticity.lean` and `JetIdentity.lean`. The lemmas
`lt_abs_or_lt_of_two_mul_lt_norm` and `norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt` are
used in both libraries. No other module uses `perturbation_component_eq_neg`.

## What stays open

The three hypotheses of the far-field statements are not proved here: the solution vanishes
outside a ball on `[0, t₀]`, the modes vanish outside a box, and `W₁ = W - Ŵ₂` on `[0, t₀]`.
The users take the first from the class of the solution, the second from `SpaceTimeSpec.support`
and the third from the split. The module says nothing inside the ball of radius `max R (2L)`, and
nothing below the boundary. The vanishing of the jets of `W₁` at the origin is proved in
`FiniteRank/JetEvolution.lean` (`tendsto_iteratedFDeriv_finiteRankRemainder`), from the jet
equations of the solution and of the modes and not by the argument of the paper.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (4.22), (4.48), Lemma 4.7.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory PDE.Common IncompressibleFlow
open scoped Topology

namespace Boussinesq.BoundaryBlowup

/-- If every approximate solution vanishes at `x` at all times `τ ≥ 0`, so does the Duhamel sum
`∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` for `t ≥ 0` and any coefficients (the finite-rank part `Ŵ₂(t)`).
This is the general form of the support statements: it is applied outside the box of the modes
and on the vertical axis. Proof: the integrand `a_m(s) F̂_m(t - s, x)` vanishes for
`s ∈ [0, t]`. -/
theorem FiniteRankData.duhamelSum_component_eq_zero_of_forall {D : FiniteRankData}
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) {x : ℝ^2}
    (hx : ∀ m τ, 0 ≤ τ → (D.solution m τ).component j x = 0) :
    (D.duhamelSum a t).component j x = 0 := by
  rw [FiniteRankData.duhamelSum, PerturbationState.sum_component, Finset.sum_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [duhamel_component]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
    intervalIntegral.integral_zero
  rw [uIcc_of_le ht] at hs
  simp only [hx m (t - s) (by linarith [hs.2]), mul_zero]

/-- **`Ŵ₂` has compact support on the closed upper half-plane** (Lemma 4.7, (6.92)): if every
approximate solution vanishes at `x` on the closed upper half-plane outside the box
`[-L, L] × [0, L]` at all times `τ ≥ 0`, so does the Duhamel sum `∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds`
for `t ≥ 0` and any coefficients (the finite-rank part `Ŵ₂(t)`). Values below the boundary are
not controlled. With it `W₁ = W - Ŵ₂` equals `W` outside the box. Proof: the pointwise statement
`FiniteRankData.duhamelSum_component_eq_zero_of_forall`. -/
theorem FiniteRankData.duhamelSum_component_eq_zero {D : FiniteRankData} {a : D.Mode → ℝ → ℝ}
    {L : ℝ}
    (hmode : ∀ m τ j (x : ℝ^2), 0 ≤ τ → 0 ≤ x 1 → (L < |x 0| ∨ L < x 1) →
      (D.solution m τ).component j x = 0)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) {x : ℝ^2} (hx : 0 ≤ x 1) (hxL : L < |x 0| ∨ L < x 1) :
    (D.duhamelSum a t).component j x = 0 :=
  FiniteRankData.duhamelSum_component_eq_zero_of_forall ht j fun m τ hτ ↦
    hmode m τ j x hτ hx hxL

/-- Outside the ball of radius `2L` the point is outside the box `[-L, L] × [0, L]`, for a point
of the closed upper half-plane. So the far-field statements need one radius, `max R (2L)`, for
the support of the solution and the box of the modes. Proof: the norm is at most the sum of the
absolute values of the two coordinates. -/
theorem lt_abs_or_lt_of_two_mul_lt_norm {L : ℝ} {x : ℝ^2} (hx : 0 ≤ x 1) (hxL : 2 * L < ‖x‖) :
    L < |x 0| ∨ L < x 1 := by
  by_contra h
  push Not at h
  have hn : ‖x‖ ≤ |x 0| + |x 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1)]
  rw [abs_of_nonneg hx] at hn
  linarith [h.1, h.2]

/-- **The far field of the perturbation.** If the vorticity and the temperature of a solution
vanish at time `t` on the closed upper half-plane outside the ball of radius `R`, then on the open
upper half-plane outside that ball `W(t) = -W̄`. It is the first half of
`finiteRankRemainder_eq_neg`. Proof: `W(t) = (ω - ω̄, ∂ₓ(θ - θ̄), ∂ᵧ(θ - θ̄))`, and outside the
ball `θ - θ̄ = -θ̄` on an open set, so the derivatives agree too. -/
theorem perturbation_component_eq_neg {P : FrozenProfile} {sol : VorticityStreamFields} {R t : ℝ}
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → sol.vorticity x t = 0 ∧ sol.temperature x t = 0)
    (j : Fin 3) {x : ℝ^2} (hx : x ∈ upperHalfPlane) (hxR : R < ‖x‖) :
    (perturbation P sol t).component j x = -P.state.component j x := by
  have hU : IsOpen {y : ℝ^2 | y ∈ upperHalfPlane ∧ R < ‖y‖} :=
    isOpen_upperHalfPlane.inter (isOpen_lt continuous_const continuous_norm)
  have hev : (fun y ↦ sol.temperature y t - P.temperature y) =ᶠ[𝓝 x]
      fun y ↦ -P.temperature y := by
    filter_upwards [hU.mem_nhds ⟨hx, hxR⟩] with y hy
    rw [(hsupp y (le_of_lt hy.1) hy.2).2, zero_sub]
  have hderiv : ∀ i : Fin 2, (∂[i] (fun y ↦ sol.temperature y t - P.temperature y)) x =
      -(∂[i] P.temperature) x := fun i ↦ by
    rw [PDE.partialDeriv, hev.fderiv_eq, fderiv_fun_neg]
    rfl
  fin_cases j
  · simp [perturbation, PerturbationState.ofScalars, FrozenProfile.state,
      (hsupp x (le_of_lt hx) hxR).1]
  · change (PerturbationState.ofScalars _ _).eta x = -P.state.eta x
    rw [PerturbationState.ofScalars_eta_eqOn _ _ hx, P.state_eta_eqOn hx]
    exact hderiv 0
  · change (PerturbationState.ofScalars _ _).xi x = -P.state.xi x
    rw [PerturbationState.ofScalars_xi_eqOn _ _ hx, P.state_xi_eqOn hx]
    exact hderiv 1

/-- **The far field of `W₁`** (Lemma 4.7). Let the solution vanish outside the ball of radius
`R` on `[0, t₀]`, the modes outside the box `[-L, L] × [0, L]`, and `W₁(t) = W(t) - Ŵ₂(t)` on
`[0, t₀]`. Then on the open upper half-plane outside the ball of radius `max R (2L)`,
`W₁(t) = -W̄` for every `t ∈ [0, t₀]`. So in the far field `W₁` is a fixed function: the decay
bounds, the vanishing of the time differences and the far-field parts of the estimates along a
split come from this identity. Proof: there `W(t) = -W̄` (`perturbation_component_eq_neg`) and
`Ŵ₂(t) = 0` (`FiniteRankData.duhamelSum_component_eq_zero`). -/
theorem finiteRankRemainder_eq_neg {P : FrozenProfile} {D : FiniteRankData}
    {sol : VorticityStreamFields} {W₁ : ℝ → PerturbationState} {t₀ R L : ℝ}
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ →
      sol.vorticity x t = 0 ∧ sol.temperature x t = 0)
    (hmode : ∀ m τ j (x : ℝ^2), 0 ≤ τ → 0 ≤ x 1 → (L < |x 0| ∨ L < x 1) →
      (D.solution m τ).component j x = 0)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    {t : ℝ} (ht : t ∈ Icc 0 t₀) (j : Fin 3) {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (hxR : max R (2 * L) < ‖x‖) :
    (W₁ t).component j x = -P.state.component j x := by
  rw [hsplit t ht, PerturbationState.sub_component, Pi.sub_apply,
    perturbation_component_eq_neg (hsupp t ht) j hx ((le_max_left _ _).trans_lt hxR),
    finiteRankPart, FiniteRankData.duhamelSum_component_eq_zero hmode ht.1 j (le_of_lt hx)
      (lt_abs_or_lt_of_two_mul_lt_norm (le_of_lt hx) ((le_max_right _ _).trans_lt hxR)),
    sub_zero]

/-- **The time differences vanish in the far field**: under the hypotheses of
`finiteRankRemainder_eq_neg`, `W₁(s) = W₁(t)` in every component and `ω(s) = ω(t)` for the
vorticity of `W`, on the open upper half-plane outside the ball of radius `max R (2L)`, for
`s, t ∈ [0, t₀]`. This is the field `eq_of_le_norm` of `IsEnergyRegularOn`: beyond that ball the
states that enter `E₄` do not change in time. Proof: both states are `-W̄` there. -/
theorem finiteRankRemainder_sub_eq_zero {P : FrozenProfile} {D : FiniteRankData}
    {sol : VorticityStreamFields} {W₁ : ℝ → PerturbationState} {t₀ R L : ℝ}
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ →
      sol.vorticity x t = 0 ∧ sol.temperature x t = 0)
    (hmode : ∀ m τ j (x : ℝ^2), 0 ≤ τ → 0 ≤ x 1 → (L < |x 0| ∨ L < x 1) →
      (D.solution m τ).component j x = 0)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    {s t : ℝ} (hs : s ∈ Icc 0 t₀) (ht : t ∈ Icc 0 t₀) {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (hxR : max R (2 * L) < ‖x‖) :
    (∀ j, (W₁ s).component j x = (W₁ t).component j x) ∧
      (perturbation P sol s).omega x = (perturbation P sol t).omega x := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [finiteRankRemainder_eq_neg hsupp hmode hsplit hs j hx hxR,
      finiteRankRemainder_eq_neg hsupp hmode hsplit ht j hx hxR]
  · have hR := (le_max_left R (2 * L)).trans_lt hxR
    have h₁ := perturbation_component_eq_neg (P := P) (hsupp s hs) 0 hx hR
    have h₂ := perturbation_component_eq_neg (P := P) (hsupp t ht) 0 hx hR
    simp only [PerturbationState.component_zero] at h₁ h₂
    rw [h₁, h₂]

/-- `‖Dᵐ (∂ᵢ f)(x)‖ ≤ ‖D^{m+1} f(x)‖` where `f` is `C^{m+1}` near `x`. It bounds the derivatives
of `θ_x` and `θ_y` by those of `θ`, here for the decay of `η₁` and `ξ₁` and in the modules on the
regularity of `W₁`. Proof: `∂ᵢf` is the derivative `Df` applied to the unit vector `eᵢ`, a linear
map of norm at most one. -/
theorem norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt {f : ℝ^2 → ℝ} {m : ℕ} {x : ℝ^2}
    (hf : ContDiffAt ℝ (m + 1) f x) (i : Fin 2) :
    ‖iteratedFDeriv ℝ m (∂[i] f) x‖ ≤ ‖iteratedFDeriv ℝ (m + 1) f x‖ := by
  have hd : ContDiffAt ℝ m (fderiv ℝ f) x := hf.fderiv_right le_rfl
  have heq : ∂[i] f = ⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘
      fderiv ℝ f := rfl
  rw [heq, (ContinuousLinearMap.apply ℝ ℝ _).iteratedFDeriv_comp_left hd le_rfl,
    ← norm_iteratedFDeriv_fderiv]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
  rw [ContinuousLinearMap.apply_apply, one_mul]
  exact (L.le_opNorm _).trans (by simp)

/-- Under the hypotheses of `finiteRankRemainder_eq_neg`, near every far-field point of the open
upper half-plane, `W₁(t) = -W̄`. -/
theorem finiteRankRemainder_eventuallyEq_neg {P : FrozenProfile} {D : FiniteRankData}
    {sol : VorticityStreamFields} {W₁ : ℝ → PerturbationState} {t₀ R L : ℝ}
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ →
      sol.vorticity x t = 0 ∧ sol.temperature x t = 0)
    (hmode : ∀ m τ j (x : ℝ^2), 0 ≤ τ → 0 ≤ x 1 → (L < |x 0| ∨ L < x 1) →
      (D.solution m τ).component j x = 0)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    {t : ℝ} (ht : t ∈ Icc 0 t₀) (j : Fin 3) {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (hxR : max R (2 * L) < ‖x‖) :
    (W₁ t).component j =ᶠ[𝓝 x] fun y ↦ -P.state.component j y := by
  have hU : IsOpen {y : ℝ^2 | y ∈ upperHalfPlane ∧ max R (2 * L) < ‖y‖} :=
    isOpen_upperHalfPlane.inter (isOpen_lt continuous_const continuous_norm)
  filter_upwards [hU.mem_nhds ⟨hx, hxR⟩] with y hy
  exact finiteRankRemainder_eq_neg hsupp hmode hsplit ht j hy.1 hy.2

/-- **The decay (4.61b) of `ω₁`** beyond the radii of the solution and of the modes:
`|∇ⁱ ω₁(t, x)| ≤ C ⟨x⟩^{ᾱ₁ - i}` for `i ≤ 3` and `t ∈ [0, t₀]`, with the constant of the profile
decay, independent of `t`; `⟨x⟩` stands for `1 + |x|`. `Stability/StrainRegularity.lean` uses it
for the strain pairings of `W₁`. Proof: `ω₁(t) = -ω̄` near every far-field point
(`finiteRankRemainder_eventuallyEq_neg`), and `ω̄` has this decay by
`FrozenProfile.Spec.vorticity_decay`. -/
theorem norm_iteratedFDeriv_finiteRankRemainder_omega_le {P : FrozenProfile} (hP : P.Spec)
    {D : FiniteRankData} {sol : VorticityStreamFields} {W₁ : ℝ → PerturbationState} {t₀ R L : ℝ}
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ →
      sol.vorticity x t = 0 ∧ sol.temperature x t = 0)
    (hmode : ∀ m τ j (x : ℝ^2), 0 ≤ τ → 0 ≤ x 1 → (L < |x 0| ∨ L < x 1) →
      (D.solution m τ).component j x = 0)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t) :
    ∃ C, ∀ t ∈ Icc 0 t₀, ∀ x ∈ upperHalfPlane, max R (2 * L) < ‖x‖ → ∀ i ≤ 3,
      ‖iteratedFDeriv ℝ i (W₁ t).omega x‖ ≤ C * (1 + ‖x‖) ^ (P.farFieldExponent - i) := by
  obtain ⟨C, hC⟩ := hP.vorticity_decay
  refine ⟨C, fun t ht x hx hxR i hi ↦ ?_⟩
  have hev := finiteRankRemainder_eventuallyEq_neg hsupp hmode hsplit ht 0 hx hxR
  rw [PerturbationState.component_zero] at hev
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
  change ‖iteratedFDeriv ℝ i (-P.vorticity) x‖ ≤ _
  rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
  exact hC i hi x hx

/-- **The decay (4.61b) of `η₁` and `ξ₁`** beyond the radii of the solution and of the modes:
`|∇ⁱ W₁ⱼ(t, x)| ≤ C ⟨x⟩^{2ᾱ₁ - i}` for `j = 1, 2`, `i ≤ 2` and `t ∈ [0, t₀]`, with the constant of
the profile decay, independent of `t`; `⟨x⟩` stands for `1 + |x|`. It is used with the bound of
`ω₁` in `Stability/StrainRegularity.lean`. Proof: `η₁ = -θ̄_x` and `ξ₁ = -θ̄_y` near every
far-field point, and `i` derivatives of `θ̄_x`, `θ̄_y` are bounded by `i + 1` derivatives of `θ̄`,
which decay like `⟨x⟩^{1 + 2ᾱ₁ - (i + 1)}` (`FrozenProfile.Spec.temperature_decay`). -/
theorem norm_iteratedFDeriv_finiteRankRemainder_temperature_le {P : FrozenProfile}
    (hP : P.Spec) {D : FiniteRankData} {sol : VorticityStreamFields} {W₁ : ℝ → PerturbationState}
    {t₀ R L : ℝ}
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ →
      sol.vorticity x t = 0 ∧ sol.temperature x t = 0)
    (hmode : ∀ m τ j (x : ℝ^2), 0 ≤ τ → 0 ≤ x 1 → (L < |x 0| ∨ L < x 1) →
      (D.solution m τ).component j x = 0)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t) :
    ∃ C, ∀ t ∈ Icc 0 t₀, ∀ x ∈ upperHalfPlane, max R (2 * L) < ‖x‖ → ∀ i ≤ 2,
      ‖iteratedFDeriv ℝ i (W₁ t).eta x‖ ≤ C * (1 + ‖x‖) ^ (2 * P.farFieldExponent - i) ∧
      ‖iteratedFDeriv ℝ i (W₁ t).xi x‖ ≤ C * (1 + ‖x‖) ^ (2 * P.farFieldExponent - i) := by
  obtain ⟨C, hC⟩ := hP.temperature_decay
  refine ⟨C, fun t ht x hx hxR i hi ↦ ?_⟩
  have hS : {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hx)
      fun y (hy : (0 : ℝ) < y 1) ↦ show (0 : ℝ) ≤ y 1 from hy.le
  have hθ : ContDiffAt ℝ (i + 1) P.temperature x :=
    (hP.temperature_regular.contDiffOn.contDiffAt hS).of_le (by exact_mod_cast (by omega))
  have hexp : (1 + 2 * P.farFieldExponent - ((i + 1 : ℕ) : ℝ)) =
      2 * P.farFieldExponent - i := by push_cast; ring
  have key : ∀ k : Fin 2, ∀ j : Fin 3,
      EqOn (P.state.component j) (∂[k] P.temperature) upperHalfPlane →
      ‖iteratedFDeriv ℝ i ((W₁ t).component j) x‖ ≤
        C * (1 + ‖x‖) ^ (2 * P.farFieldExponent - i) := by
    intro k j hj
    have hev := finiteRankRemainder_eventuallyEq_neg hsupp hmode hsplit ht j hx hxR
    have hj' : (fun y ↦ -P.state.component j y) =ᶠ[𝓝 x] -∂[k] P.temperature :=
      Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) fun y hy ↦ by
        simp only [Pi.neg_apply, hj hy]
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, (hj'.iteratedFDeriv ℝ i).eq_of_nhds,
      iteratedFDeriv_neg, Pi.neg_apply, norm_neg, ← hexp]
    exact (norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt hθ k).trans
      (hC (i + 1) (by omega) x hx)
  exact ⟨key 0 1 P.state_eta_eqOn, key 1 2 P.state_xi_eqOn⟩

end Boussinesq.BoundaryBlowup
