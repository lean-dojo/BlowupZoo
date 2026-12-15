/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.HolderBounds
public import BoussinesqBlowup.Boundary.Stability.ModifiedSystem
public import BoussinesqBlowup.Boundary.Analysis.EnergyBootstrap
public import BoussinesqBlowup.Boundary.Analysis.HolderGap
public import BoussinesqBlowup.Boundary.Analysis.EnergyControl

/-!
# The linear weighted Hölder estimate

## Motivation

How large is the linear part of the forcing of a Hölder component of the energy at a pair of
points, in terms of the energy? This module bounds it by an explicit coefficient function of the
two points (step 4 of the outline, the bootstrap; the forcing defined here is also part of the
two-point equations of step 3; question `bb-steps`).

## The idea

The linear part of the two-point forcing of the Hölder components of the energy, Chen and Hou,
Part I, Section 5.4 and Appendix D.1.2. For the `j`-th component `J = W₁ⱼ ψⱼ`, the base point `p`
of the damping and the other point `p'`, it is

`(d^num_{j,L}(ψⱼ)(x) - d^num_{j,L}(ψⱼ)(z)) gⱼ(x - z) J(p') +`
`(B_mod,j ψⱼ (x) - B_mod,j ψⱼ (z)) gⱼ(x - z)`

(`linearHolderForcing`): the damping difference of (5.45)-(5.46) and the bad terms of the
modified system (5.103). The estimate bounds `μ_{h,j}` times it by the coefficient
`linearHolderBound` at every pair of distinct points of the open quadrant where the energy
controls the estimate at level `E` (`IsHolderPairControlled`: `E₁` of `(ω₁, 0, 0)`, the Hölder
seminorms, and the weighted sup bounds of the component and its coupling partner at the two
points); `E₂(W₁) ≤ E` gives these controls at every pair. This is the content of (D.12), (D.13)
and of the first line of (D.15).

Every term is a difference of products, and each factor is either explicit or controlled by the
energy. The ingredients:

* the energy gives `|W₁ₖ ψₖ| ≤ (ψₖ/φₖ) E` and `μ_{h,k} |δ(W₁ₖ ψₖ)| gₖ ≤ E`
  (`abs_mul_holderWeight_le`, `holderScale_mul_abs_sub_le`);
* the velocity control `max(‖ω₁ φ₁‖, s_f max_j γ_j [ω₁ ψ₁]_{C^{1/2}_{x_j}(ℝ²₊)})` of Part II,
  Lemma 2.3 is at most `E₁(ω₁, 0, 0)` when `γ ≤ (1/τ₁, g₁(0, 1)/τ₁)`, by the conversion (5.26) of
  the directional seminorms on the half-plane to the energy; `ω₁` is odd in `x₁` on the closed upper
  half-plane only, and its extension by zero below the boundary is odd on the plane. With it the
  velocity certificates bound the weighted remainders (`abs_weightedRemainder_sub_le`,
  `abs_weightedRemainder_le`);
* the decomposition `B_mod,j ψⱼ = κⱼ (W₁,π(j) ψ_π(j)) + Σ_f (ψ_f U_{f,A}) p_{j,f}`
  (`modifiedBadTerm_mul_holderWeight`) with `U_A = u_A(ω₁) + u_A(ε̄₁)`: a local coupling term with
  the partner component `W₁,π(j)`, and nonlocal terms, each a weighted velocity remainder times a
  coefficient of the profile;
* for the nonlocal terms, on each segment parallel to an axis, the product estimate with the
  velocity certificates (`abs_nonlocalSum_sub_le_segment`), then the two rectangular paths or the
  sup bound at the two points (`abs_nonlocalSum_sub_le`);
* the coupling term by the partner's Hölder seminorm or sup norm
  (`holderGap_mul_abs_coupling_sub_le`), and the damping difference by the sup bound of `J` at
  `p'` (`abs_dampingDifference_le`).

## Main results

* `FrozenProfile.linearHolderForcing`: the linear part of the two-point forcing of the `j`-th
  Hölder component, with the base point `x` or `z` of the damping (definition).
* `IsHolderPairControlled`: the energy controls of the estimate at a pair, at level `E`
  (definition). `IsHolderPairControlled.of_energy₂`: `E₂(W₁) ≤ E` gives them at every pair of the
  quadrant (all states, all `E ≥ 0`).
* `FrozenProfile.holderScale_mul_abs_linearHolderForcing_le`: the linear weighted Hölder estimate
  `μ_{h,j} |linearHolderForcing| ≤ linearHolderBound j base x z E` (all profiles, velocity
  approximations and budgets with the hypothesis `VelocityCertificates` and
  `γ ≤ (1/τ₁, g₁(0, 1)/τ₁)`; all perturbations whose vorticity is odd in `x₁` with a half-plane
  stream function; all controlled pairs of distinct points of the quadrant; both base points).
* `FrozenProfile.modifiedBadTerm_mul_holderWeight`:
  `B_mod,j ψⱼ = κⱼ (W₁,π(j) ψ_π(j)) + Σ_f (ψ_f U_{f,A}) p_{j,f}` off the origin (all profiles,
  velocity approximations and states).
* `FrozenProfile.abs_nonlocalSum_sub_le`: the nonlocal part of (D.12),
  `|δ(Σ_f (ψ_f U_{f,A}) p_{j,f})(x, z)| ≤ nonlocalHolderBound` (same hypotheses, with
  `E₁(W₁) ≤ E`; all pairs of the quadrant). `FrozenProfile.abs_nonlocalSum_sub_le_segment` is the
  bound on one segment parallel to an axis.
* `FrozenProfile.holderGap_mul_abs_coupling_sub_le`: the local part of (D.13),
  `gⱼ(h) |δ(κⱼ W₁,π(j) ψ_π(j))(x, z)| ≤ localHolderBound` (all profiles, all controlled pairs of
  distinct points of the quadrant).
* `FrozenProfile.abs_dampingDifference_le`: the damping difference of (5.45), (5.46) is at most
  `dampingDifferenceBound` (all profiles, all controlled pairs of the quadrant).
* `abs_weightedRemainder_sub_le` and `abs_weightedRemainder_le`: the Hölder bound on a segment
  and the sup bound of a weighted velocity remainder `ψ_f f_A(ω)` when the velocity control of
  `ω` with one of the three weights of the certificates is at most `E` (all velocity
  approximations and budgets with `VelocityCertificates`, all `ω` odd in `x₁` with a half-plane
  stream function); `abs_supWeightedRemainder_le` is the sup bound of `ρ_f f_A(ω)`.
  `Stability/ModeErrors.lean` uses them with the weight `φ_elli` for the Poisson error of the
  modes, and also `le_max_mul_of_ofReal_le` and the product estimate `abs_mul_sub_mul_le_min`.
* `holderScale_mul_abs_sub_le`: `μ_{h,j} |δ(W₁ⱼ ψⱼ)| gⱼ ≤ E` from the bound of the `j`-th Hölder
  seminorm (all states, all pairs of the quadrant).

## Relations

The coefficient functions `FrozenProfile.linearHolderBound`, `nonlocalHolderBound`,
`localHolderBound` and `dampingDifferenceBound` are defined in `Interfaces/HolderBounds.lean`, the
modified bad term `FrozenProfile.modifiedBadTerm` in `Stability/ModifiedSystem.lean`, and the
hypothesis `VelocityCertificates` in `Interfaces/Certificates.lean`. The conversion (5.26) is
`velocityControl_le_max_energy₁` with `controlFactor_eq_one` (`Analysis/EnergyControl.lean`). The
product splittings and the rectangular paths are `HolderSpace.abs_mul_sub_mul_le` and
`HolderSpace.abs_sub_le_boxBound` of PDEAtlas.

`Stability/HolderEstimate.lean` uses this module as follows: `linearHolderForcing` is the linear
part of `FrozenProfile.holderForcing`, the forcing of the two-point equation;
`FrozenProfile.holderScale_mul_abs_linearHolderForcing_le`, `IsHolderPairControlled.of_energy₂`
and `IsHolderPairControlled.symm` give the linear half of `FrozenProfile.holder_budget`, the
Hölder part of the bootstrap hypothesis; `holderScale_mul_abs_sub_le` bounds the change of the gap
rate. `Stability/NonlinearTables.lean` uses `FrozenProfile.weightedModifiedRemainder` and
`FrozenProfile.weightedModifiedRemainder_eq`, and `Stability/FiniteRankStability.lean` uses
`holderScale_mul_weightedHolder_le_energy₂`. For 3D Euler,
`EulerBlowup/Boundary/Stability/FarXiLinear.lean` applies the estimate to the state
`(ω₁, η₁, 0)` and uses the decomposition `FrozenProfile.modifiedBadTerm_mul_holderWeight`,
`EulerBlowup/Boundary/Stability/TwoPointBounds.lean` builds `IsHolderPairControlled` from the
Euler energy, and six modules of that folder use `holderScale_mul_abs_sub_le`. The other results
are used only in this module.

## What stays open

The velocity remainder bounds are the hypothesis `VelocityCertificates` (in the bundle,
the field `VelocityEstimates.velocity`), and the condition on `γ` is the field
`NumericalBounds.velocityGamma_le`. The coefficient `linearHolderBound` is a formula in the tables
of the velocity budget and in the profile; it is not evaluated here. That the linear table of
(D.16) dominates it is the hypothesis `HolderLinearCertificates.linear_le` (in the bundle,
`Certificates.holderLinear`). The Poisson-error part `ψ_f f_A(ε̄₁)` of the velocity factor enters
the bound as a function and is not estimated. The nonlinear part of the two-point forcing is
bounded in `Stability/HolderEstimate.lean` and `Stability/NonlinearHolderForcing.lean`.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.26), (5.37)-(5.56), (D.12),
  (D.13), (D.15).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE.Common
open scoped ENNReal

set_option linter.missingDocs true

/-! ### The energy -/

/-- The weighted sup bound converted to the Hölder weight: `|W₁ⱼ φⱼ|(y) ≤ E` gives
`|W₁ⱼ ψⱼ|(y) ≤ (ψⱼ/φⱼ)(y) E` on the quadrant. -/
theorem abs_mul_holderWeight_le {W₁ : PerturbationState} {E : ℝ} (j : Fin 3) {y : ℝ^2}
    (hy : y ∈ quadrant) (h : |W₁.component j y * decayWeight j y| ≤ E) :
    |W₁.component j y * holderWeight j y| ≤ holderWeight j y / decayWeight j y * E := by
  have hφ := decayWeight_pos j hy
  have hψ := holderWeight_pos j (ne_zero_of_mem_quadrant hy)
  rw [abs_mul, abs_of_pos hφ] at h
  rw [abs_mul, abs_of_pos hψ, div_mul_eq_mul_div, le_div_iff₀ hφ]
  nlinarith [abs_nonneg (W₁.component j y)]

/-- The `j`-th weighted Hölder seminorm of `E₂`: `μ_{h,j} [W₁ⱼ ψⱼ]_{gⱼ} ≤ E₂(W₁)`. -/
theorem holderScale_mul_weightedHolder_le_energy₂ (W₁ : PerturbationState) (j : Fin 3) :
    ENNReal.ofReal (holderScale j) * weightedHolder j (W₁.component j) ≤ energy₂ W₁ :=
  (le_iSup (fun i : Fin 3 ↦ ENNReal.ofReal (holderScale i) *
    weightedHolder i (W₁.component i)) j).trans (le_max_right _ _)

/-- The vorticity part of `E₁`: `E₁(ω₁, 0, 0) ≤ E₁(W₁)`, since the zero components contribute
nothing to the maximum. -/
theorem energy₁_vorticity_le (W₁ : PerturbationState) :
    energy₁ ⟨W₁.omega, 0, 0⟩ ≤ energy₁ W₁ := by
  have h0 : ∀ ρ : ℝ^2 → ℝ, weightedNorm 0 ρ = 0 := fun ρ ↦ by
    simp [weightedNorm, supNormOn]
  refine max_le_max (iSup_le fun i ↦ ?_) le_rfl
  fin_cases i
  · exact le_iSup (fun i ↦ weightedNorm (W₁.component i) (decayWeight i)) 0
  · simp [PerturbationState.component, h0]
  · simp [PerturbationState.component, h0]

/-- The weighted Hölder bounds `μ_{h,j} |δ(W₁ⱼ ψⱼ)| gⱼ ≤ E` from the bound
`μ_{h,j} [W₁ⱼ ψⱼ]_{gⱼ} ≤ E` of the `j`-th Hölder seminorm, at every pair of the quadrant. This is
how the Hölder part of the energy controls a difference at a pair; the linear and the nonlinear
two-point estimates and the 3D Euler estimates use it. Proof: the weighted seminorm is a supremum
over the pairs of the quadrant. -/
theorem holderScale_mul_abs_sub_le {W₁ : PerturbationState} {E : ℝ} (hE0 : 0 ≤ E) (j : Fin 3)
    (hE : ENNReal.ofReal (holderScale j) * weightedHolder j (W₁.component j) ≤ ENNReal.ofReal E)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) :
    (holderScale j : ℝ) * (|W₁.component j x * holderWeight j x -
      W₁.component j z * holderWeight j z| * holderGap j (x - z)) ≤ E := by
  have h1 := HolderSpace.edist_mul_le_weightedSeminorm (g := holderGap j)
    (f := fun y ↦ W₁.component j y * holderWeight j y) hx hz
  have h3 := (mul_le_mul' le_rfl h1).trans hE
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_mul (by fin_cases j <;> norm_num [holderScale])] at h3
  exact (ENNReal.ofReal_le_ofReal_iff hE0).1 h3

/-- The partner's Hölder bound in the form used by (5.49): `|δ(W₁ₖ ψₖ)| ≤ E / (μ_{h,k} gₖ)`. -/
theorem abs_sub_mul_holderWeight_le_div {W₁ : PerturbationState} {E : ℝ} (hE0 : 0 ≤ E)
    (k : Fin 3)
    (hE : ENNReal.ofReal (holderScale k) * weightedHolder k (W₁.component k) ≤ ENNReal.ofReal E)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x ≠ z) :
    |W₁.component k x * holderWeight k x - W₁.component k z * holderWeight k z| ≤
      E / (holderScale k * holderGap k (x - z)) := by
  have hμ : (0 : ℝ) < holderScale k := by fin_cases k <;> norm_num [holderScale]
  have hg := holderGap_pos k (sub_ne_zero.2 hxz)
  rw [le_div_iff₀ (mul_pos hμ hg)]
  have := holderScale_mul_abs_sub_le hE0 k hE hx hz
  linarith

/-- **The energy controls of the linear Hölder estimate at a pair** `(x, z)` for the `j`-th
component: the energy `E₁` of the vorticity part `(ω₁, 0, 0)` (which controls the velocity of
`ω₁`), the three weighted Hölder seminorms, and the weighted sup bounds `|W₁ₖ φₖ| ≤ E` at `x` and
`z` of the component `j` and of its coupling partner `couplingIndex j`. The energy `E₂(W₁) ≤ E`
gives them at every pair of the quadrant (`IsHolderPairControlled.of_energy₂`); an energy that
changes the weight of a component away from the two points gives them as well. -/
structure IsHolderPairControlled (W₁ : PerturbationState) (E : ℝ) (j : Fin 3) (x z : ℝ^2) :
    Prop where
  /-- The energy `E₁` of the vorticity part. -/
  vorticity : energy₁ ⟨W₁.omega, 0, 0⟩ ≤ ENNReal.ofReal E
  /-- The weighted Hölder seminorms. -/
  holder : ∀ k, ENNReal.ofReal (holderScale k) * weightedHolder k (W₁.component k) ≤
    ENNReal.ofReal E
  /-- The weighted sup bounds of the component and its partner at the two points. -/
  sup : ∀ k, (k = j ∨ k = couplingIndex j) → ∀ y ∈ ({x, z} : Set (ℝ^2)),
    |W₁.component k y * decayWeight k y| ≤ E

/-- `E₂(W₁) ≤ E` controls every pair of the quadrant. This is how the bootstrap assumption enters
the linear Hölder estimate (`FrozenProfile.holder_budget`). Proof: `E₁(ω₁, 0, 0) ≤ E₁(W₁)` and
`E₁ ≤ E₂`, the Hölder seminorms are part of `E₂`, and `E₁` bounds the weighted values `|W₁ₖ φₖ|`
at every point of the quadrant. -/
theorem IsHolderPairControlled.of_energy₂ {W₁ : PerturbationState} {E : ℝ} (hE0 : 0 ≤ E)
    (hE : energy₂ W₁ ≤ ENNReal.ofReal E) (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) : IsHolderPairControlled W₁ E j x z where
  vorticity := ((energy₁_vorticity_le W₁).trans (le_max_left _ _)).trans hE
  holder k := (holderScale_mul_weightedHolder_le_energy₂ W₁ k).trans hE
  sup k _ y hy := by
    have hy' : y ∈ quadrant := by
      rcases hy with rfl | rfl
      exacts [hx, hz]
    exact abs_component_mul_decayWeight_le ((le_max_left _ _).trans hE) hE0 hy' k

/-- The controls of a pair are those of the swapped pair. -/
theorem IsHolderPairControlled.symm {W₁ : PerturbationState} {E : ℝ} {j : Fin 3} {x z : ℝ^2}
    (h : IsHolderPairControlled W₁ E j x z) : IsHolderPairControlled W₁ E j z x where
  vorticity := h.vorticity
  holder := h.holder
  sup k hk y hy := h.sup k hk y (by rw [Set.pair_comm]; exact hy)

/-! ### The velocity control -/

/-- **The velocity control is at most `E₁`**: with `γ ≤ (1/τ₁, g₁(0, 1)/τ₁)` and `ω₁` odd in `x₁`
on the closed upper half-plane, `max(‖ω₁ φ₁‖, s max_j γ_j [ω₁ ψ₁]_{C^{1/2}_{x_j}(ℝ²₊)}) ≤ E₁` for
`s ≤ 1`, by the conversion (5.26) (`velocityControl_le_max_energy₁`). -/
private theorem velocityControl_le {A : VelocityApproximation} {v : VelocityBudget A}
    (hγ : v.gamma 0 ≤ 1 / holderCoupling ∧
      v.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling)
    {W₁ : PerturbationState} (hodd : IsTangentiallyOdd W₁.omega) {E : ℝ}
    (hE : energy₁ W₁ ≤ ENNReal.ofReal E) {s : ℝ≥0∞} (hs : s ≤ 1) :
    velocityControl v.gamma s (decayWeight 0) W₁.omega quadrant upperHalfPlane ≤
      ENNReal.ofReal E := by
  have h := velocityControl_le_max_energy₁ (decayWeight 0) hodd v.gamma hs
  rw [controlFactor_eq_one hγ, ENNReal.ofReal_one, one_mul] at h
  exact h.trans (max_le ((weightedNorm_decayWeight_le_energy₁ W₁ 0).trans hE) hE)

/-- An extended-real bound `ofReal a ≤ ofReal C * ofReal E` gives `a ≤ max C 0 * E`. -/
theorem le_max_mul_of_ofReal_le {a C E : ℝ} (hE0 : 0 ≤ E)
    (h : ENNReal.ofReal a ≤ ENNReal.ofReal C * ENNReal.ofReal E) : a ≤ max C 0 * E := by
  rw [show ENNReal.ofReal C = ENNReal.ofReal (max C 0) from by
      rcases le_total C 0 with hC | hC
      · rw [max_eq_right hC, ENNReal.ofReal_of_nonpos hC, ENNReal.ofReal_zero]
      · rw [max_eq_left hC],
    ← ENNReal.ofReal_mul (le_max_right _ _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) hE0)).1 h

/-- The larger directional parameters in a growing sup receipt dominate the original control
without changing the weighted supremum or the set of observation points. -/
theorem VelocityBudget.velocityControl_le_supGamma {A : VelocityApproximation}
    (v : VelocityBudget A) (k : Fin 3) (s : ℝ≥0∞) (φ ω : ℝ^2 → ℝ) (D₀ D₁ : Set (ℝ^2)) :
    velocityControl v.gamma s φ ω D₀ D₁ ≤ velocityControl (v.supGamma k) s φ ω D₀ D₁ := by
  refine max_le_max le_rfl (mul_le_mul' le_rfl (iSup_mono fun j ↦ mul_le_mul' ?_ le_rfl))
  by_cases hg : 0 ≤ v.gamma j
  · apply ENNReal.ofReal_le_ofReal
    by_cases hk : k = 1
    · simp only [supGamma, hk, ite_true]
      exact le_div_self hg (by norm_num [growingDirectionDivisor])
        (by norm_num [growingDirectionDivisor])
    · simp [supGamma, hk]
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hg)]
    exact bot_le

/-- **The Hölder bound of a velocity remainder on a segment**: for `a`, `c` in the quadrant that
differ only in the coordinate `i`,
`|ψ_f f_A(ω)(a) - ψ_f f_A(ω)(c)| ≤ max(C_{f,i}(a, c, φ), 0) E |a_i - c_i|^{1/2}` when the
velocity control of `ω` with the weight `φ` of index `k` (`φ₁`, `φ_{g,1}` or `φ_elli`) is at
most `E` (Part II, Lemma 2.3). The product estimate of the nonlocal terms on a segment reads the
velocity factor in this form, with `φ₁` for `ω₁` and with `φ_elli` for the Poisson error of the
modes. Proof: the Hölder bound `VelocityCertificates.holder` of the remainder with the weight `φ`,
which is stated with extended reals; a negative table value is replaced by zero. -/
theorem abs_weightedRemainder_sub_le {A : VelocityApproximation} {v : VelocityBudget A}
    (hv : VelocityCertificates A v) {ω ψ : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd ω)
    (hψ : IsHalfPlaneStream ω ψ) (f : VelocityComponent) (k : Fin 3) {E : ℝ} (hE0 : 0 ≤ E)
    (hctrl : velocityControl v.gamma f.holderSwitch (velocityNormWeight k) ω quadrant
      upperHalfPlane ≤ ENNReal.ofReal E) (i : Fin 2) {a c : ℝ^2} (ha : a ∈ quadrant)
    (hc : c ∈ quadrant) (hac : ∀ k ≠ i, a k = c k) :
    |f.seminormWeight a * A.remainder ω ψ f a - f.seminormWeight c * A.remainder ω ψ f c| ≤
      max (v.holder f k i a c) 0 * E * |a i - c i| ^ (1 / 2 : ℝ) := by
  rcases eq_or_ne a c with rfl | hne
  · simp only [sub_self, abs_zero]
    positivity
  have hdist : ‖a - c‖ = |a i - c i| := by
    rw [← dist_eq_norm, HolderSpace.dist_eq_dist_apply hac, Real.dist_eq]
  have hpos : 0 < ‖a - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hrev : a i.rev = c i.rev := hac _ (by fin_cases i <;> decide)
  have hlt := lt_of_le_of_lt hctrl ENNReal.ofReal_lt_top
  have h := (hv.holder f k i ω ψ hodd hψ hlt a ha c hc hrev hne).trans
    (mul_le_mul' le_rfl hctrl)
  have h' := le_max_mul_of_ofReal_le hE0 h
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hpos _), hdist] at h'
  exact h'

/-- **The sup bound of a velocity remainder**: `|ρ_f f_A(ω)(a)| ≤ max(C_{f,∞}(a, φ), 0) E` when
the velocity control of `ω` with the weight `φ` of index `k` is at most `E` (Part II, Lemma 2.3).
Proof: the sup bound `VelocityCertificates.sup`, which is stated with extended reals; a negative
table value is replaced by zero. -/
theorem abs_supWeightedRemainder_le {A : VelocityApproximation} {v : VelocityBudget A}
    (hv : VelocityCertificates A v) {ω ψ : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd ω)
    (hψ : IsHalfPlaneStream ω ψ) (f : VelocityComponent) (k : Fin 3) {E : ℝ} (hE0 : 0 ≤ E)
    (hctrl : velocityControl (v.supGamma k) f.holderSwitch (velocityNormWeight k) ω quadrant
      upperHalfPlane ≤ ENNReal.ofReal E) {a : ℝ^2} (ha : a ∈ quadrant) :
    |f.supWeight a * A.remainder ω ψ f a| ≤ max (v.sup f k a) 0 * E :=
  le_max_mul_of_ofReal_le hE0 ((hv.sup f k ω ψ hodd hψ
    (lt_of_le_of_lt hctrl ENNReal.ofReal_lt_top) a ha).trans (mul_le_mul' le_rfl hctrl))

/-- **The sup bound of a weighted velocity remainder**: `|ψ_f f_A(ω)(a)| ≤ (ψ_f/ρ_f)(a)
max(C_{f,∞}(a, φ), 0) E` when the velocity control of `ω` with the weight `φ` of index `k` is at
most `E` (Part II, Lemma 2.3). It is the sup factor of the product estimate and of the sup
alternative of the nonlocal terms. Proof: the sup bound `abs_supWeightedRemainder_le` of
`ρ_f f_A`; the quotient `ψ_f/ρ_f` changes the weight. -/
theorem abs_weightedRemainder_le {A : VelocityApproximation} {v : VelocityBudget A}
    (hv : VelocityCertificates A v) {ω ψ : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd ω)
    (hψ : IsHalfPlaneStream ω ψ) (f : VelocityComponent) (k : Fin 3) {E : ℝ} (hE0 : 0 ≤ E)
    (hctrl : velocityControl (v.supGamma k) f.holderSwitch (velocityNormWeight k) ω quadrant
      upperHalfPlane ≤ ENNReal.ofReal E) {a : ℝ^2} (ha : a ∈ quadrant) :
    |f.seminormWeight a * A.remainder ω ψ f a| ≤
      f.seminormWeight a / f.supWeight a * max (v.sup f k a) 0 * E := by
  have h' := abs_supWeightedRemainder_le hv hodd hψ f k hE0 hctrl ha
  have hρ := f.supWeight_pos (ne_zero_of_mem_quadrant ha)
  have hψf := f.seminormWeight_pos (ne_zero_of_mem_quadrant ha)
  rw [abs_mul, abs_of_pos hρ] at h'
  rw [abs_mul, abs_of_pos hψf, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hρ]
  nlinarith [abs_nonneg (A.remainder ω ψ f a)]

/-! ### The decomposition of the weighted bad terms -/

namespace FrozenProfile

variable (P : FrozenProfile)

/-- `(B_op(U, W̄) without strain)ⱼ = Σ_f U_f (profileFactor j f)`, Part I (5.5). -/
theorem velocityTerm_zero_state_component (U : VelocityComponent → ℝ^2 → ℝ) (j : Fin 3)
    (x : ℝ^2) : (velocityTerm U 0 P.state).component j x =
      ∑ m, U (velocityComponents m) x * P.profileFactor j (velocityComponents m) x := by
  fin_cases j <;>
    simp [velocityTerm, transportTerm, profileFactor, velocityComponents, Fin.sum_univ_five,
      PerturbationState.component] <;> ring

/-- `(B_op(U, W̄) without strain)ⱼ ψⱼ = Σ_f (ψ_f U_f) p_{j,f}` off the origin, Part I (D.12). -/
theorem velocityTerm_zero_state_mul_holderWeight (U : VelocityComponent → ℝ^2 → ℝ) (j : Fin 3)
    {x : ℝ^2} (hx : x ≠ 0) : (velocityTerm U 0 P.state).component j x * holderWeight j x =
      ∑ m, (velocityComponents m).seminormWeight x * U (velocityComponents m) x *
        P.nonlocalCoefficient j (velocityComponents m) x := by
  rw [velocityTerm_zero_state_component, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h := ((velocityComponents m).seminormWeight_pos hx).ne'
  rw [nonlocalCoefficient]
  field_simp

/-- The weighted coupling terms are `κⱼ (Wπ(j) ψπ(j))` off the origin, Part I (D.13). -/
theorem numericalCoupling_mul_holderWeight (W : PerturbationState) (j : Fin 3) {x : ℝ^2}
    (hx : x ≠ 0) : (P.numericalCoupling W).component j x * holderWeight j x =
      P.couplingCoefficient j x *
        (W.component (couplingIndex j) x * holderWeight (couplingIndex j) x) := by
  have h1 := (holderWeight_pos 1 hx).ne'
  have h12 := congrFun holderWeight_one_eq_two x
  fin_cases j
  · change W.eta x * holderWeight 0 x =
      holderWeight 0 x / holderWeight 1 x * (W.eta x * holderWeight 1 x)
    field_simp
  · change -P.numericalVelocityDeriv 0 1 x * W.xi x * holderWeight 1 x =
      -P.numericalVelocityDeriv 0 1 x * (W.xi x * holderWeight 2 x)
    rw [h12]; ring
  · change -P.numericalVelocityDeriv 1 0 x * W.eta x * holderWeight 2 x =
      -P.numericalVelocityDeriv 1 0 x * (W.eta x * holderWeight 1 x)
    rw [h12]; ring

/-- The weighted velocity factor `ψ_f U_{f,A}` of the modified bad terms, with
`U_A = u_A(ω₁) + u_A(ε̄₁)` (5.93a). -/
def weightedModifiedRemainder (A : VelocityApproximation) (ω₁ ψ₁ : ℝ^2 → ℝ)
    (f : VelocityComponent) (x : ℝ^2) : ℝ :=
  f.seminormWeight x * P.modifiedRemainder A ω₁ ψ₁ f x

/-- The nonlocal part `Σ_f (ψ_f U_{f,A}) p_{j,f}` of the weighted modified bad term. -/
def nonlocalSum (A : VelocityApproximation) (ω₁ ψ₁ : ℝ^2 → ℝ) (j : Fin 3) (x : ℝ^2) : ℝ :=
  ∑ m, P.weightedModifiedRemainder A ω₁ ψ₁ (velocityComponents m) x *
    P.nonlocalCoefficient j (velocityComponents m) x

/-- **The weighted modified bad terms**, Part I (5.103), (D.12), (D.13): off the origin,
`B_mod,j ψⱼ = κⱼ (W₁,π(j) ψπ(j)) + Σ_f (ψ_f U_{f,A}) p_{j,f}`. It separates the local coupling
term from the nonlocal terms, which are estimated in different ways. Proof: `B_mod` is the
coupling `numericalCoupling` plus the bilinear operator of the remainder `U_A` and the profile
without strain; each part is rewritten with the weights (`numericalCoupling_mul_holderWeight`,
`velocityTerm_zero_state_mul_holderWeight`). -/
theorem modifiedBadTerm_mul_holderWeight (A : VelocityApproximation) (W₁ : PerturbationState)
    (ψ₁ : ℝ^2 → ℝ) (j : Fin 3) {x : ℝ^2} (hx : x ≠ 0) :
    (P.modifiedBadTerm A W₁ ψ₁).component j x * holderWeight j x =
      P.couplingCoefficient j x *
          (W₁.component (couplingIndex j) x * holderWeight (couplingIndex j) x) +
        P.nonlocalSum A W₁.omega ψ₁ j x := by
  have hadd : (P.modifiedBadTerm A W₁ ψ₁).component j x =
      (P.numericalCoupling W₁).component j x +
        (velocityTerm (P.modifiedRemainder A W₁.omega ψ₁) 0 P.state).component j x := by
    rw [modifiedBadTerm, PerturbationState.add_component, Pi.add_apply]
  rw [hadd, add_mul, numericalCoupling_mul_holderWeight P W₁ j hx,
    velocityTerm_zero_state_mul_holderWeight P _ j hx, nonlocalSum]
  rfl

/-! ### The nonlocal terms -/

/-- The product estimate (5.39) on one segment: from `|δV| ≤ Q_V r`, `|δp| ≤ Q_p r` and the sup
bounds of `V`, `|δ(V p)| ≤ min(Q_V |p(a)| + Q_p S_V(c), Q_V |p(c)| + Q_p S_V(a)) r`. -/
theorem abs_mul_sub_mul_le_min {Va Vc pa pc QV Qp SVa SVc r : ℝ}
    (hV : |Va - Vc| ≤ QV * r) (hp : |pa - pc| ≤ Qp * r) (hVa : |Va| ≤ SVa) (hVc : |Vc| ≤ SVc)
    (hr : 0 ≤ r) :
    |Va * pa - Vc * pc| ≤ min (QV * |pa| + Qp * SVc) (QV * |pc| + Qp * SVa) * r := by
  rw [min_mul_of_nonneg _ _ hr]
  refine le_min ?_ ?_
  · calc |Va * pa - Vc * pc| = |(Va - Vc) * pa + Vc * (pa - pc)| := by congr 1; ring
      _ ≤ |Va - Vc| * |pa| + |Vc| * |pa - pc| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ QV * r * |pa| + SVc * (Qp * r) :=
          add_le_add (mul_le_mul_of_nonneg_right hV (abs_nonneg _))
            (mul_le_mul hVc hp (abs_nonneg _) ((abs_nonneg _).trans hVc))
      _ = (QV * |pa| + Qp * SVc) * r := by ring
  · calc |Va * pa - Vc * pc| = |(Va - Vc) * pc + Va * (pa - pc)| := by congr 1; ring
      _ ≤ |Va - Vc| * |pc| + |Va| * |pa - pc| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ QV * r * |pc| + SVa * (Qp * r) :=
          add_le_add (mul_le_mul_of_nonneg_right hV (abs_nonneg _))
            (mul_le_mul hVa hp (abs_nonneg _) ((abs_nonneg _).trans hVa))
      _ = (QV * |pc| + Qp * SVa) * r := by ring

variable {A : VelocityApproximation} {v : VelocityBudget A}

/-- The weighted remainder `ψ_f U_{f,A}` is the perturbative part plus the Poisson-error part. -/
theorem weightedModifiedRemainder_eq (ω₁ ψ₁ : ℝ^2 → ℝ) (f : VelocityComponent) (x : ℝ^2) :
    P.weightedModifiedRemainder A ω₁ ψ₁ f x =
      f.seminormWeight x * A.remainder ω₁ ψ₁ f x + P.poissonVelocityRemainder A f x := by
  simp only [weightedModifiedRemainder, modifiedRemainder, poissonVelocityRemainder,
    Pi.add_apply, mul_add]

/-- The velocity factor on a segment: `|δ(ψ_f U_{f,A})| ≤ velocityQuotientBound · |a_i - c_i|^{1/2}`
and `|ψ_f U_{f,A}(a)| ≤ velocitySupBound`. -/
theorem abs_weightedModifiedRemainder_sub_le (hv : VelocityCertificates A v)
    {ω₁ ψ₁ : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd ω₁) (hψ₁ : IsHalfPlaneStream ω₁ ψ₁)
    (f : VelocityComponent) {E : ℝ} (hE0 : 0 ≤ E)
    (hctrl : velocityControl v.gamma f.holderSwitch (decayWeight 0) ω₁ quadrant upperHalfPlane ≤
      ENNReal.ofReal E) (i : Fin 2) {a c : ℝ^2} (ha : a ∈ quadrant) (hc : c ∈ quadrant)
    (hac : ∀ k ≠ i, a k = c k) :
    |P.weightedModifiedRemainder A ω₁ ψ₁ f a - P.weightedModifiedRemainder A ω₁ ψ₁ f c| ≤
      P.velocityQuotientBound A v f i a c E * |a i - c i| ^ (1 / 2 : ℝ) := by
  have hdist : dist a c = |a i - c i| := by
    rw [HolderSpace.dist_eq_dist_apply hac, Real.dist_eq]
  have h1 := abs_weightedRemainder_sub_le hv hodd hψ₁ f 0 hE0 hctrl i ha hc hac
  have h2 := HolderSpace.abs_sub_eq_holderQuotient_mul (α := 1 / 2)
    (f := P.poissonVelocityRemainder A f) (x := a) (z := c)
  rw [hdist] at h2
  rw [weightedModifiedRemainder_eq, weightedModifiedRemainder_eq, velocityQuotientBound, add_mul]
  calc |f.seminormWeight a * A.remainder ω₁ ψ₁ f a + P.poissonVelocityRemainder A f a -
        (f.seminormWeight c * A.remainder ω₁ ψ₁ f c + P.poissonVelocityRemainder A f c)|
      = |(f.seminormWeight a * A.remainder ω₁ ψ₁ f a -
          f.seminormWeight c * A.remainder ω₁ ψ₁ f c) +
          (P.poissonVelocityRemainder A f a - P.poissonVelocityRemainder A f c)| := by
        congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2.le)

/-- The sup bound of the velocity factor: `|ψ_f U_{f,A}(a)| ≤ velocitySupBound`. -/
theorem abs_weightedModifiedRemainder_le (hv : VelocityCertificates A v)
    {ω₁ ψ₁ : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd ω₁) (hψ₁ : IsHalfPlaneStream ω₁ ψ₁)
    (f : VelocityComponent) {E : ℝ} (hE0 : 0 ≤ E)
    (hctrl : velocityControl v.gamma f.holderSwitch (decayWeight 0) ω₁ quadrant upperHalfPlane ≤
      ENNReal.ofReal E) {a : ℝ^2} (ha : a ∈ quadrant) :
    |P.weightedModifiedRemainder A ω₁ ψ₁ f a| ≤ P.velocitySupBound A v f a E := by
  rw [weightedModifiedRemainder_eq, velocitySupBound]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_weightedRemainder_le hv hodd hψ₁ f 0 hE0 hctrl ha) le_rfl)

/-- **The nonlocal terms on a segment** parallel to the axis `i`: the product estimate with the
velocity certificates, summed over the five velocity quantities. For `a`, `c` in the quadrant
that differ only in the coordinate `i` and `E₁(W₁) ≤ E`,
`|δ(Σ_f (ψ_f U_{f,A}) p_{j,f})(a, c)| ≤ nonlocalSegmentBound · |a_i - c_i|^{1/2}`. The two legs of
a rectangular path use it. Proof: for each velocity quantity the product estimate (5.39), with the
Hölder and sup bounds of the velocity factor and the Hölder quotient of the coefficient
`p_{j,f}`. -/
theorem abs_nonlocalSum_sub_le_segment (hv : VelocityCertificates A v)
    (hγ : v.gamma 0 ≤ 1 / holderCoupling ∧
      v.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling)
    {W₁ : PerturbationState} {ψ₁ : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd W₁.omega)
    (hψ₁ : IsHalfPlaneStream W₁.omega ψ₁) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : energy₁ W₁ ≤ ENNReal.ofReal E) (j : Fin 3) (i : Fin 2) {a c : ℝ^2}
    (ha : a ∈ quadrant) (hc : c ∈ quadrant) (hac : ∀ k ≠ i, a k = c k) :
    |P.nonlocalSum A W₁.omega ψ₁ j a - P.nonlocalSum A W₁.omega ψ₁ j c| ≤
      P.nonlocalSegmentBound A v j i a c E * |a i - c i| ^ (1 / 2 : ℝ) := by
  have hdist : dist a c = |a i - c i| := by
    rw [HolderSpace.dist_eq_dist_apply hac, Real.dist_eq]
  unfold nonlocalSum nonlocalSegmentBound
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  set f := velocityComponents m
  have hctrl := velocityControl_le (v := v) hγ hodd hE f.holderSwitch_le_one
  have hp := HolderSpace.abs_sub_eq_holderQuotient_mul (α := 1 / 2)
    (f := P.nonlocalCoefficient j f) (x := a) (z := c)
  rw [hdist] at hp
  exact abs_mul_sub_mul_le_min
    (abs_weightedModifiedRemainder_sub_le P hv hodd hψ₁ f hE0 hctrl i ha hc hac) hp.le
    (abs_weightedModifiedRemainder_le P hv hodd hψ₁ f hE0 hctrl ha)
    (abs_weightedModifiedRemainder_le P hv hodd hψ₁ f hE0 hctrl hc)
    (Real.rpow_nonneg (abs_nonneg _) _)

/-- The sup bound of the nonlocal terms at a point of the quadrant. -/
theorem abs_nonlocalSum_le (hv : VelocityCertificates A v)
    (hγ : v.gamma 0 ≤ 1 / holderCoupling ∧
      v.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling)
    {W₁ : PerturbationState} {ψ₁ : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd W₁.omega)
    (hψ₁ : IsHalfPlaneStream W₁.omega ψ₁) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : energy₁ W₁ ≤ ENNReal.ofReal E) (j : Fin 3) {a : ℝ^2} (ha : a ∈ quadrant) :
    |P.nonlocalSum A W₁.omega ψ₁ j a| ≤ P.nonlocalSupBound A v j a E := by
  unfold nonlocalSum nonlocalSupBound
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  have hctrl := velocityControl_le (v := v) hγ hodd hE (velocityComponents m).holderSwitch_le_one
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_weightedModifiedRemainder_le P hv hodd hψ₁ _ hE0 hctrl ha) (abs_nonneg _)

/-- **The nonlocal part of (D.12)**: `|δ(Σ_f (ψ_f U_{f,A}) p_{j,f})(x, z)|` is at most
`nonlocalHolderBound`, the better of the two rectangular paths and of the sup bound at the two
points. It is the nonlocal term of the linear Hölder estimate. Proof: each of the three
alternatives is a bound of the difference: the paths through `(z₁, x₂)` and through `(x₁, z₂)` by
the segment bound on their two legs, and the sup bound by the triangle inequality. -/
theorem abs_nonlocalSum_sub_le (hv : VelocityCertificates A v)
    (hγ : v.gamma 0 ≤ 1 / holderCoupling ∧
      v.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling)
    {W₁ : PerturbationState} {ψ₁ : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd W₁.omega)
    (hψ₁ : IsHalfPlaneStream W₁.omega ψ₁) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : energy₁ W₁ ≤ ENNReal.ofReal E) (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) :
    |P.nonlocalSum A W₁.omega ψ₁ j x - P.nonlocalSum A W₁.omega ψ₁ j z| ≤
      P.nonlocalHolderBound A v j x z E := by
  set F := P.nonlocalSum A W₁.omega ψ₁ j
  set w : ℝ^2 := !₂[z 0, x 1]
  set w' : ℝ^2 := !₂[x 0, z 1]
  have hw : w ∈ quadrant := ⟨by simpa [w] using hz.1, by simpa [w] using hx.2⟩
  have hw' : w' ∈ quadrant := ⟨by simpa [w'] using hx.1, by simpa [w'] using hz.2⟩
  have hxw : ∀ k ≠ (0 : Fin 2), x k = w k := by
    intro k hk; fin_cases k
    · exact absurd rfl hk
    · simp [w]
  have hwz : ∀ k ≠ (1 : Fin 2), w k = z k := by
    intro k hk; fin_cases k
    · simp [w]
    · exact absurd rfl hk
  have hxw' : ∀ k ≠ (1 : Fin 2), x k = w' k := by
    intro k hk; fin_cases k
    · simp [w']
    · exact absurd rfl hk
  have hw'z : ∀ k ≠ (0 : Fin 2), w' k = z k := by
    intro k hk; fin_cases k
    · exact absurd rfl hk
    · simp [w']
  have seg := fun i a c ha hc hac ↦
    abs_nonlocalSum_sub_le_segment P hv hγ hodd hψ₁ hE0 hE j i (a := a) (c := c) ha hc hac
  refine le_min (le_min ?_ ?_) ?_
  -- the path through the corner `(z₁, x₂)`
  · calc |F x - F z| ≤ |F x - F w| + |F w - F z| := abs_sub_le _ _ _
      _ ≤ P.nonlocalSegmentBound A v j 0 x w E * |x 0 - w 0| ^ (1 / 2 : ℝ) +
            P.nonlocalSegmentBound A v j 1 w z E * |w 1 - z 1| ^ (1 / 2 : ℝ) :=
          add_le_add (seg 0 x w hx hw hxw) (seg 1 w z hw hz hwz)
      _ = _ := by simp [w]
  -- the path through the corner `(x₁, z₂)`
  · calc |F x - F z| ≤ |F x - F w'| + |F w' - F z| := abs_sub_le _ _ _
      _ ≤ P.nonlocalSegmentBound A v j 1 x w' E * |x 1 - w' 1| ^ (1 / 2 : ℝ) +
            P.nonlocalSegmentBound A v j 0 w' z E * |w' 0 - z 0| ^ (1 / 2 : ℝ) :=
          add_le_add (seg 1 x w' hx hw' hxw') (seg 0 w' z hw' hz hw'z)
      _ = _ := by simp [w']
  -- the sup bound at the two points
  · exact (abs_sub _ _).trans (add_le_add (abs_nonlocalSum_le P hv hγ hodd hψ₁ hE0 hE j hx)
      (abs_nonlocalSum_le P hv hγ hodd hψ₁ hE0 hE j hz))

/-! ### The coupling terms and the damping difference -/

/-- **The local part of (D.13)**: `g_j(h) |δ(κⱼ W₁,π(j) ψπ(j))(x, z)| ≤ localHolderBound`, with the
partner's Hölder seminorm and the coefficient at `x` or at `z` (Part I (5.48), (5.49), (5.51)), or
with its weighted sup norm at the two points ((5.50)). It is the coupling term of the linear
Hölder estimate. Proof: the two product splittings of `δ(κⱼ J)`, `J = W₁,π(j) ψπ(j)`, with
`|δκⱼ|` bounded by the rectangular path estimate, `|δJ|` by the Hölder seminorm of the partner and
`|J|` by its weighted sup bound; for the sup form, the triangle inequality. -/
theorem holderGap_mul_abs_coupling_sub_le {W₁ : PerturbationState} {E : ℝ} (hE0 : 0 ≤ E)
    {j : Fin 3} {x z : ℝ^2} (hc : IsHolderPairControlled W₁ E j x z) (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) (hxz : x ≠ z) :
    holderGap j (x - z) *
        |P.couplingCoefficient j x *
            (W₁.component (couplingIndex j) x * holderWeight (couplingIndex j) x) -
          P.couplingCoefficient j z *
            (W₁.component (couplingIndex j) z * holderWeight (couplingIndex j) z)| ≤
      P.localHolderBound j x z E := by
  set k := couplingIndex j
  set κ := P.couplingCoefficient j
  set J : ℝ^2 → ℝ := fun y ↦ W₁.component k y * holderWeight k y
  have hg := holderGap_nonneg j (x - z)
  -- the factors: `|δJ|` by the Hölder seminorm of the partner, `|δκ|` by the rectangular paths,
  -- `|J|` at the two points by the weighted sup bounds
  have hδJ : |J x - J z| ≤ E / (holderScale k * holderGap k (x - z)) :=
    abs_sub_mul_holderWeight_le_div hE0 k (hc.holder k) hx hz hxz
  have hδκ : |κ x - κ z| ≤ HolderSpace.boxBound (1 / 2) κ 1 x z (x - z) :=
    HolderSpace.abs_sub_le_boxBound
  have hJx : |J x| ≤ holderWeight k x / decayWeight k x * E :=
    abs_mul_holderWeight_le k hx (hc.sup k (Or.inr rfl) x (by simp))
  have hJz : |J z| ≤ holderWeight k z / decayWeight k z * E :=
    abs_mul_holderWeight_le k hz (hc.sup k (Or.inr rfl) z (by simp))
  have hsplit := HolderSpace.abs_mul_sub_mul_le (f := κ) (g := J) (x := x) (z := z)
  have hb : 0 ≤ HolderSpace.boxBound (1 / 2) κ 1 x z (x - z) := (abs_nonneg _).trans hδκ
  unfold localHolderBound
  refine le_min (le_min ?_ ?_) ?_
  -- the splitting with the coefficient at `x` and the value of `J` at `z`
  · calc holderGap j (x - z) * |κ x * J x - κ z * J z|
        ≤ holderGap j (x - z) * (|κ x - κ z| * |J z| + |J x - J z| * |κ x|) :=
          mul_le_mul_of_nonneg_left (hsplit.trans (min_le_right _ _)) hg
      _ ≤ holderGap j (x - z) * (HolderSpace.boxBound (1 / 2) κ 1 x z (x - z) *
            (holderWeight k z / decayWeight k z * E) +
            E / (holderScale k * holderGap k (x - z)) * |κ x|) := by
          gcongr
      _ = _ := by ring
  -- the splitting with the coefficient at `z` and the value of `J` at `x`
  · calc holderGap j (x - z) * |κ x * J x - κ z * J z|
        ≤ holderGap j (x - z) * (|κ x - κ z| * |J x| + |J x - J z| * |κ z|) :=
          mul_le_mul_of_nonneg_left (hsplit.trans (min_le_left _ _)) hg
      _ ≤ holderGap j (x - z) * (HolderSpace.boxBound (1 / 2) κ 1 x z (x - z) *
            (holderWeight k x / decayWeight k x * E) +
            E / (holderScale k * holderGap k (x - z)) * |κ z|) := by
          gcongr
      _ = _ := by ring
  -- the sup form: the two products are bounded separately
  · calc holderGap j (x - z) * |κ x * J x - κ z * J z|
        ≤ holderGap j (x - z) * (|κ x| * |J x| + |κ z| * |J z|) := by
          refine mul_le_mul_of_nonneg_left ?_ hg
          rw [← abs_mul, ← abs_mul]
          exact abs_sub _ _
      _ ≤ holderGap j (x - z) * (|κ x| * (holderWeight k x / decayWeight k x * E) +
            |κ z| * (holderWeight k z / decayWeight k z * E)) := by
          gcongr
      _ = _ := by ring

/-- **The damping difference** of (5.45), (5.46):
`|δ(d^num_{j,L}(ψⱼ)) gⱼ(h) (W₁ⱼ ψⱼ)(p')| ≤ dampingDifferenceBound`. It is the first term of the
linear Hölder estimate. Proof: the weighted sup bound of `W₁ⱼ` at `p'`, converted to the Hölder
weight by `abs_mul_holderWeight_le`; the difference of the damping is explicit. -/
theorem abs_dampingDifference_le {W₁ : PerturbationState} {E : ℝ} {j : Fin 3} {x z : ℝ^2}
    (hc : IsHolderPairControlled W₁ E j x z) (base : Bool) (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) :
    |(P.dampingCoefficient j (holderWeight j) x - P.dampingCoefficient j (holderWeight j) z) *
        holderGap j (x - z) *
        (W₁.component j (if base then z else x) * holderWeight j (if base then z else x))| ≤
      P.dampingDifferenceBound j base x z E := by
  have hp : (if base then z else x) ∈ quadrant := by cases base <;> simp [hx, hz]
  have hJ := abs_mul_holderWeight_le j hp
    (hc.sup j (Or.inl rfl) _ (by cases base <;> simp))
  rw [abs_mul, abs_mul, abs_of_nonneg (holderGap_nonneg j _), dampingDifferenceBound,
    mul_comm |_ - _| (holderGap j (x - z)), mul_assoc _ _ E]
  exact mul_le_mul_of_nonneg_left hJ (mul_nonneg (holderGap_nonneg _ _) (abs_nonneg _))

/-! ### The linear estimate -/

/-- The linear part of the two-point forcing of the `j`-th Hölder component with the base point
`x` (`base = true`) or `z` of the damping, Part I (5.45)-(5.46) and (D.12):
`δ(d^num_{j,L}(ψⱼ)) gⱼ(h) (W₁ⱼ ψⱼ)(p') + δ(B_mod,j ψⱼ) gⱼ(h)`, `h = x - z`, `p'` the other point. -/
def linearHolderForcing (A : VelocityApproximation) (j : Fin 3) (base : Bool)
    (W₁ : PerturbationState) (ψ₁ : ℝ^2 → ℝ) (x z : ℝ^2) : ℝ :=
  (P.dampingCoefficient j (holderWeight j) x - P.dampingCoefficient j (holderWeight j) z) *
      holderGap j (x - z) *
      (W₁.component j (if base then z else x) * holderWeight j (if base then z else x)) +
    ((P.modifiedBadTerm A W₁ ψ₁).component j x * holderWeight j x -
      (P.modifiedBadTerm A W₁ ψ₁).component j z * holderWeight j z) * holderGap j (x - z)

/-- **The linear weighted Hölder estimate**, Part I (D.12), (D.13) and the first line of (D.15):
for distinct points of the open quadrant, a perturbation `W₁` whose vorticity component is odd in
`x₁` on the closed upper half-plane with half-plane stream function `ψ₁`, and the energy controls
of the pair at level `E`,
`μ_{h,j} |δ(d^num) gⱼ (W₁ⱼψⱼ)(p') + δ(B_mod,j ψⱼ) gⱼ| ≤ linearHolderBound j base x z E`, given the
velocity certificates with `γ ≤ (1/τ₁, g₁(0, 1)/τ₁)`. With a table of (D.16) above
`linearHolderBound`, this is the linear half of the Hölder part of the bootstrap hypothesis
(`FrozenProfile.holder_budget`). Proof: the weighted bad term is the coupling term plus the
nonlocal sum (`modifiedBadTerm_mul_holderWeight`), so the forcing has three terms, bounded by
`abs_dampingDifference_le`, `holderGap_mul_abs_coupling_sub_le` and `abs_nonlocalSum_sub_le`. The
nonlocal sum reads only `ω₁`, so the last bound is applied to the state `(ω₁, 0, 0)`. -/
theorem holderScale_mul_abs_linearHolderForcing_le (hv : VelocityCertificates A v)
    (hγ : v.gamma 0 ≤ 1 / holderCoupling ∧
      v.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling)
    {W₁ : PerturbationState} {ψ₁ : ℝ^2 → ℝ} (hodd : IsTangentiallyOdd W₁.omega)
    (hψ₁ : IsHalfPlaneStream W₁.omega ψ₁) {E : ℝ} (hE0 : 0 ≤ E) {j : Fin 3} {x z : ℝ^2}
    (hc : IsHolderPairControlled W₁ E j x z) (base : Bool) (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) (hxz : x ≠ z) :
    (holderScale j : ℝ) * |P.linearHolderForcing A j base W₁ ψ₁ x z| ≤
      P.linearHolderBound A v j base x z E := by
  have hg := holderGap_nonneg j (x - z)
  set k := couplingIndex j
  set L : ℝ^2 → ℝ := fun y ↦ P.couplingCoefficient j y * (W₁.component k y * holderWeight k y)
  set F := P.nonlocalSum A W₁.omega ψ₁ j
  set D := (P.dampingCoefficient j (holderWeight j) x -
      P.dampingCoefficient j (holderWeight j) z) * holderGap j (x - z) *
    (W₁.component j (if base then z else x) * holderWeight j (if base then z else x))
  have hBx := P.modifiedBadTerm_mul_holderWeight A W₁ ψ₁ j (ne_zero_of_mem_quadrant hx)
  have hBz := P.modifiedBadTerm_mul_holderWeight A W₁ ψ₁ j (ne_zero_of_mem_quadrant hz)
  -- the forcing is the damping difference `D` plus the differences of the coupling term `L` and of
  -- the nonlocal sum `F`, each times the gap weight
  have heq : P.linearHolderForcing A j base W₁ ψ₁ x z =
      D + (L x - L z) * holderGap j (x - z) + (F x - F z) * holderGap j (x - z) := by
    rw [linearHolderForcing, hBx, hBz]
    ring
  -- the bounds of the three terms; the nonlocal sum reads `ω₁` only
  have hD := P.abs_dampingDifference_le hc base hx hz
  have hL := P.holderGap_mul_abs_coupling_sub_le hE0 hc hx hz hxz
  have hF := P.abs_nonlocalSum_sub_le (W₁ := ⟨W₁.omega, 0, 0⟩) hv hγ hodd hψ₁ hE0 hc.vorticity j
    hx hz
  have hμ : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  rw [heq, linearHolderBound]
  refine mul_le_mul_of_nonneg_left ?_ hμ
  have h1 : |(L x - L z) * holderGap j (x - z)| = holderGap j (x - z) * |L x - L z| := by
    rw [abs_mul, abs_of_nonneg hg, mul_comm]
  have h2 : |(F x - F z) * holderGap j (x - z)| = holderGap j (x - z) * |F x - F z| := by
    rw [abs_mul, abs_of_nonneg hg, mul_comm]
  calc |D + (L x - L z) * holderGap j (x - z) + (F x - F z) * holderGap j (x - z)|
      ≤ |D + (L x - L z) * holderGap j (x - z)| + |(F x - F z) * holderGap j (x - z)| :=
        abs_add_le _ _
    _ ≤ |D| + |(L x - L z) * holderGap j (x - z)| + |(F x - F z) * holderGap j (x - z)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ = |D| + holderGap j (x - z) * |L x - L z| + holderGap j (x - z) * |F x - F z| := by
        rw [h1, h2]
    _ ≤ P.dampingDifferenceBound j base x z E + P.localHolderBound j x z E +
          holderGap j (x - z) * P.nonlocalHolderBound A v j x z E :=
        add_le_add (add_le_add hD hL) (mul_le_mul_of_nonneg_left hF hg)
    _ = _ := by ring

end FrozenProfile

end Boussinesq.BoundaryBlowup
