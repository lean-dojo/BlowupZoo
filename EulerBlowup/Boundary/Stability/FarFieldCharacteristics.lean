/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FarFieldBounds
public import EulerBlowup.Boundary.Stability.StateEvolution

/-!
# The outer characteristics of `ξ₁ ρ` and Proposition 6.15

## Motivation

Why do the two components `ξ₁ ρ` of the energy `E_{4,m}` beyond the circle `|x| = ν/2` solve a
damped transport equation along paths that start at the initial time or on the circle, and how
large are the damping and the forcing along these paths? This module proves that the paths exist
and derives the far-field estimate of the bootstrap (step 4 of the Euler outline, Part I,
Proposition 6.15; questions `bb-steps` and `bb-euler`).

## The idea

Beyond `|x| = ν/2` the components `ξ₁ ρ`, `ρ = φ_{3,m}, φ_{g,3,m}`, of `E_{4,m}` solve the outer
equation (6.94) along the characteristics of `c̄_l x + u_tot`, with the damping `-D(ρ)` of
(6.95)-(6.96) and the forcing `ρ G`. On the active support `|x| ≤ 2 S(t)` both are the explicit
expressions `outerDamping` and `SplitHistory.outerForcing`; beyond it `ξ₁ = 0` (the solution,
the truncated profile and `Ŵ₂` vanish there), so the equation holds with zero forcing and any
damping, and the damping `λ/2` is used. This file proves the existence of such inflow paths
(`outerCharacteristics`): they are the backward characteristics of the particle field of the
history, followed back to their last time on the circle, and along them the outer equation is the
`y`-derivative of the temperature equation
(`SplitHistory.IsSupportedHistory.hasFDerivAt_partialDeriv_temperature`, which rests on
`SplitHistory.IsSupportedHistory.hasDerivAt_partialDeriv_temperature`). It then derives the
far-field estimate `OuterEstimate` of the bootstrap: the forcing bound (6.100)-(6.101)
(`exists_abs_outerForcing_le`), the velocity decay (6.97) on the support
(`exists_abs_velocity_le_of_outerDomain`) and the damping (6.98)-(6.99)
(`outerEstimate_of_farField`).

The outer equation comes out as follows. Beyond the modes `ξ₁ = ∂ᵧθ - ∂ᵧθ̄₀`. The temperature
solves `∂ₜθ + V·∇θ = c_θ θ` with `V = c_l x + u_tot` and `c_θ = c_l + 2 c_ω`. Its `y`-derivative
is `∂ₜ∂ᵧθ + V·∇∂ᵧθ = 2 c_ω ∂ᵧθ - ∂ᵧu_tot·∇θ`, since `∂ᵧV = (∂ᵧu_tot,0, c_l + ∂ᵧu_tot,1)`. The
product rule with the weight `ρ` then gives (6.94). The particle field of the history is the
transport field `V` on the active support, it is Lipschitz and tangent to the wall and to the
axis, so its backward characteristics exist and stay in the open quadrant.

## Main results

* `SplitHistory.outerDampingField`, `SplitHistory.outerForcingField`: the damping and the forcing
  of the outer equation, explicit on the active support (definitions).
* `OuterCharacteristics`: the outer components solve their equations along inflow paths through
  the circle `|x| = ν/2` with these dampings and forcings (definition of a statement about all
  `ν ≥ ν₁`, all `δ ≤ ν₁⁻¹` and all bootstrap histories).
* `SplitHistory.outerDerivative`, `SplitHistory.IsBootstrapHistory.hasFDerivAt_outer`: the
  derivative in space and time of `ξ₁ ρ` beyond the modes (a definition, and its proof for all
  bootstrap histories at the times of `(0, T₀)`);
  `SplitHistory.IsBootstrapHistory.outerDerivative_eq_of_le` (the outer equation (6.94) on the
  active support) and `SplitHistory.IsBootstrapHistory.outerDerivative_eq_zero` (beyond it).
* `outerCharacteristics`: **the outer characteristics** for `ν₁ > 4 L₂` (all profiles with
  `P.Spec`, all data and cutoffs, all bootstrap histories; Assumption 2 is not used).
* `outerEstimate_of_characteristics`: **Proposition 6.15** in the form used by the bootstrap:
  from the characteristics, the weighted bound of `ω̂₂`, the rate estimate, `c̄_l ≥ 0` and the
  margin `λ = farDampingMargin P > 0`, the outer dampings are at least `λ/2` and the forcings at
  most `C_G ν^{-1/32}` for large `ν` (all profiles with `P.Spec`, all data and cutoffs with these
  hypotheses; the constant `C_G` and the threshold exist, are chosen before `ν`, `δ`, the history
  and the time, and are not computed).

## Relations

The damping `outerDamping`, the margin `farDampingMargin`, the statements `OuterEstimate` and
`FarFieldEstimates` and the theorem `outerEstimate_of_farField` are in `FarField.lean`. The
forcing `SplitHistory.outerForcing`, the identity
`SplitHistory.IsBootstrapHistory.partialDeriv_temperature_eq` and the two bounds
`exists_abs_outerForcing_le`, `exists_abs_velocity_le_of_outerDomain` are in
`FarFieldBounds.lean`. The tendency `SplitHistory.temperatureTendency` and the derivatives of the
temperature in time are in `StateEvolution.lean`. The particle field is `IsRescaledParticleField`
(`RescaledParticleField.lean`), with its backward characteristics from
`IsRescaledParticleField.exists_isTangentLipschitzField` and
`IsTangentLipschitzField.exists_backward_characteristic` of PDEAtlas. The inflow paths are built
by `SolvesAlongInflowPaths.of_hasFDerivWithinAt` of PDEAtlas. `RateEstimate` and
`FiniteRankVorticityBound` are in `Rate.lean`.

`exists_modifiedEnergy₄_lt_of_certificates` (`NonlinearStability.lean`) applies
`outerCharacteristics` and `outerEstimate_of_characteristics` and passes the estimate to the
abstract bootstrap `modifiedEnergy₄_lt_of_certificates` (`Bootstrap.lean`). No module other than
`NonlinearStability.lean` uses a declaration of this module.

## What stays open

The hypotheses of `outerEstimate_of_characteristics` are not hypotheses of the Euler theorems:
`exists_modifiedEnergy₄_lt_of_certificates` supplies them from `P.Spec`, the bundle and the
vorticity budgets of the modes (`ModeVorticityCertificates`, a field of `CylinderCertificates`).
The support of the modes comes from the bundle (`Certificates.spaceTime`), the weighted bound of
`ω̂₂` from `finiteRankVorticityBound_of_certificates` (`FiniteRankVorticity.lean`), the rate
estimate from `exists_rateEstimate` (`Rate.lean`), `c̄_l ≥ 0` from the field `spatialRate_nonneg`
of the far-field bounds of the bundle, and `λ > 0` from the theorem `farDampingMargin_pos`
(`NonlinearStability.lean`). The constant `C_G` and the thresholds are not computed. The
equations along paths are proved on `[ε, T₀]` for every `ε > 0`, not from time zero: the time
derivative of `∂ᵧθ` is proved at the times of `(0, T₀)`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Proposition 6.15 and
  (6.93)-(6.101).
-/

@[expose] public noncomputable section

open PDE (contDiffAt_partialDeriv fderiv_apply_eq_sum_partialDeriv_mul partialDeriv_apply)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open Boussinesq.HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

namespace SplitHistory

variable (S : SplitHistory) (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ)

/-- The damping of the outer equation for `ξ₁ ρ`, `ρ = farWeight j`: the damping `-D(ρ)` of the
transport field `c_l x + u_tot` (`outerDamping`) on the active support `|x| ≤ 2 S(t)`, and `λ/2`
(`λ = farDampingMargin P`) beyond it, where `ξ₁ = 0`. Beyond the support every damping would do;
the value `λ/2` is the lower bound that the far-field estimate proves on the support. -/
def outerDampingField (j : Fin 2) (x : ℝ^2) (t : ℝ) : ℝ :=
  if ‖x‖ ≤ 2 * S.support t then outerDamping (S.cl t) (S.cω t) (S.velocity t) j x
  else farDampingMargin P / 2

/-- The forcing of the outer equation for `ξ₁ ρ`: the weighted forcing `ρ G` of (6.94)-(6.95)
(`SplitHistory.outerForcing`) on the active support `|x| ≤ 2 S(t)`, and zero beyond it. -/
def outerForcingField (j : Fin 2) (x : ℝ^2) (t : ℝ) : ℝ :=
  if ‖x‖ ≤ 2 * S.support t then S.outerForcing P χ ν j x t else 0

end SplitHistory

/-- **The outer characteristics**, Part I, proof of Proposition 6.15: for every `ν ≥ ν₁`,
`δ ≤ ν₁⁻¹` and bootstrap history, on `[ε, T₀]` for every `ε > 0`, the outer components `ξ₁ ρ`
solve their equations along inflow paths of the outer domain through the circle `|x| = ν/2`, with
the dampings `outerDampingField` and the forcings `outerForcingField`. It holds for `ν₁ > 4 L₂`
(`outerCharacteristics`), where `L₂` is the support size of the modes. -/
def OuterCharacteristics (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ) (ν₂ ν₁ : ℝ) :
    Prop :=
  ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
    ∀ ε, 0 < ε → ε ≤ S.horizon → ∀ j, SolvesAlongInflowPaths (outerDomain ν) (inflowSet ν)
      (S.outerDampingField P j) (S.outerForcingField P χ ν j)
      (fun x t ↦ (S.remainder t).xi x * farWeight j x) ε S.horizon

variable {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ}

/-! ### The outer equation along the characteristics of the particle field -/

namespace SplitHistory

/-- The derivative in space and time of the outer component `ξ₁ ρ`, `ρ = farWeight j`, at a point
`(p, t)` beyond the modes, where `ξ₁ = ∂_yθ - ∂_yθ̄₀`: the product rule with the time derivative
`∂ₜ∂_yθ = ∂_y(c_θ θ - (c_l x + u_tot)·∇θ)`. -/
def outerDerivative (S : SplitHistory) (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) (j : Fin 2)
    (p : ℝ^2) (t : ℝ) : ℝ^2 × ℝ →L[ℝ] ℝ :=
  ((∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z t) p -
      (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) p) •
      (fderiv ℝ (farWeight j) p).comp (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ) +
    farWeight j p • ((fderiv ℝ (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z t) p).comp
        (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ) +
      ((∂[(1 : Fin 2)] (S.temperatureTendency t)) p • (1 : ℝ →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.snd ℝ (ℝ^2) ℝ) -
      (fderiv ℝ (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) p).comp
        (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ))

/-- The outer derivative in a direction `(w, 1)` of space and time: the derivative of `ξ₁ ρ` along
a path with the velocity `w`. -/
theorem outerDerivative_apply (S : SplitHistory) (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ)
    (j : Fin 2) (p : ℝ^2) (t : ℝ) (w : ℝ^2) :
    S.outerDerivative P χ ν j p t (w, 1) =
      ((∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z t) p -
          (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) p) * fderiv ℝ (farWeight j) p w +
        farWeight j p * (fderiv ℝ (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z t) p w +
          (∂[(1 : Fin 2)] (S.temperatureTendency t)) p -
          fderiv ℝ (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) p w) := by
  simp [outerDerivative, smul_eq_mul]

variable {S : SplitHistory} {ν ν₂ δ : ℝ}

/-- The truncated temperature is `C⁴` near every point of the open upper half-plane. -/
private theorem contDiffAt_truncatedProfile_snd (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    {p : ℝ^2} (hp : 0 < p 1) : ContDiffAt ℝ 4 (truncatedProfile P χ ν).2 p :=
  (contDiffOn_truncatedProfile hP hχ).2.contDiffAt
    (mem_of_superset (isOpen_upperHalfPlane.mem_nhds hp) upperHalfPlane_subset_closed)

/-- **The outer component is jointly differentiable beyond the modes**: at a time `t ∈ (0, T₀)`
and a point `p` of the open upper half-plane with `2 L₂ < ‖p‖`, `ξ₁ ρ` has the derivative
`outerDerivative`. This is the differentiability in space and time that the construction of the
inflow paths needs (`outerCharacteristics`). Proof: near `(p, t)` the component is
`(∂ᵧθ - ∂ᵧθ̄₀) ρ` (`partialDeriv_temperature_eq`); `∂ᵧθ` is differentiable in space and time
(`hasFDerivAt_partialDeriv_temperature`), and `∂ᵧθ̄₀` and `ρ` are differentiable in space. -/
theorem IsBootstrapHistory.hasFDerivAt_outer (h : S.IsBootstrapHistory P D χ ν ν₂ δ)
    (hP : P.Spec) {sd : ℝ} {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D sd b)
    {t : ℝ} (ht : t ∈ Ioo 0 S.horizon) {p : ℝ^2} (hp : 0 < p 1) (hpL : 2 * b.support < ‖p‖)
    (j : Fin 2) :
    HasFDerivAt (fun q : ℝ^2 × ℝ ↦ (S.remainder q.2).xi q.1 * farWeight j q.1)
      (S.outerDerivative P χ ν j p t) (p, t) := by
  obtain ⟨_, _, _, _, _, _, hA, _⟩ := h.admissible
  have hχ := hA.cutoff
  have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hp
  -- the three factors `∂ᵧθ`, `∂ᵧθ̄₀` and `ρ` are differentiable in space and time at `(p, t)`
  have hΘ := h.toIsSupportedHistory.hasFDerivAt_partialDeriv_temperature ht hp 1
  have hpr : HasFDerivAt (fun q : ℝ^2 × ℝ ↦ (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) q.1)
      ((fderiv ℝ (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) p).comp
        (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ)) (p, t) := by
    have hd : DifferentiableAt ℝ (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) p :=
      (contDiffAt_partialDeriv 3 ((contDiffAt_truncatedProfile_snd hP hχ hp).of_le
        (by norm_num)) 1).differentiableAt (by norm_num)
    have h' := hd.hasFDerivAt.comp (p, t) (hasFDerivAt_fst (𝕜 := ℝ) (p := (p, t)))
    exact h'
  have hρ : HasFDerivAt (fun q : ℝ^2 × ℝ ↦ farWeight j q.1)
      ((fderiv ℝ (farWeight j) p).comp (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ)) (p, t) := by
    have h' := (hasFDerivAt_farWeight j hp0).differentiableAt.hasFDerivAt.comp (p, t)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (p, t)))
    exact h'
  have hmul := (hΘ.sub hpr).mul hρ
  -- near `(p, t)` the outer component is `(∂ᵧθ - ∂ᵧθ̄₀) ρ`, since `Ŵ₂` vanishes beyond the modes
  have hopen : IsOpen ({x : ℝ^2 | 0 < x 1 ∧ 2 * b.support < ‖x‖} ×ˢ Ioo 0 S.horizon) :=
    ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
      ℝ^2 →L[ℝ] ℝ).continuous).inter (isOpen_lt continuous_const continuous_norm)).prod
        isOpen_Ioo
  have heq : (fun q : ℝ^2 × ℝ ↦ (S.remainder q.2).xi q.1 * farWeight j q.1) =ᶠ[𝓝 (p, t)]
      fun q ↦ ((∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z q.2) q.1 -
        (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) q.1) * farWeight j q.1 := by
    filter_upwards [hopen.mem_nhds ⟨⟨hp, hpL⟩, ht⟩] with q hq
    have he := (h.partialDeriv_temperature_eq hP hχ hb (Ioo_subset_Icc_self hq.2) hq.1.1
      hq.1.2).2
    change (S.remainder q.2).xi q.1 * farWeight j q.1 =
      ((∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z q.2) q.1 -
        (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) q.1) * farWeight j q.1
    rw [he]
    ring
  exact hmul.congr_of_eventuallyEq heq

/-- **The outer equation at a point of the active support**: for `t ∈ (0, T₀)` and `p` in the
open quadrant with `2 L₂ < ‖p‖ ≤ 2 S(t)`, along the particle field (the transport field
`c_l x + u_tot` there) the derivative of `ξ₁ ρ` is `D(ρ) ξ₁ ρ + ρ G` of (6.94)-(6.95), that is
`-outerDamping · ξ₁ ρ + outerForcing`. This is the outer equation in the form that the inflow
paths need (`outerCharacteristics`). Proof: with `V = c_l x + u_tot` and `c_θ = c_l + 2 c_ω`, the
`y`-derivative of the tendency `c_θ θ - V·∇θ` gives
`∂ₜ∂ᵧθ + V·∇∂ᵧθ = 2 c_ω ∂ᵧθ - ∂ᵧu_tot·∇θ`; then the product rule for `(∂ᵧθ - ∂ᵧθ̄₀) ρ` along
`(V, 1)`, where `ξ₁ = ∂ᵧθ - ∂ᵧθ̄₀` beyond the modes. -/
theorem IsBootstrapHistory.outerDerivative_eq_of_le (h : S.IsBootstrapHistory P D χ ν ν₂ δ)
    (hP : P.Spec) {sd : ℝ} {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D sd b)
    {T : ℝ≥0∞} (hT : S.horizon ∈ lifeSpan T) {v : ℝ → ℝ^2 → ℝ^2}
    (hv : IsRescaledParticleField S.sol S.scale S.cl T v) {t : ℝ} (ht : t ∈ Ioo 0 S.horizon)
    {p : ℝ^2} (hp : p ∈ quadrant) (hpL : 2 * b.support < ‖p‖) (hpS : ‖p‖ ≤ 2 * S.support t)
    (j : Fin 2) :
    S.outerDerivative P χ ν j p t (v t p, 1) =
      -outerDamping (S.cl t) (S.cω t) (S.velocity t) j p *
          ((S.remainder t).xi p * farWeight j p) + S.outerForcing P χ ν j p t := by
  obtain ⟨_, k, _, _, _, T', hA, hT'⟩ := h.admissible
  have hχ := hA.cutoff
  have htI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have htL : t ∈ lifeSpan T' := Icc_subset_lifeSpan hT' htI
  have htL' : t ∈ lifeSpan T := Icc_subset_lifeSpan hT htI
  have hc := hA.solution.scale_pos t htL
  have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0, quadrant] at hp
  have hρ0 : farWeight j p ≠ 0 := (farWeight_pos j hp0).ne'
  -- `p` lies in the region where the particle field is the transport field
  have hsmall : S.scale t * (1 + S.support t) < 1 / 4 ^ 6 :=
    (h.support t htI).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hp8 : ‖p‖ < 1 / (8 * S.scale t) := by
    rw [lt_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hpS hc.le
    nlinarith [norm_nonneg p]
  have hopen : IsOpen {z : ℝ^2 | 0 < z 1 ∧ ‖z‖ < 1 / (8 * S.scale t)} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
      ℝ^2 →L[ℝ] ℝ).continuous).inter (isOpen_lt continuous_norm continuous_const)
  have hnhds := hopen.mem_nhds ⟨hp.2, hp8⟩
  have hvx : v t p = S.cl t • p + S.velocity t p := hv.eq_transportField t htL' p hp.2.le hp8
  -- the velocity near `p` is the particle field minus the dilation
  set U : ℝ^2 → ℝ^2 := fun y ↦ v t y - S.cl t • y with hU
  have hv2 : ContDiff ℝ 2 (v t) := (hv.smooth _ hT).contDiff htI
  have hU2 : ContDiff ℝ 2 U := hv2.sub (contDiff_id.const_smul (S.cl t))
  have hUd : DifferentiableAt ℝ U p := hU2.differentiable (by norm_num) p
  have hUeq : ∀ i : Fin 2, (fun y ↦ S.velocity t y i) =ᶠ[𝓝 p] fun y ↦ U y i := by
    intro i
    filter_upwards [hnhds] with y hy
    simp [hU, hv.eq_transportField t htL' y hy.1.le hy.2, transportField, velocity]
  have hduU (i : Fin 2) : (∂[(1 : Fin 2)] (fun y ↦ S.velocity t y i)) p =
      fderiv ℝ U p (EuclideanSpace.single 1 1) i := by
    rw [((hUeq i).partialDeriv 1).eq_of_nhds, ← partialDeriv_apply 1 i hUd]
    rfl
  have hvU : fderiv ℝ (v t) p (EuclideanSpace.single 1 1) =
      fderiv ℝ U p (EuclideanSpace.single 1 1) + S.cl t • EuclideanSpace.single 1 1 := by
    have hvU' : v t = fun y ↦ U y + S.cl t • id y := by
      funext y
      simp [hU]
    have hd : HasFDerivAt (fun y ↦ U y + S.cl t • id y)
        (fderiv ℝ U p + S.cl t • ContinuousLinearMap.id ℝ (ℝ^2)) p :=
      hUd.hasFDerivAt.add ((hasFDerivAt_id p).const_smul (S.cl t))
    rw [hvU', hd.fderiv]
    simp
  -- the temperature and its derivatives at time `t`
  have hk := hA.order
  have hθ2 : ContDiff ℝ 2 (fun z ↦ S.sol.temperature z t) :=
    ((hA.slices t htL).2.1).of_le (by exact_mod_cast (show 2 ≤ k + 1 by omega))
  have hDΘ : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ S.sol.temperature z t)) p :=
    (hθ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
  have hΘd : DifferentiableAt ℝ (fun z ↦ S.sol.temperature z t) p :=
    hθ2.differentiable (by norm_num) p
  have hsymm := (hθ2.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num)
  set e : ℝ^2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ) with he
  set V : ℝ^2 := S.cl t • p + S.velocity t p with hV
  -- the time derivative of `∂_yθ` from the tendency with the particle field
  have hTeq : S.temperatureTendency t =ᶠ[𝓝 p] fun z ↦
      S.cθ t * S.sol.temperature z t - fderiv ℝ (fun z ↦ S.sol.temperature z t) z (v t z) := by
    filter_upwards [hnhds] with z hz
    rw [temperatureTendency, hv.eq_transportField t htL' z hz.1.le hz.2]
  have hF : HasFDerivAt (fun z ↦
      S.cθ t * S.sol.temperature z t - fderiv ℝ (fun z ↦ S.sol.temperature z t) z (v t z))
      (S.cθ t • fderiv ℝ (fun z ↦ S.sol.temperature z t) p -
        ((fderiv ℝ (fun z ↦ S.sol.temperature z t) p).comp (fderiv ℝ (v t) p) +
          (fderiv ℝ (fderiv ℝ (fun z ↦ S.sol.temperature z t)) p).flip (v t p))) p :=
    (hΘd.hasFDerivAt.const_mul (S.cθ t)).sub
      (hDΘ.hasFDerivAt.clm_apply ((hv2.differentiable (by norm_num)) p).hasFDerivAt)
  -- coordinates
  have hcoord (f : ℝ^2 → ℝ) (w : ℝ^2) :
      fderiv ℝ f p w = (∂[(0 : Fin 2)] f) p * w 0 + (∂[(1 : Fin 2)] f) p * w 1 := by
    rw [fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two]
  -- `∂ᵧ(c_θ θ - V·∇θ) = (c_l + 2 c_ω) ∂ᵧθ - ∂ᵧV·∇θ - ∇²θ(e_y, V)`, with `c_θ = c_l + 2 c_ω`
  have hT1 : (∂[(1 : Fin 2)] (S.temperatureTendency t)) p =
      (S.cl t + 2 * S.cω t) * (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z t) p -
        ((∂[(0 : Fin 2)] fun z ↦ S.sol.temperature z t) p *
            (∂[(1 : Fin 2)] (fun y ↦ S.velocity t y 0)) p +
          (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z t) p *
            ((∂[(1 : Fin 2)] (fun y ↦ S.velocity t y 1)) p + S.cl t) +
          fderiv ℝ (fderiv ℝ (fun z ↦ S.sol.temperature z t)) p e V) := by
    have hT1a : (∂[(1 : Fin 2)] (S.temperatureTendency t)) p = fderiv ℝ (fun z ↦
        S.cθ t * S.sol.temperature z t - fderiv ℝ (fun z ↦ S.sol.temperature z t) z (v t z))
          p e := by
      rw [(hTeq.partialDeriv 1).eq_of_nhds]
      rfl
    have hθ1 : fderiv ℝ (fun z ↦ S.sol.temperature z t) p e =
        (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z t) p := rfl
    have he0 : e 0 = 0 := by simp [he]
    have he1 : e 1 = 1 := by simp [he]
    rw [hT1a, hF.fderiv]
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [hvU, hcoord (fun z ↦ S.sol.temperature z t) (fderiv ℝ U p e + S.cl t • e), hvx,
      hduU 0, hduU 1, (hA.solution.normalization t htL).2.2.2, hθ1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0, he1]
    ring
  -- the second derivative of `θ` is symmetric: `V·∇∂ᵧθ = ∇²θ(e_y, V)`
  have hdθ1 : fderiv ℝ (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z t) p V =
      fderiv ℝ (fderiv ℝ (fun z ↦ S.sol.temperature z t)) p e V := by
    have h1 : HasFDerivAt (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z t)
        ((fderiv ℝ (fun z ↦ S.sol.temperature z t) p).comp (0 : ℝ^2 →L[ℝ] ℝ^2) +
          (fderiv ℝ (fderiv ℝ (fun z ↦ S.sol.temperature z t)) p).flip e) p :=
      hDΘ.hasFDerivAt.clm_apply (hasFDerivAt_const _ p)
    rw [h1.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    exact hsymm.eq _ _
  -- the remainder beyond the modes
  have hxi : (S.remainder t).xi p = (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z t) p -
      (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) p := by
    rw [(h.partialDeriv_temperature_eq hP hχ hb htI hp.2 hpL).2]
    ring
  rw [outerDerivative_apply, outerDamping, outerForcing, hvx, hdθ1, hT1, hxi,
    hcoord (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) V]
  simp only [hV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **The outer equation beyond the active support**: for `t ∈ (0, T₀)` and `p` in the open
quadrant with `2 S(t) < ‖p‖`, the solution and the truncated profile vanish at time `t` on a
neighbourhood of `p`, so `ξ₁ ρ = 0` at `(p, t)` and its derivative in space and time vanishes
there: the spatial derivatives by the vanishing at time `t`, the time derivative by the
differentiated temperature equation, whose tendency vanishes near `p` at time `t`. -/
theorem IsBootstrapHistory.outerDerivative_eq_zero (h : S.IsBootstrapHistory P D χ ν ν₂ δ)
    (hP : P.Spec) {sd : ℝ} {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D sd b)
    (hν : 0 < ν) {t : ℝ} (ht : t ∈ Ioo 0 S.horizon) {p : ℝ^2} (hp : p ∈ quadrant)
    (hpL : 2 * b.support < ‖p‖) (hpS : 2 * S.support t < ‖p‖) (j : Fin 2) (w : ℝ^2) :
    S.outerDerivative P χ ν j p t (w, 1) = 0 ∧ (S.remainder t).xi p = 0 := by
  obtain ⟨_, _, _, _, _, T', hA, hT'⟩ := h.admissible
  have hχ := hA.cutoff
  have htI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have htL : t ∈ lifeSpan T' := Icc_subset_lifeSpan hT' htI
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hνS : ν ≤ S.support t := h.support_ge.trans (S.support_zero_le t)
  -- the solution vanishes near `p` at time `t`
  have hopen : IsOpen {z : ℝ^2 | 0 < z 1 ∧ 2 * S.support t < ‖z‖} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
      ℝ^2 →L[ℝ] ℝ).continuous).inter (isOpen_lt continuous_const continuous_norm)
  have hnhds := hopen.mem_nhds ⟨hp.2, hpS⟩
  have hθ0 : ∀ z ∈ {z : ℝ^2 | 0 < z 1 ∧ 2 * S.support t < ‖z‖},
      (fun y ↦ S.sol.temperature y t) =ᶠ[𝓝 z] 0 := by
    intro z hz
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact (hA.solution.eq_zero_of_supportSize_lt_norm htL hy.1.le (by
      change S.support t < ‖y‖
      linarith)).1
  -- the truncated temperature vanishes beyond `2ν ≤ 2 S(t)`
  have hpr0 : ∀ z ∈ {z : ℝ^2 | 0 < z 1 ∧ 2 * S.support t < ‖z‖},
      (truncatedProfile P χ ν).2 =ᶠ[𝓝 z] 0 := by
    intro z hz
    filter_upwards [hopen.mem_nhds hz] with y hy
    have h2ν : 2 * ν ≤ ‖y‖ := by linarith [hy.2]
    simp only [truncatedProfile_snd, truncationCutoff_eq_zero hχ hν h2ν, zero_mul,
      Pi.zero_apply]
  -- the first derivatives vanish near `p`
  have hd₁ : (∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z t) =ᶠ[𝓝 p] 0 := by
    filter_upwards [hnhds] with z hz
    rw [((hθ0 z hz).partialDeriv 1).eq_of_nhds]
    simp [PDE.partialDeriv]
  have hdp : (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) =ᶠ[𝓝 p] 0 := by
    filter_upwards [hnhds] with z hz
    rw [((hpr0 z hz).partialDeriv 1).eq_of_nhds]
    simp [PDE.partialDeriv]
  have hT0 : S.temperatureTendency t =ᶠ[𝓝 p] 0 := by
    filter_upwards [hnhds] with z hz
    have h1 := hθ0 z hz
    have h0 : S.sol.temperature z t = 0 := h1.self_of_nhds
    rw [temperatureTendency, h1.fderiv_eq, h0]
    simp
  have hxi : (S.remainder t).xi p = 0 := by
    have he := (h.partialDeriv_temperature_eq hP hχ hb htI hp.2 hpL).2
    rw [hd₁.self_of_nhds, hdp.self_of_nhds] at he
    simp only [Pi.zero_apply] at he
    linarith
  refine ⟨?_, hxi⟩
  rw [outerDerivative_apply, hd₁.self_of_nhds, hdp.self_of_nhds, hd₁.fderiv_eq,
    hdp.fderiv_eq, ((hT0.partialDeriv 1).eq_of_nhds)]
  simp [PDE.partialDeriv]

end SplitHistory

/-- **The outer characteristics**, Part I, proof of Proposition 6.15, (6.94)-(6.95): if
`4 L₂ < ν₁`, so that the modes vanish on the outer domain, then for every `ν ≥ ν₁`,
`δ ≤ ν₁⁻¹`, bootstrap history and `ε ∈ (0, T₀]`, the outer components `ξ₁ ρ` solve their equations
along inflow paths through the circle `|x| = ν/2`: the backward characteristics of the particle
field of the history (the transport field `c_l x + u_tot` on the active support), followed back to
their last time on the circle. On `|x| ≤ 2 S(t)` the equation is (6.94) from the temperature
equation; beyond it `ξ₁ ρ` vanishes near the point. Assumption 2 is not used. These paths are what
the far-field estimate of Proposition 6.15 is applied along
(`outerEstimate_of_characteristics`). -/
theorem outerCharacteristics (hP : P.Spec) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) {ν₂ ν₁ : ℝ} (hν₁ : 4 * b.support < ν₁)
    (hν₁0 : 0 < ν₁) : OuterCharacteristics P D χ ν₂ ν₁ := by
  intro ν hν δ hδ S hS ε hε hεT j
  obtain ⟨_, k, _, _, _, T, hA, hT⟩ := hS.admissible
  obtain ⟨v, hv⟩ := hA.particleField
  obtain ⟨K, hK⟩ := hv.exists_isTangentLipschitzField hε.le hT
  have hχ := hA.cutoff
  have hν0 : 0 < ν := hν₁0.trans_le hν
  have hL : ∀ p ∈ outerDomain ν, 2 * b.support < ‖p‖ := fun p hp ↦ by
    have := hp.2
    linarith
  have hsub : Icc ε S.horizon ⊆ Icc 0 S.horizon := Icc_subset_Icc_left hε.le
  change SolvesAlongInflowPaths {x | x ∈ quadrant ∧ ν / 2 ≤ ‖x‖}
    {x | x ∈ quadrant ∧ ‖x‖ = ν / 2} _ _ _ ε S.horizon
  refine SolvesAlongInflowPaths.of_hasFDerivWithinAt (v := v)
    (f' := fun p t ↦ S.outerDerivative P χ ν j p t) continuous_norm ?_ ?_ ?_ ?_
  · -- the backward characteristics of the particle field stay in the open quadrant
    intro t ht p hp
    rw [quadrant_eq_openOrthant] at hp ⊢
    obtain ⟨γ, hγt, hγ, hγo⟩ :=
      hK.exists_backward_characteristic ht (openOrthant_subset_closedOrthant hp)
    exact ⟨γ, hγt, fun s hs ↦ ⟨hγo hp s hs, (hγ s hs).2⟩⟩
  · -- continuity
    have hθc := (hA.continuousOn_partialDeriv_temperature 1).mono
      (prod_mono (subset_univ (outerDomain ν)) (hsub.trans (Icc_subset_lifeSpan hT)))
    have hprc : ContinuousOn (fun q : ℝ^2 × ℝ ↦ (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) q.1)
        (outerDomain ν ×ˢ Icc ε S.horizon) := fun q hq ↦
      ((contDiffAt_partialDeriv 3
        ((SplitHistory.contDiffAt_truncatedProfile_snd hP hχ hq.1.1.2).of_le (by norm_num))
          1).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
    have hρc : ContinuousOn (fun q : ℝ^2 × ℝ ↦ farWeight j q.1)
        (outerDomain ν ×ˢ Icc ε S.horizon) := fun q hq ↦ by
      have hq0 : q.1 ≠ 0 := fun h0 ↦ by have := hq.1.1.2; simp [h0] at this
      exact ((hasFDerivAt_farWeight j hq0).continuousAt.comp
        continuous_fst.continuousAt).continuousWithinAt
    refine ((hθc.sub hprc).mul hρc).congr fun q hq ↦ ?_
    have he := (hS.partialDeriv_temperature_eq hP hχ hb (hsub hq.2) hq.1.1.2 (hL q.1 hq.1)).2
    change (S.remainder q.2).xi q.1 * farWeight j q.1 =
      ((∂[(1 : Fin 2)] fun z ↦ S.sol.temperature z q.2) q.1 -
        (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) q.1) * farWeight j q.1
    rw [he]
    ring
  · -- the derivative in space and time
    intro t ht p hp
    have htI : t ∈ Ioo 0 S.horizon := ⟨hε.trans_le ht.1, ht.2⟩
    exact (hS.hasFDerivAt_outer hP hb htI hp.1.2 (hL p hp) j).hasFDerivWithinAt
  · -- the equation
    intro t ht p hp
    have htI : t ∈ Ioo 0 S.horizon := ⟨hε.trans_le ht.1, ht.2⟩
    by_cases hpS : ‖p‖ ≤ 2 * S.support t
    · rw [hS.outerDerivative_eq_of_le hP hb hT hv htI hp.1 (hL p hp) hpS j]
      simp [SplitHistory.outerDampingField, SplitHistory.outerForcingField, hpS]
    · obtain ⟨h0, hxi⟩ := hS.outerDerivative_eq_zero hP hb hν0 htI hp.1 (hL p hp)
        (not_le.mp hpS) j (v t p)
      rw [h0, hxi]
      simp [SplitHistory.outerForcingField, hpS]

/-- **Part I, Proposition 6.15 for the bootstrap**: from the outer characteristics, the weighted
bound of the vorticity of `Ŵ₂`, the rate estimate, `c̄_l ≥ 0`, the margin
`λ = farDampingMargin P > 0`, `P.Spec` and the support of the modes, there are `C_G ≥ 0` and
`ν₁' ≥ ν₁` such that the far-field estimate holds with the damping `λ/2` and the forcing
`C_G ν^{-1/32}`: on the active support the forcing is bounded by (6.100)-(6.101) and the damping
`-D(ρ)` is at least `λ/2` by (6.97)-(6.99); beyond it the forcing is zero and the damping is
`λ/2`. `exists_modifiedEnergy₄_lt_of_certificates` uses the result for the two outer components
of the energy. Proof: the forcing bound and the velocity decay on the support give the
ingredients `FarFieldEstimates`, and `outerEstimate_of_farField` applies. -/
theorem outerEstimate_of_characteristics (hP : P.Spec) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) {ν₂ CV C₂ ν₁ γ : ℝ} (hν₁ : 1 ≤ ν₁) (hγ : 0 < γ)
    (hC : OuterCharacteristics P D χ ν₂ ν₁) (hV : FiniteRankVorticityBound P D χ ν₂ CV ν₁)
    (hR : RateEstimate P D χ ν₂ C₂ ν₁ γ) (hmargin : 0 < farDampingMargin P)
    (hcl : 0 ≤ P.spatialRate) :
    ∃ CG ν₁', 0 ≤ CG ∧ ν₁ ≤ ν₁' ∧ OuterEstimate P D χ ν₂ CG (farDampingMargin P / 2) ν₁' := by
  obtain ⟨CG, νG, hCG, hνG, hG⟩ := exists_abs_outerForcing_le hP hb hν₁ hV
  obtain ⟨Cu, νU, hCu, hνU, hU⟩ := exists_abs_velocity_le_of_outerDomain hP hν₁ hV
  set ν₁'' := max νG νU with hν₁''
  have hν₁₁'' : ν₁ ≤ ν₁'' := hνG.trans (le_max_left _ _)
  have hν₁pos : 0 < ν₁ := lt_of_lt_of_le one_pos hν₁
  have hF : FarFieldEstimates P D χ ν₂ CG Cu ν₁'' := by
    refine ⟨fun ν hν δ hδ S hS ↦ ⟨S.outerDampingField P, S.outerForcingField P χ ν,
      fun ε hε hεT j ↦ hC ν (hν₁₁''.trans hν) δ (hδ.trans (inv_anti₀ hν₁pos hν₁₁'')) S hS ε hε
        hεT j, fun t ht hrun hmode j x hx ↦ ?_⟩⟩
    have hνG' : νG ≤ ν := (le_max_left _ _).trans hν
    have hνU' : νU ≤ ν := (le_max_right _ _).trans hν
    have hδG : δ ≤ νG⁻¹ :=
      hδ.trans (inv_anti₀ (hν₁pos.trans_le hνG) (le_max_left _ _))
    have hδU : δ ≤ νU⁻¹ :=
      hδ.trans (inv_anti₀ (hν₁pos.trans_le hνU) (le_max_right _ _))
    have hνpos : 0 < ν := hν₁pos.trans_le (hν₁₁''.trans hν)
    have h32 : 0 ≤ ν ^ (-(1 / 32 : ℝ)) := Real.rpow_nonneg hνpos.le _
    by_cases hxS : ‖x‖ ≤ 2 * S.support t
    · have hd : S.outerDampingField P j x t =
          outerDamping (S.cl t) (S.cω t) (S.velocity t) j x := by
        simp [SplitHistory.outerDampingField, hxS]
      have hf : S.outerForcingField P χ ν j x t = S.outerForcing P χ ν j x t := by
        simp [SplitHistory.outerForcingField, hxS]
      rw [hd, hf]
      obtain ⟨-, hu₀, hu₁⟩ := hU ν hνU' δ hδU S hS.toIsSupportedHistory t ht hrun
        (fun s hs ↦ hmode s (Ico_subset_Icc_self hs)) x hx hxS
      exact ⟨hG ν hνG' δ hδG S hS t ht hrun hmode j x hx hxS, Or.inr ⟨rfl, hu₀, hu₁⟩⟩
    · have hd : S.outerDampingField P j x t = farDampingMargin P / 2 := by
        simp [SplitHistory.outerDampingField, hxS]
      have hf : S.outerForcingField P χ ν j x t = 0 := by
        simp [SplitHistory.outerForcingField, hxS]
      rw [hd, hf, abs_zero, mul_zero]
      exact ⟨mul_nonneg hCG h32, Or.inl le_rfl⟩
  obtain ⟨ν₁', hν₁'', hO⟩ := outerEstimate_of_farField hF
    (hR.mono hν₁pos hν₁₁'') hmargin hcl hγ (hν₁.trans hν₁₁'')
  exact ⟨CG, ν₁', hCG, hν₁₁''.trans hν₁'', hO⟩

end Euler.BoundaryBlowup
