/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.InnerCharacteristics
public import EulerBlowup.Boundary.Stability.StateEvolution
public import EulerBlowup.Boundary.Stability.SplitEvolution
public import EulerBlowup.Boundary.Stability.HistoryRegularity
public import BoussinesqBlowup.Boundary.FiniteRank.Evolution
public import BoussinesqBlowup.Boundary.FiniteRank.Regularity
public import BoussinesqBlowup.Boundary.FiniteRank.Tendency

/-!
# The equation of `W₁` along the particle field

## Motivation

The energy is estimated along the characteristics of the flow. Which equation does the energy
component `W₁` of the Euler split solve along the particle field, with a right side that is a
formula at a fixed time? (step 4 of the Euler outline, the equations of Part I (6.13) and
(6.89); question `bb-steps`)

## The idea

Along a bootstrap history the energy component `W₁ = W - Ŵ₂` of the Euler split solves, at every
time `t ∈ (0, T₀)` and every point of the open quadrant, `D_v W₁ = T^E`: the derivative of `W₁`
along the particle field `v` (the right time derivative plus `v·∇W₁`) is the material tendency

```text
T^E_ω = c_ω ω + θ_x / r⁴ - V·∇ω̄₀ - (∂ₜ⁺ω̂₂ + V·∇ω̂₂),
T^E_η = V·∇θ_x + ∂ₓ(c_θ θ - V·∇θ) - V·∇∂ₓθ̄₀ - (∂ₜ⁺η̂₂ + V·∇η̂₂),
```

and likewise for `ξ`, with `V = c_l x + u_tot` the transport field of the rescaled system,
`∂ₜ⁺Ŵ₂ = 𝓚 + 𝓛Ŵ₂ + 𝓡` the Duhamel derivative of the finite-rank part with the Euler
coefficients, and `(ω, θ)` the solution (Chen and Hou, Part I, (6.13) and (6.89)). Inside the
agreement disc `|x| < 1 / (8 C_l)` the particle field is `V`, the vorticity equation gives the
time derivative of `ω` and `StateEvolution.lean` that of `∇θ`; outside it `W₁` and every term of
`T^E`
vanish near the point, because the solution lives in `|x| ≤ 4⁻⁶ / C_l` (Assumption 1'), the
truncated profile in `|x| ≤ 2ν` and the modes in `|x| ≤ 2 L₂` with `4 L₂ < ν`. `T^E` is a formula
at a fixed time: it has no time derivative of the history.

The right time derivatives of `Ŵ₂` enter through `SplitHistory.HasFiniteRankEvolution`: the
joint derivative of `Ŵ₂` within `ℝ² × [t, ∞)` with the Duhamel derivative in time, at every
`t ∈ [0, T₀)`, and its joint continuity, proved from the separated representation of the modes
(`SplitHistory.IsSupportedHistory.hasFiniteRankEvolution`).

## Main results

* `SplitHistory.IsSupportedHistory.hasFDerivWithinAt_remainder`: `D_v W₁ = T^E` at every time
  of `(0, T₀)` and every point of the open quadrant (all supported histories with `4 L₂ < ν`,
  all profiles with `P.Spec`, with the hypotheses on the modes).
* `SplitHistory.IsBootstrapHistory.solvesAlongPaths_weighted`: for a weight `ρ` differentiable
  on the open quadrant, the component `W₁ᵢ ρ` solves `D_v f = d^num_{i,L}(ρ) f + F` along paths
  on `[ε, T₀]` for every `ε > 0`, with the forcing `SplitHistory.weightedForcing` (all bootstrap
  histories with `4 L₂ < ν`, all profiles with `P.Spec`, all data and budgets with the bundle).
* `SplitHistory.remainderTendency` (definition): the material tendency `T^E`, with
  `SplitHistory.finiteRankMaterial` and `SplitHistory.temperatureGradientMaterial`;
  `SplitHistory.temperatureGradientMaterial_eq`: the temperature part in the stretching form
  `c_θ ∂ₖθ - (∂ₖV)·∇θ`.
* `SplitHistory.finiteRankTendency` (definition): `∂ₜ⁺Ŵ₂ = 𝓚 + 𝓛Ŵ₂ + 𝓡` with the Euler
  coefficients.
* `SplitHistory.HasFiniteRankEvolution` (definition) and
  `SplitHistory.IsSupportedHistory.hasFiniteRankEvolution`: the regularity of `Ŵ₂` in space and
  time, from the bundle (all supported histories).
* `SplitHistory.IsSupportedHistory.remainder_eq_zero`,
  `SplitHistory.IsSupportedHistory.remainderTendency_eq_zero`,
  `SplitHistory.IsSupportedHistory.finiteRankTendency_eq_zero`,
  `SplitHistory.IsSupportedHistory.weightedForcing_eq_zero`: beyond `2 S(t)` the component
  `W₁`, the tendency and the forcing vanish at the points of the open upper half-plane.

## Relations

The particle field and the paths are those of `InnerCharacteristics.lean` and
`RescaledParticleField.lean`. The time derivatives of the solution along the particle field are
in `StateEvolution.lean`, and the continuity and the right derivative of `Ŵ₂` in
`SplitEvolution.lean`, with the Duhamel derivative of
`BoussinesqBlowup/Boundary/FiniteRank/Evolution.lean`.

`OnePointComponents.lean` uses `solvesAlongPaths_weighted` and `weightedForcing_eq_zero` for
the seven one-point components. `HolderComponents.lean` and `StrainForcingIdentity.lean` use
`hasFDerivWithinAt_remainder` and `hasFiniteRankEvolution` for the Hölder and the scalar
components. `ForcingComparison.lean` compares `remainderTendency` with the Boussinesq tendency.
`remainder_eq_zero` is used in ten modules, wherever a term is restricted to the active
region.

## What stays open

Nothing in this module beyond `P.Spec` and the hypotheses on the modes from the bundle. No
estimate of `T^E` is proved here.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.13), (6.73), (6.89) and
  Sections 6.4-6.5.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Hyperbolic.Transport
open Boussinesq.HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

namespace SplitHistory

variable (S : SplitHistory) (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ) (ν : ℝ)

/-- The right time derivative `𝓚(t) + 𝓛Ŵ₂(t) + 𝓡(t)` of the finite-rank part `Ŵ₂` with the
Euler coefficients, Part I (4.21b) and (6.89). -/
def finiteRankTendency (t : ℝ) : PerturbationState :=
  D.rangeForcing P (S.coefficient P D χ ν) t + D.linearPart P (S.coefficient P D χ ν) t +
    residualOperator P D (S.coefficient P D χ ν) t

/-- **The regularity of the finite-rank part in space and time**: `Ŵ₂` is jointly continuous on
`ℝ² × [0, T₀]`, and at every `t ∈ [0, T₀)` it is jointly differentiable within `ℝ² × [t, ∞)` with
its spatial derivative and the Duhamel derivative `finiteRankTendency` in time (the stopping times
included). -/
structure HasFiniteRankEvolution : Prop where
  /-- Joint continuity. -/
  continuousOn : ∀ j : Fin 3, ContinuousOn
    (fun q : ℝ^2 × ℝ ↦ (S.finiteRankPart P D χ ν q.2).component j q.1) (univ ×ˢ Icc 0 S.horizon)
  /-- Joint right derivatives. -/
  hasFDerivWithinAt : ∀ t ∈ Ico 0 S.horizon, ∀ (x : ℝ^2) (j : Fin 3), HasFDerivWithinAt
    (fun q : ℝ^2 × ℝ ↦ (S.finiteRankPart P D χ ν q.2).component j q.1)
    ((fderiv ℝ ((S.finiteRankPart P D χ ν t).component j) x).comp
        (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ) +
      ((S.finiteRankTendency P D χ ν t).component j x • (1 : ℝ →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.snd ℝ (ℝ^2) ℝ)) (univ ×ˢ Ici t) (x, t)

/-- The material derivative `∂ₜ⁺Ŵ₂ + V·∇Ŵ₂` of a component of the finite-rank part along the
transport field `V = c_l x + u_tot`. -/
def finiteRankMaterial (j : Fin 3) (t : ℝ) (x : ℝ^2) : ℝ :=
  (S.finiteRankTendency P D χ ν t).component j x +
    fderiv ℝ ((S.finiteRankPart P D χ ν t).component j) x
      (transportField S.sol S.scale S.cl t x)

/-- The material derivative `V·∇∂ₖθ + ∂ₖ(c_θ θ - V·∇θ)` of the temperature gradient along the
transport field, the right side of `∂ₜ∂ₖθ + V·∇∂ₖθ` by the temperature equation. -/
def temperatureGradientMaterial (k : Fin 2) (t : ℝ) (x : ℝ^2) : ℝ :=
  fderiv ℝ (∂[k] fun y ↦ S.sol.temperature y t) x (transportField S.sol S.scale S.cl t x) +
    (∂[k] (S.temperatureTendency t)) x

/-- **The material tendency `T^E` of `W₁`** along the transport field `V = c_l x + u_tot`:
`c_ω ω + θ_x / r⁴ - V·∇ω̄₀ - (∂ₜ⁺ω̂₂ + V·∇ω̂₂)` for the vorticity and
`(V·∇∂ₖθ + ∂ₖ(c_θ θ - V·∇θ)) - V·∇∂ₖθ̄₀ - (∂ₜ⁺Ŵ₂ + V·∇Ŵ₂)` for the temperature gradient. -/
def remainderTendency (t : ℝ) : PerturbationState where
  omega x := S.cω t * S.sol.vorticity x t +
      (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) x / radius (S.scale t) x ^ 4 -
    fderiv ℝ (truncatedProfile P χ ν).1 x (transportField S.sol S.scale S.cl t x) -
    S.finiteRankMaterial P D χ ν 0 t x
  eta x := S.temperatureGradientMaterial 0 t x -
    fderiv ℝ (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x
      (transportField S.sol S.scale S.cl t x) -
    S.finiteRankMaterial P D χ ν 1 t x
  xi x := S.temperatureGradientMaterial 1 t x -
    fderiv ℝ (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x
      (transportField S.sol S.scale S.cl t x) -
    S.finiteRankMaterial P D χ ν 2 t x

variable {S P D χ ν}

/-! ### A joint derivative applied to `(w, 1)` -/

/-- The joint derivative of `g` at `(x, t)` applied to `(w, 1)` is the spatial derivative of the
slice at time `t` applied to `w` plus the time derivative of the slice at `x`. -/
theorem _root_.HasFDerivAt.apply_prodMk_one {g : ℝ^2 × ℝ → ℝ} {L : ℝ^2 × ℝ →L[ℝ] ℝ}
    {x : ℝ^2} {t : ℝ} (hg : HasFDerivAt g L (x, t)) (w : ℝ^2) :
    L (w, 1) = fderiv ℝ (fun y ↦ g (y, t)) x w + deriv (fun s ↦ g (x, s)) t := by
  have h₁ : HasFDerivAt (fun y ↦ g (y, t)) (L.comp ((ContinuousLinearMap.id ℝ (ℝ^2)).prod 0)) x :=
    hg.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  have h₂ : HasDerivAt (fun s ↦ g (x, s)) (L ((0 : ℝ^2), (1 : ℝ))) t := by
    have h' : HasFDerivAt (fun s : ℝ ↦ g (x, s))
        (L.comp ((0 : ℝ →L[ℝ] ℝ^2).prod (ContinuousLinearMap.id ℝ ℝ))) t :=
      hg.comp t ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t))
    convert h'.hasDerivAt using 1
    simp
  rw [h₁.fderiv, h₂.deriv]
  have : ((w, (1 : ℝ)) : ℝ^2 × ℝ) = (w, 0) + (0, 1) := by ext <;> simp
  rw [this, map_add]
  simp

/-! ### Supports near the edge of the agreement disc -/

/-- **The material derivative of the temperature gradient in stretching form**: where the
temperature slice is `C²` and the transport field `V` is differentiable,
`V·∇∂ₖθ + ∂ₖ(c_θ θ - V·∇θ) = c_θ ∂ₖθ - (∂ₖV)·∇θ`, by the symmetry of the Hessian of `θ`. -/
theorem temperatureGradientMaterial_eq {t : ℝ} {x : ℝ^2}
    (hθ : ContDiffAt ℝ 2 (fun y ↦ S.sol.temperature y t) x)
    (hV : DifferentiableAt ℝ (transportField S.sol S.scale S.cl t) x) (k : Fin 2) :
    S.temperatureGradientMaterial k t x =
      S.cθ t * (∂[k] fun y ↦ S.sol.temperature y t) x -
        fderiv ℝ (fun y ↦ S.sol.temperature y t) x
          ((∂[k] (transportField S.sol S.scale S.cl t)) x) := by
  set θ : ℝ^2 → ℝ := fun y ↦ S.sol.temperature y t with hθdef
  set V := transportField S.sol S.scale S.cl t with hVdef
  set e : ℝ^2 := EuclideanSpace.single k (1 : ℝ) with he
  have hθ1 : ContDiffAt ℝ 1 (fderiv ℝ θ) x := hθ.fderiv_right (by norm_num)
  have hA : HasFDerivAt (fderiv ℝ θ) (fderiv ℝ (fderiv ℝ θ) x) x :=
    (hθ1.differentiableAt (by norm_num)).hasFDerivAt
  have hθd : DifferentiableAt ℝ θ x := hθ.differentiableAt (by norm_num)
  -- the symmetric Hessian
  have hsymm : IsSymmSndFDerivAt ℝ θ x := hθ.isSymmSndFDerivAt (by simp)
  -- the derivative of `y ↦ Dθ(y)(V y)`
  have hprod : HasFDerivAt (fun y ↦ fderiv ℝ θ y (V y))
      ((fderiv ℝ (fderiv ℝ θ) x).flip (V x) + (fderiv ℝ θ x).comp (fderiv ℝ V x)) x := by
    have := hA.clm_apply hV.hasFDerivAt
    convert this using 1
    ext w
    simp [add_comm]
  -- the derivative of the tendency `c_θ θ - Dθ(V)`
  have hT : HasFDerivAt (S.temperatureTendency t)
      (S.cθ t • fderiv ℝ θ x - ((fderiv ℝ (fderiv ℝ θ) x).flip (V x) +
        (fderiv ℝ θ x).comp (fderiv ℝ V x))) x := by
    have h1 := (hθd.hasFDerivAt.const_mul (S.cθ t)).sub hprod
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    rfl
  -- the derivative of `∂ₖθ`
  have hk : HasFDerivAt (∂[k] θ) ((fderiv ℝ (fderiv ℝ θ) x).flip e) x := by
    have h1 := hA.clm_apply (hasFDerivAt_const e x)
    have h2 : (fderiv ℝ θ x).comp (0 : ℝ^2 →L[ℝ] ℝ^2) + (fderiv ℝ (fderiv ℝ θ) x).flip e =
        (fderiv ℝ (fderiv ℝ θ) x).flip e := by simp
    rw [h2] at h1
    exact h1
  simp only [temperatureGradientMaterial, PDE.partialDeriv]
  rw [show (fun y ↦ S.sol.temperature y t) = θ from rfl, hT.fderiv, ← hVdef, hk.fderiv]
  simp only [ContinuousLinearMap.flip_apply, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul]
  rw [hsymm (V x) e]
  ring

namespace IsSupportedHistory

variable {ν₂ δ : ℝ} (h : S.IsSupportedHistory P D χ ν ν₂ δ)
include h

/-- `C_l(t) ν < 4⁻⁶` on the horizon. -/
theorem scale_mul_lt_of_mem {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    S.scale t * ν < 1 / 4 ^ 6 := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hpos := hA.solution.scale_pos t (Icc_subset_lifeSpan hT ht)
  have hs : S.scale t * (1 + S.support t) < 1 / 4 ^ 6 :=
    (h.support t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hνS : ν ≤ S.support t := h.support_ge.trans (support_zero_le S t)
  have h1 : S.scale t * ν ≤ S.scale t * (1 + S.support t) :=
    mul_le_mul_of_nonneg_left (by linarith) hpos.le
  linarith

/-- Outside the disc of radius `4⁻⁶ / C_l(t)` the solution vanishes near every point of the open
upper half-plane, at a time of the horizon. -/
theorem sol_eventuallyEq_zero {t : ℝ} (ht : t ∈ Icc 0 S.horizon) {x : ℝ^2} (hx : 0 < x 1)
    (hxr : 1 / 4 ^ 6 / S.scale t < ‖x‖) :
    (fun y ↦ S.sol.vorticity y t) =ᶠ[𝓝 x] 0 ∧ (fun y ↦ S.sol.temperature y t) =ᶠ[𝓝 x] 0 := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hsol := hA.solution
  have ht' := Icc_subset_lifeSpan hT ht
  have hsmall : S.scale t * (1 + supportSize S.sol 2 S.scale t) < 1 / 4 ^ 6 :=
    (h.support t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hopen : IsOpen {y : ℝ^2 | 0 < y 1 ∧ 1 / 4 ^ 6 / S.scale t < ‖y‖} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
      ℝ^2 →L[ℝ] ℝ).continuous).inter (isOpen_lt continuous_const continuous_norm)
  have hev := hopen.mem_nhds ⟨hx, hxr⟩
  refine ⟨?_, ?_⟩ <;> filter_upwards [hev] with y hy
  · exact (hsol.eq_zero_of_scale_mul_lt ht' hsmall hy.1.le hy.2.le).2
  · exact (hsol.eq_zero_of_scale_mul_lt ht' hsmall hy.1.le hy.2.le).1

/-! ### The equation of `W₁` -/

/-- Radii on the horizon: beyond `1 / (8 C_l(t))` a point is outside the support of the solution
(radius `4⁻⁶ / C_l(t)`), of the truncated profile (`2ν`) and of the modes (`2 L₂`, `4 L₂ < ν`). -/
theorem radii_lt {t : ℝ} (ht : t ∈ Icc 0 S.horizon) {L : ℝ} (hν : 4 * L < ν) (hν0 : 0 < ν)
    {x : ℝ^2} (hxr : 1 / (8 * S.scale t) ≤ ‖x‖) :
    1 / 4 ^ 6 / S.scale t < ‖x‖ ∧ 2 * ν < ‖x‖ ∧ 2 * L < ‖x‖ := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hc := hA.solution.scale_pos t (Icc_subset_lifeSpan hT ht)
  have hsν := h.scale_mul_lt_of_mem ht
  have h8 : 1 / 4 ^ 6 / S.scale t < 1 / (8 * S.scale t) := by
    rw [div_lt_div_iff₀ hc (by positivity)]
    nlinarith
  have h2ν : 2 * ν < 1 / (8 * S.scale t) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  exact ⟨h8.trans_le hxr, h2ν.trans_le hxr, by linarith⟩

end IsSupportedHistory

/-- Beyond `2ν` the truncated profile vanishes near every point. -/
theorem truncatedProfile_eventuallyEq_zero (hχ : IsTruncationCutoff χ) (hν0 : 0 < ν)
    {x : ℝ^2} (hx : 2 * ν < ‖x‖) :
    (truncatedProfile P χ ν).1 =ᶠ[𝓝 x] 0 ∧ (truncatedProfile P χ ν).2 =ᶠ[𝓝 x] 0 := by
  have hev : ∀ᶠ y in 𝓝 x, 2 * ν < ‖y‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  have hχ0 : ∀ y : ℝ^2, 2 * ν < ‖y‖ → χ (‖y‖ / ν) = 0 := fun y hy ↦ hχ.eq_zero _ (by
    rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hν0.le), le_div_iff₀ hν0]
    linarith)
  refine ⟨?_, ?_⟩ <;> filter_upwards [hev] with y hy <;>
    simp [truncatedProfile, hχ0 y hy]

/-- Beyond `2 L₂` the finite-rank part vanishes near every point of the open upper half-plane,
at every time `τ ≥ 0`. -/
theorem finiteRankPart_eventuallyEq_zero {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) {τ : ℝ} (hτ : 0 ≤ τ) (j : Fin 3) {x : ℝ^2}
    (hx : 0 < x 1) (hxL : 2 * b.support < ‖x‖) :
    (S.finiteRankPart P D χ ν τ).component j =ᶠ[𝓝 x] 0 := by
  have hopen : IsOpen {y : ℝ^2 | 0 < y 1 ∧ 2 * b.support < ‖y‖} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
      ℝ^2 →L[ℝ] ℝ).continuous).inter (isOpen_lt continuous_const continuous_norm)
  filter_upwards [hopen.mem_nhds ⟨hx, hxL⟩] with y hy
  exact FiniteRankData.duhamelSum_component_eq_zero (fun m τ' j' z hτ' hz hzL ↦
    hb.support.2 m τ' j' z hτ' hz hzL) hτ j hy.1.le (lt_abs_or_lt_of_two_mul_lt_norm hy.1.le hy.2)

namespace IsSupportedHistory

variable {ν₂ δ : ℝ} (h : S.IsSupportedHistory P D χ ν ν₂ δ)
include h

/-- Beyond `2 L₂` the Duhamel derivative of the finite-rank part vanishes at the points of the open
upper half-plane, at every time of `[0, T₀]`: the nonlocal summands cancel and every mode vanishes
there (`HasWeakEvolution.tendency_component_eq_zero`). -/
theorem finiteRankTendency_eq_zero {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) (j : Fin 3)
    {x : ℝ^2} (hx : 0 < x 1) (hxL : 2 * b.support < ‖x‖) :
    (S.finiteRankTendency P D χ ν t).component j x = 0 :=
  hb.hasWeakEvolution.tendency_component_eq_zero ht.1
    (fun m ↦ (h.split.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2)) j
    fun m τ hτ ↦ hb.support.2 m τ j x hτ hx.le (lt_abs_or_lt_of_two_mul_lt_norm hx.le hxL)

/-- **The vorticity component of `D_v W₁ = T^E`**: at every time `t ∈ (0, T₀)` and every point
`x` of the open quadrant, `ω₁` has a joint derivative `L` within `ℝ²₊₊ × [t, ∞)` at `(x, t)` with
`L (v(t, x), 1) = c_ω ω + θ_x / r⁴ - V·∇ω̄₀ - (∂ₜ⁺ω̂₂ + V·∇ω̂₂)` for the particle field `v`. -/
theorem hasFDerivWithinAt_remainder_omega (hP : P.Spec) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hν : 4 * b.support < ν) (hν0 : 0 < ν)
    (hF : S.HasFiniteRankEvolution P D χ ν) {S₀ : ℝ} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ}
    {T : ℝ≥0∞} (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T) (hT : S.horizon ∈ lifeSpan T)
    {v : ℝ → ℝ^2 → ℝ^2} (hv : IsRescaledParticleField S.sol S.scale S.cl T v) {t : ℝ}
    (ht : t ∈ Ioo 0 S.horizon) {x : ℝ^2} (hx : x ∈ quadrant) :
    ∃ L : ℝ^2 × ℝ →L[ℝ] ℝ,
      HasFDerivWithinAt (fun q : ℝ^2 × ℝ ↦ (S.remainder q.2).omega q.1) L (quadrant ×ˢ Ici t)
        (x, t) ∧ L (v t x, 1) = (S.remainderTendency P D χ ν t).omega x := by
  have hsI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have htL : t ∈ lifeSpan T := Icc_subset_lifeSpan hT hsI
  have hc := hA.solution.scale_pos t htL
  have hχ := hA.cutoff
  -- the joint derivative of the vorticity of the solution
  have hω : HasFDerivAt (fun q : ℝ^2 × ℝ ↦ S.sol.vorticity q.1 q.2)
      (fderiv ℝ (fun q : ℝ^2 × ℝ ↦ S.sol.vorticity q.1 q.2) (x, t)) (x, t) := by
    have hU : univ ×ˢ Ioo 0 S.horizon ∈ 𝓝 ((x, t) : ℝ^2 × ℝ) :=
      prod_mem_nhds univ_mem (isOpen_Ioo.mem_nhds ht)
    have hcd := (hA.solution.regularity.vorticity_contDiffOn.mono
      (prod_mono subset_rfl (Ioo_subset_Icc_self.trans (Icc_subset_lifeSpan hT)))).contDiffAt hU
    exact (hcd.differentiableAt one_ne_zero).hasFDerivAt
  -- the truncated profile
  have hQ : HasFDerivAt (truncatedProfile P χ ν).1 (fderiv ℝ (truncatedProfile P χ ν).1 x) x := by
    have hcd := ((contDiffOn_truncatedProfile (ν := ν) hP hχ).1).contDiffAt
      (Filter.mem_of_superset ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
        ℝ^2 →L[ℝ] ℝ).continuous).mem_nhds hx.2) fun y (hy : 0 < y 1) ↦ hy.le)
    exact (hcd.differentiableAt (by norm_num)).hasFDerivAt
  have hQq : HasFDerivAt (fun q : ℝ^2 × ℝ ↦ (truncatedProfile P χ ν).1 q.1)
      ((fderiv ℝ (truncatedProfile P χ ν).1 x).comp (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ))
      (x, t) := hQ.comp (x, t) hasFDerivAt_fst
  have hW₂ := hF.hasFDerivWithinAt t ⟨ht.1.le, ht.2⟩ x 0
  refine ⟨fderiv ℝ (fun q : ℝ^2 × ℝ ↦ S.sol.vorticity q.1 q.2) (x, t) -
      (fderiv ℝ (truncatedProfile P χ ν).1 x).comp (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ) -
      ((fderiv ℝ ((S.finiteRankPart P D χ ν t).component 0) x).comp
          (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ) +
        ((S.finiteRankTendency P D χ ν t).component 0 x • (1 : ℝ →L[ℝ] ℝ)).comp
          (ContinuousLinearMap.snd ℝ (ℝ^2) ℝ)), ?_, ?_⟩
  · refine ((hω.hasFDerivWithinAt.sub hQq.hasFDerivWithinAt).sub
      (hW₂.mono (prod_mono (subset_univ _) subset_rfl))).congr_of_eventuallyEq ?_ ?_
    · have hU : (univ : Set (ℝ^2)) ×ˢ Iio S.horizon ∈ 𝓝 ((x, t) : ℝ^2 × ℝ) :=
        prod_mem_nhds univ_mem (Iio_mem_nhds ht.2)
      filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with q hq hq'
      rw [h.split.eq_sub q.2 ⟨ht.1.le.trans hq'.2, hq.2.le⟩]
      rfl
    · rw [h.split.eq_sub t hsI]
      rfl
  · have hval := hω.apply_prodMk_one (v t x)
    simp only [sub_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
      one_apply_eq_self, smul_eq_mul, mul_one, hval]
    simp only [remainderTendency, finiteRankMaterial]
    by_cases hxr : ‖x‖ < 1 / (8 * S.scale t)
    · -- inside the agreement disc: the particle field and the vorticity equation
      have hvx := hv.eq_transportField t htL x hx.2.le hxr
      have h0 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le (p := 2) x 0
      have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le (p := 2) x 1
      have h8 : 1 / (8 * S.scale t) < 1 / S.scale t := by
        rw [div_lt_div_iff₀ (by positivity) hc]
        linarith
      have hdom : x ∈ rescaledDomain (S.scale t) :=
        ⟨by linarith, hx.2, by linarith [le_abs_self (x 1)]⟩
      have he := hA.solution.vorticity_equation t htL x hdom
      simp only [PDE.advectiveDerivative] at he
      rw [hvx]
      change _ = S.cω t * S.sol.vorticity x t +
          (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) x / radius (S.scale t) x ^ 4 -
        fderiv ℝ (truncatedProfile P χ ν).1 x
          (S.cl t • x + rescaledVelocity (S.scale t) (fun q ↦ S.sol.streamFunction q t) x) -
        ((S.finiteRankTendency P D χ ν t).component 0 x +
          fderiv ℝ ((S.finiteRankPart P D χ ν t).component 0) x
            (S.cl t • x + rescaledVelocity (S.scale t) (fun q ↦ S.sol.streamFunction q t) x))
      simp only [transportField] at *
      linarith
    · -- outside it every term vanishes
      have hxr' : 1 / (8 * S.scale t) ≤ ‖x‖ := not_lt.mp hxr
      obtain ⟨hsol, hνx, hLx⟩ := h.radii_lt hsI hν hν0 hxr'
      obtain ⟨hω0, hθ0⟩ := h.sol_eventuallyEq_zero hsI hx.2 hsol
      have htime := h.vorticity_time_eventuallyEq_zero ht hx.2 hxr'
      have hQ0 := (truncatedProfile_eventuallyEq_zero (P := P) hχ hν0 hνx).1
      have hW0 := finiteRankPart_eventuallyEq_zero (S := S) (χ := χ) (ν := ν) hb ht.1.le 0 hx.2 hLx
      have hT0 := h.finiteRankTendency_eq_zero hb hsI 0 hx.2 hLx
      have hθx : (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) x = 0 := by
        simp [PDE.partialDeriv, hθ0.fderiv_eq]
      have hω0x : S.sol.vorticity x t = 0 := hω0.self_of_nhds
      rw [hω0.fderiv_eq, hQ0.fderiv_eq, hW0.fderiv_eq, htime.deriv_eq, hθx, hT0, hω0x]
      simp

omit h in
/-- A function vanishing near `x` has vanishing partial derivatives near `x`. -/
private theorem partialDeriv_eventuallyEq_zero {f : ℝ^2 → ℝ} {x : ℝ^2} (hf : f =ᶠ[𝓝 x] 0)
    (k : Fin 2) : (∂[k] f) =ᶠ[𝓝 x] 0 := by
  filter_upwards [hf.eventuallyEq_nhds] with y hy
  simp [PDE.partialDeriv, hy.fderiv_eq]

/-- **The temperature components of `D_v W₁ = T^E`**: at every time `t ∈ (0, T₀)` and every point
`x` of the open quadrant, the component `∂ₖθ - ∂ₖθ̄₀ - Ŵ₂` of `W₁` has a joint derivative `L`
within `ℝ²₊₊ × [t, ∞)` at `(x, t)` with
`L (v(t, x), 1) = (V·∇∂ₖθ + ∂ₖ(c_θ θ - V·∇θ)) - V·∇∂ₖθ̄₀ - (∂ₜ⁺Ŵ₂ + V·∇Ŵ₂)`. -/
theorem hasFDerivWithinAt_remainder_temperature (hP : P.Spec) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hν : 4 * b.support < ν) (hν0 : 0 < ν)
    (hF : S.HasFiniteRankEvolution P D χ ν) {S₀ : ℝ} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ}
    {T : ℝ≥0∞} (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T) (hT : S.horizon ∈ lifeSpan T)
    {v : ℝ → ℝ^2 → ℝ^2} (hv : IsRescaledParticleField S.sol S.scale S.cl T v) {t : ℝ}
    (ht : t ∈ Ioo 0 S.horizon) {x : ℝ^2} (hx : x ∈ quadrant) (i : Fin 2) :
    ∃ L : ℝ^2 × ℝ →L[ℝ] ℝ,
      HasFDerivWithinAt (fun q : ℝ^2 × ℝ ↦ (S.remainder q.2).component i.succ q.1) L
        (quadrant ×ˢ Ici t) (x, t) ∧
      L (v t x, 1) = (S.remainderTendency P D χ ν t).component i.succ x := by
  have hsI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have htL : t ∈ lifeSpan T := Icc_subset_lifeSpan hT hsI
  have hc := hA.solution.scale_pos t htL
  have hχ := hA.cutoff
  have hk := hA.order
  have hθ := h.hasFDerivAt_partialDeriv_temperature ht hx.2 i
  -- the truncated profile
  have hHx : {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 x :=
    Filter.mem_of_superset ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
      ℝ^2 →L[ℝ] ℝ).continuous).mem_nhds hx.2) fun y (hy : 0 < y 1) ↦ hy.le
  have hQd : ∀ y ∈ upperHalfPlane, DifferentiableAt ℝ (truncatedProfile P χ ν).2 y := fun y hy ↦
    ((((contDiffOn_truncatedProfile (ν := ν) hP hχ).2).contDiffAt
      (Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hy)
        fun z (hz : 0 < z 1) ↦ hz.le)).differentiableAt (by norm_num))
  have hQ : HasFDerivAt (∂[i] (truncatedProfile P χ ν).2)
      (fderiv ℝ (∂[i] (truncatedProfile P χ ν).2) x) x := by
    have hcd := ((contDiffOn_truncatedProfile (ν := ν) hP hχ).2).contDiffAt hHx
    have h1 : ContDiffAt ℝ 3 (fderiv ℝ (truncatedProfile P χ ν).2) x :=
      hcd.fderiv_right (by norm_num)
    have h2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (truncatedProfile P χ ν).2 y
        (EuclideanSpace.single i (1 : ℝ))) x :=
      (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
    exact h2.hasFDerivAt
  have hQq : HasFDerivAt (fun q : ℝ^2 × ℝ ↦ (∂[i] (truncatedProfile P χ ν).2) q.1)
      ((fderiv ℝ (∂[i] (truncatedProfile P χ ν).2) x).comp (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ))
      (x, t) := by
    have := hQ.comp (x, t) (hasFDerivAt_fst (𝕜 := ℝ) (p := ((x, t) : ℝ^2 × ℝ)))
    exact this
  have hW₂ := hF.hasFDerivWithinAt t ⟨ht.1.le, ht.2⟩ x i.succ
  refine ⟨((fderiv ℝ (∂[i] fun z ↦ S.sol.temperature z t) x).comp
        (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ) +
      ((∂[i] (S.temperatureTendency t)) x • (1 : ℝ →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.snd ℝ (ℝ^2) ℝ)) -
      (fderiv ℝ (∂[i] (truncatedProfile P χ ν).2) x).comp (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ) -
      ((fderiv ℝ ((S.finiteRankPart P D χ ν t).component i.succ) x).comp
          (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ) +
        ((S.finiteRankTendency P D χ ν t).component i.succ x • (1 : ℝ →L[ℝ] ℝ)).comp
          (ContinuousLinearMap.snd ℝ (ℝ^2) ℝ)), ?_, ?_⟩
  · refine ((hθ.hasFDerivWithinAt.sub hQq.hasFDerivWithinAt).sub
      (hW₂.mono (prod_mono (subset_univ _) subset_rfl))).congr_of_eventuallyEq ?_ ?_
    · have hU : (univ : Set (ℝ^2)) ×ˢ Iio S.horizon ∈ 𝓝 ((x, t) : ℝ^2 × ℝ) :=
        prod_mem_nhds univ_mem (Iio_mem_nhds ht.2)
      filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with q hq hq'
      have hqI : q.2 ∈ Icc 0 S.horizon := ⟨ht.1.le.trans hq'.2, hq.2.le⟩
      have hqL := Icc_subset_lifeSpan hT hqI
      have hθd : DifferentiableAt ℝ (fun y ↦ S.sol.temperature y q.2) q.1 :=
        ((((hA.slices q.2 hqL).2.1).of_le (by exact_mod_cast (show 1 ≤ k + 1 by omega))
          ).differentiable one_ne_zero) q.1
      have hup : q.1 ∈ upperHalfPlane := hq'.1.2
      rw [h.split.eq_sub q.2 hqI]
      fin_cases i
      · change (S.perturbation P χ ν q.2).eta q.1 - (S.finiteRankPart P D χ ν q.2).eta q.1 = _
        rw [show (S.perturbation P χ ν q.2).eta q.1 = _ from
          PerturbationState.ofScalars_eta_eqOn _ _ hup, partialDeriv_sub hθd (hQd _ hup)]
        rfl
      · change (S.perturbation P χ ν q.2).xi q.1 - (S.finiteRankPart P D χ ν q.2).xi q.1 = _
        rw [show (S.perturbation P χ ν q.2).xi q.1 = _ from
          PerturbationState.ofScalars_xi_eqOn _ _ hup, partialDeriv_sub hθd (hQd _ hup)]
        rfl
    · have htL' := htL
      have hθd : DifferentiableAt ℝ (fun y ↦ S.sol.temperature y t) x :=
        ((((hA.slices t htL').2.1).of_le (by exact_mod_cast (show 1 ≤ k + 1 by omega))
          ).differentiable one_ne_zero) x
      have hup : x ∈ upperHalfPlane := hx.2
      rw [h.split.eq_sub t hsI]
      fin_cases i
      · change (S.perturbation P χ ν t).eta x - (S.finiteRankPart P D χ ν t).eta x = _
        rw [show (S.perturbation P χ ν t).eta x = _ from
          PerturbationState.ofScalars_eta_eqOn _ _ hup, partialDeriv_sub hθd (hQd _ hup)]
        rfl
      · change (S.perturbation P χ ν t).xi x - (S.finiteRankPart P D χ ν t).xi x = _
        rw [show (S.perturbation P χ ν t).xi x = _ from
          PerturbationState.ofScalars_xi_eqOn _ _ hup, partialDeriv_sub hθd (hQd _ hup)]
        rfl
  · have hTE : (S.remainderTendency P D χ ν t).component i.succ x =
        S.temperatureGradientMaterial i t x -
          fderiv ℝ (∂[i] (truncatedProfile P χ ν).2) x (transportField S.sol S.scale S.cl t x) -
          S.finiteRankMaterial P D χ ν i.succ t x := by
      fin_cases i <;> rfl
    rw [hTE]
    simp only [sub_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
      one_apply_eq_self, smul_eq_mul, mul_one, temperatureGradientMaterial, finiteRankMaterial]
    by_cases hxr : ‖x‖ < 1 / (8 * S.scale t)
    · rw [hv.eq_transportField t htL x hx.2.le hxr]
      ring
    · -- outside the agreement disc the spatial derivatives vanish
      have hxr' : 1 / (8 * S.scale t) ≤ ‖x‖ := not_lt.mp hxr
      obtain ⟨hsol, hνx, hLx⟩ := h.radii_lt hsI hν hν0 hxr'
      have hθ0 := partialDeriv_eventuallyEq_zero (h.sol_eventuallyEq_zero hsI hx.2 hsol).2 i
      have hQ0 := partialDeriv_eventuallyEq_zero
        (truncatedProfile_eventuallyEq_zero (P := P) hχ hν0 hνx).2 i
      have hW0 := finiteRankPart_eventuallyEq_zero (S := S) (χ := χ) (ν := ν) hb ht.1.le i.succ
        hx.2 hLx
      rw [hθ0.fderiv_eq, hQ0.fderiv_eq, hW0.fderiv_eq]
      simp

/-- **The equation of `W₁` along the particle field**, `D_v W₁ = T^E`: at every time
`t ∈ (0, T₀)` and every point `x` of the open quadrant, every component of `W₁` has a joint
derivative `L` within `ℝ²₊₊ × [t, ∞)` at `(x, t)` with `L (v(t, x), 1) = T^E(t, x)`. Every
component of the energy is estimated from this equation. Proof: the vorticity component is
`hasFDerivWithinAt_remainder_omega`, the two temperature components are
`hasFDerivWithinAt_remainder_temperature`. -/
theorem hasFDerivWithinAt_remainder (hP : P.Spec) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hν : 4 * b.support < ν) (hν0 : 0 < ν)
    (hF : S.HasFiniteRankEvolution P D χ ν) {S₀ : ℝ} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ}
    {T : ℝ≥0∞} (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T) (hT : S.horizon ∈ lifeSpan T)
    {v : ℝ → ℝ^2 → ℝ^2} (hv : IsRescaledParticleField S.sol S.scale S.cl T v) {t : ℝ}
    (ht : t ∈ Ioo 0 S.horizon) {x : ℝ^2} (hx : x ∈ quadrant) (j : Fin 3) :
    ∃ L : ℝ^2 × ℝ →L[ℝ] ℝ,
      HasFDerivWithinAt (fun q : ℝ^2 × ℝ ↦ (S.remainder q.2).component j q.1) L
        (quadrant ×ˢ Ici t) (x, t) ∧
      L (v t x, 1) = (S.remainderTendency P D χ ν t).component j x := by
  fin_cases j
  · exact h.hasFDerivWithinAt_remainder_omega hP hb hν hν0 hF hA hT hv ht hx
  · exact h.hasFDerivWithinAt_remainder_temperature hP hb hν hν0 hF hA hT hv ht hx 0
  · exact h.hasFDerivWithinAt_remainder_temperature hP hb hν hν0 hF hA hT hv ht hx 1

/-- `2 S(t) < 1 / (8 C_l(t))` on the horizon (Assumption 1'). -/
theorem two_mul_support_lt {t : ℝ} (ht : t ∈ Icc 0 S.horizon) :
    2 * S.support t < 1 / (8 * S.scale t) := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hc := hA.solution.scale_pos t (Icc_subset_lifeSpan hT ht)
  have hs : S.scale t * (1 + S.support t) < 1 / 4 ^ 6 :=
    (h.support t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- Beyond the support size `S(t)` the solution vanishes near every point of the open upper
half-plane. -/
theorem sol_eventuallyEq_zero_of_support {t : ℝ} (ht : t ∈ Icc 0 S.horizon) {x : ℝ^2}
    (hx : 0 < x 1) (hxS : S.support t < ‖x‖) :
    (fun y ↦ S.sol.vorticity y t) =ᶠ[𝓝 x] 0 ∧ (fun y ↦ S.sol.temperature y t) =ᶠ[𝓝 x] 0 := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have ht' := Icc_subset_lifeSpan hT ht
  have hopen : IsOpen {y : ℝ^2 | 0 < y 1 ∧ S.support t < ‖y‖} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
      ℝ^2 →L[ℝ] ℝ).continuous).inter (isOpen_lt continuous_const continuous_norm)
  have hev := hopen.mem_nhds ⟨hx, hxS⟩
  refine ⟨?_, ?_⟩ <;> filter_upwards [hev] with y hy
  · exact (hA.solution.eq_zero_of_supportSize_lt_norm ht' hy.1.le hy.2).2
  · exact (hA.solution.eq_zero_of_supportSize_lt_norm ht' hy.1.le hy.2).1

/-- Beyond `2 S(t)` a point is outside the support of the solution, of the truncated profile and
of the modes (`4 L₂ < ν ≤ S(t)`). -/
theorem support_radii_lt {t : ℝ} {L : ℝ} (hν : 4 * L < ν) {x : ℝ^2}
    (hxS : 2 * S.support t < ‖x‖) :
    S.support t < ‖x‖ ∧ 2 * ν < ‖x‖ ∧ 2 * L < ‖x‖ := by
  have h1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hνS : ν ≤ S.support t := h.support_ge.trans (support_zero_le S t)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Beyond `2 S(t)` the energy component `W₁` vanishes at the points of the open upper
half-plane. -/
theorem remainder_eq_zero {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hν : 4 * b.support < ν) (hν0 : 0 < ν)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon) {x : ℝ^2} (hx : 0 < x 1)
    (hxS : 2 * S.support t < ‖x‖) (j : Fin 3) : (S.remainder t).component j x = 0 := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hχ := hA.cutoff
  obtain ⟨hsol, hνx, hLx⟩ := h.support_radii_lt hν hxS
  obtain ⟨hω0, hθ0⟩ := h.sol_eventuallyEq_zero_of_support ht hx hsol
  obtain ⟨hQ1, hQ2⟩ := truncatedProfile_eventuallyEq_zero (P := P) hχ hν0 hνx
  have hW0 := fun j ↦ (finiteRankPart_eventuallyEq_zero (S := S) (χ := χ) (ν := ν) hb ht.1 j
    hx hLx).self_of_nhds
  have hΘ : (fun y ↦ S.sol.temperature y t - (truncatedProfile P χ ν).2 y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hθ0, hQ2] with y hy hy'
    simp [hy, hy']
  have hup : x ∈ upperHalfPlane := hx
  rw [h.split.eq_sub t ht]
  fin_cases j
  · change (S.perturbation P χ ν t).omega x - (S.finiteRankPart P D χ ν t).omega x = 0
    have := hW0 0
    simp only [PerturbationState.component_zero, Pi.zero_apply] at this
    simp [perturbation, PerturbationState.ofScalars, hω0.self_of_nhds, hQ1.self_of_nhds, this]
  · change (S.perturbation P χ ν t).eta x - (S.finiteRankPart P D χ ν t).eta x = 0
    have := hW0 1
    simp only [PerturbationState.component_one, Pi.zero_apply] at this
    rw [show (S.perturbation P χ ν t).eta x = _ from
      PerturbationState.ofScalars_eta_eqOn _ _ hup, this]
    simp [PDE.partialDeriv, hΘ.fderiv_eq]
  · change (S.perturbation P χ ν t).xi x - (S.finiteRankPart P D χ ν t).xi x = 0
    have := hW0 2
    simp only [PerturbationState.component_two, Pi.zero_apply] at this
    rw [show (S.perturbation P χ ν t).xi x = _ from
      PerturbationState.ofScalars_xi_eqOn _ _ hup, this]
    simp [PDE.partialDeriv, hΘ.fderiv_eq]

/-- Beyond `2 S(t)` the material tendency `T^E` vanishes at the points of the open upper
half-plane, at every time of `[0, T₀]`. -/
theorem remainderTendency_eq_zero {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hν : 4 * b.support < ν) (hν0 : 0 < ν) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) {x : ℝ^2} (hx : 0 < x 1) (hxS : 2 * S.support t < ‖x‖)
    (j : Fin 3) : (S.remainderTendency P D χ ν t).component j x = 0 := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hχ := hA.cutoff
  have htI : t ∈ Icc 0 S.horizon := ht
  obtain ⟨hsol, hνx, hLx⟩ := h.support_radii_lt hν hxS
  obtain ⟨hω0, hθ0⟩ := h.sol_eventuallyEq_zero_of_support htI hx hsol
  obtain ⟨hQ1, hQ2⟩ := truncatedProfile_eventuallyEq_zero (P := P) hχ hν0 hνx
  have hW0 := fun j ↦ finiteRankPart_eventuallyEq_zero (S := S) (χ := χ) (ν := ν) hb ht.1 j
    hx hLx
  have hT0 := fun j ↦ h.finiteRankTendency_eq_zero hb ht j hx hLx
  have hθx : ∀ i : Fin 2, (∂[i] fun y ↦ S.sol.temperature y t) =ᶠ[𝓝 x] 0 := fun i ↦
    partialDeriv_eventuallyEq_zero hθ0 i
  have hτ : S.temperatureTendency t =ᶠ[𝓝 x] 0 := by
    filter_upwards [hθ0.eventuallyEq_nhds] with y hy
    simp [temperatureTendency, hy.self_of_nhds, hy.fderiv_eq]
  fin_cases j
  · change S.cω t * S.sol.vorticity x t +
        (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) x / radius (S.scale t) x ^ 4 -
      fderiv ℝ (truncatedProfile P χ ν).1 x (transportField S.sol S.scale S.cl t x) -
      S.finiteRankMaterial P D χ ν 0 t x = 0
    have hω0x : S.sol.vorticity x t = 0 := hω0.self_of_nhds
    rw [finiteRankMaterial, hω0x, (hθx 0).self_of_nhds, hQ1.fderiv_eq, (hW0 0).fderiv_eq, hT0 0]
    simp
  · change S.temperatureGradientMaterial 0 t x -
      fderiv ℝ (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x
        (transportField S.sol S.scale S.cl t x) - S.finiteRankMaterial P D χ ν 1 t x = 0
    rw [temperatureGradientMaterial, finiteRankMaterial, (hθx 0).fderiv_eq,
      (partialDeriv_eventuallyEq_zero hτ 0).self_of_nhds,
      (partialDeriv_eventuallyEq_zero hQ2 0).fderiv_eq, (hW0 1).fderiv_eq, hT0 1]
    simp
  · change S.temperatureGradientMaterial 1 t x -
      fderiv ℝ (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x
        (transportField S.sol S.scale S.cl t x) - S.finiteRankMaterial P D χ ν 2 t x = 0
    rw [temperatureGradientMaterial, finiteRankMaterial, (hθx 1).fderiv_eq,
      (partialDeriv_eventuallyEq_zero hτ 1).self_of_nhds,
      (partialDeriv_eventuallyEq_zero hQ2 1).fderiv_eq, (hW0 2).fderiv_eq, hT0 2]
    simp

/-- **The regularity of the finite-rank part in space and time** from the separated
representation of the modes (`IsSplit.continuousOn_finiteRankPart`,
`IsSplit.differentiableWithinAt_finiteRankPart`) and the Duhamel right derivative
(`IsSplit.hasDerivWithinAt_finiteRankPart`): the joint derivative of `Ŵ₂` within `ℝ² × [t, ∞)` is
the spatial derivative of the slice plus the Duhamel derivative in time. -/
theorem hasFiniteRankEvolution {B : Budgets D} (C : Certificates P D B) :
    S.HasFiniteRankEvolution P D χ ν := by
  obtain ⟨R, hfield, hcoef, -, -⟩ := C.separated.exists_separated
  have hE := C.spaceTime.hasWeakEvolution
  refine ⟨fun j ↦ h.split.continuousOn_finiteRankPart R hfield j, fun t ht x j ↦ ?_⟩
  have hd := h.split.differentiableWithinAt_finiteRankPart R hcoef hfield
    C.spaceTime.stoppingTime_pos ht.1 ht.2 j x
  set L := fderivWithin ℝ (fun q : ℝ^2 × ℝ ↦ (S.finiteRankPart P D χ ν q.2).component j q.1)
    (univ ×ˢ Ici t) (x, t) with hLdef
  have hL : HasFDerivWithinAt (fun q : ℝ^2 × ℝ ↦ (S.finiteRankPart P D χ ν q.2).component j q.1)
      L (univ ×ˢ Ici t) (x, t) := hd.hasFDerivWithinAt
  -- the spatial slice
  have hsp : HasFDerivAt (fun y ↦ (S.finiteRankPart P D χ ν t).component j y)
      (L.comp ((ContinuousLinearMap.id ℝ (ℝ^2)).prod 0)) x := by
    have hg : HasFDerivAt (fun y : ℝ^2 ↦ (y, t)) ((ContinuousLinearMap.id ℝ (ℝ^2)).prod 0) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hmaps : MapsTo (fun y : ℝ^2 ↦ (y, t)) univ (univ ×ˢ Ici t) :=
      fun y _ ↦ ⟨mem_univ _, mem_Ici.2 le_rfl⟩
    have h1 := hL.comp x hg.hasFDerivWithinAt hmaps
    exact h1.hasFDerivAt univ_mem
  -- the time slice
  have htm : HasDerivWithinAt (fun τ ↦ (S.finiteRankPart P D χ ν τ).component j x)
      (L ((0 : ℝ^2), (1 : ℝ))) (Ici t) t := by
    have hg : HasDerivWithinAt (fun τ : ℝ ↦ (x, τ)) ((0 : ℝ^2), (1 : ℝ)) (Ici t) t :=
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).hasDerivWithinAt
    exact hL.comp_hasDerivWithinAt t hg fun τ hτ ↦ ⟨mem_univ _, hτ⟩
  have h01 : L ((0 : ℝ^2), (1 : ℝ)) = (S.finiteRankTendency P D χ ν t).component j x :=
    (uniqueDiffWithinAt_Ici t).eq_deriv _ htm
      (h.split.hasDerivWithinAt_finiteRankPart hE ht.1 ht.2 j x)
  have heqL : L = (fderiv ℝ ((S.finiteRankPart P D χ ν t).component j) x).comp
        (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ) +
      ((S.finiteRankTendency P D χ ν t).component j x • (1 : ℝ →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.snd ℝ (ℝ^2) ℝ) := by
    refine ContinuousLinearMap.ext fun q ↦ ?_
    have hq : q = (q.1, 0) + q.2 • ((0 : ℝ^2), (1 : ℝ)) := by ext <;> simp
    rw [hq, map_add, map_smul, h01, show fderiv ℝ ((S.finiteRankPart P D χ ν t).component j) x =
      L.comp ((ContinuousLinearMap.id ℝ (ℝ^2)).prod 0) from hsp.fderiv]
    simp [mul_comm]
  rw [← heqL]
  exact hL

end IsSupportedHistory

variable (S P D χ ν) in
/-- **The forcing of a one-point component** `W₁ᵢ ρ` with the Boussinesq damping
`-d^num_{i,L}(ρ)`: `ρ T^E_i + W₁ᵢ (V·∇ρ) - d^num_{i,L}(ρ) W₁ᵢ ρ`, so that
`D_v(W₁ᵢ ρ) = d^num_{i,L}(ρ) W₁ᵢ ρ + forcing` along the particle field. -/
def weightedForcing (ρ : ℝ^2 → ℝ) (i : Fin 3) (x : ℝ^2) (t : ℝ) : ℝ :=
  ρ x * (S.remainderTendency P D χ ν t).component i x +
    (S.remainder t).component i x * fderiv ℝ ρ x (transportField S.sol S.scale S.cl t x) -
    P.dampingCoefficient i ρ x * ((S.remainder t).component i x * ρ x)

/-- Beyond `2 S(t)` the forcing of a one-point component vanishes, at every time of `[0, T₀]`. -/
theorem IsSupportedHistory.weightedForcing_eq_zero {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hν : 4 * b.support < ν) (hν0 : 0 < ν)
    (ρ : ℝ^2 → ℝ) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) {x : ℝ^2} (hx : 0 < x 1)
    (hxS : 2 * S.support t < ‖x‖) : S.weightedForcing P D χ ν ρ i x t = 0 := by
  rw [weightedForcing, h.remainderTendency_eq_zero hb hν hν0 ht hx hxS i,
    h.remainder_eq_zero hb hν hν0 ht hx hxS i]
  simp

/-- **The one-point components solve their equations along the particle field.** For a bootstrap
history with `4 L₂ < ν`, the regularity of `Ŵ₂`, a weight `ρ` differentiable on the open quadrant
and a condition `c`, the component `W₁ᵢ ρ` solves `D_v f = d^num_{i,L}(ρ) f + F` along paths in
`ℝ²₊₊ ∩ {c → |x| < ν/2}` on `[ε, T₀]` for every `ε > 0`, with the Boussinesq damping
`-d^num_{i,L}(ρ)` and any forcing `F` equal to `weightedForcing` at the times of `(0, T₀)`; the
regularity of `Ŵ₂` comes from the bundle (`IsSupportedHistory.hasFiniteRankEvolution`). -/
theorem IsBootstrapHistory.solvesAlongPaths_weighted {ν₂ δ : ℝ}
    (h : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec) {B : Budgets D} (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) {ρ : ℝ^2 → ℝ}
    (hρ : ∀ x ∈ quadrant, DifferentiableAt ℝ ρ x) (i : Fin 3) (c : Prop) {F : ℝ^2 → ℝ → ℝ}
    (hFeq : ∀ t ∈ Ioo 0 S.horizon, ∀ x ∈ quadrant, F x t = S.weightedForcing P D χ ν ρ i x t)
    {ε : ℝ} (hε : 0 < ε) :
    SolvesAlongPaths {x | x ∈ quadrant ∧ (c → ‖x‖ < ν / 2)}
      (fun x _ ↦ -P.dampingCoefficient i ρ x) F
      (fun x t ↦ (S.remainder t).component i x * ρ x) ε S.horizon := by
  have hs := h.toIsSupportedHistory
  have hb := C.spaceTime
  have hF := hs.hasFiniteRankEvolution C
  obtain ⟨R, hfield, -, -, -⟩ := C.separated.exists_separated
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  obtain ⟨v, hv⟩ := hA.particleField
  have hex : ∀ (p : ℝ^2) (t : ℝ), ∃ L : ℝ^2 × ℝ →L[ℝ] ℝ, t ∈ Ioo 0 S.horizon → p ∈ quadrant →
      HasFDerivWithinAt (fun q : ℝ^2 × ℝ ↦ (S.remainder q.2).component i q.1) L
        (quadrant ×ˢ Ici t) (p, t) ∧
      L (v t p, 1) = (S.remainderTendency P D χ ν t).component i p := by
    intro p t
    by_cases hpt : t ∈ Ioo 0 S.horizon ∧ p ∈ quadrant
    · obtain ⟨L, hL⟩ := hs.hasFDerivWithinAt_remainder hP hb hν hν0 hF hA hT hv hpt.1 hpt.2 i
      exact ⟨L, fun _ _ ↦ hL⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hpt⟩
  choose L hL using hex
  have hD : {x | x ∈ quadrant ∧ (c → ‖x‖ < ν / 2)} ⊆ quadrant := fun x hx ↦ hx.1
  have hI : ∀ t ∈ Ico ε S.horizon, t ∈ Ioo 0 S.horizon := fun t ht ↦ ⟨hε.trans_le ht.1, ht.2⟩
  refine h.solvesAlongPaths_of_hasFDerivWithinAt hT hv hε.le c
    (f' := fun p t ↦ (S.remainder t).component i p •
      (fderiv ℝ ρ p).comp (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ) + ρ p • L p t) ?_ ?_ ?_
  · -- continuity
    have hc := (hs.continuousOn_remainder hP R hfield i).mono
      (prod_mono (fun x hx ↦ (hD hx).2) (Icc_subset_Icc_left hε.le))
    have hρc : ContinuousOn (fun q : ℝ^2 × ℝ ↦ ρ q.1)
        ({x | x ∈ quadrant ∧ (c → ‖x‖ < ν / 2)} ×ˢ Icc ε S.horizon) := fun q hq ↦
      ((hρ q.1 hq.1.1).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
    exact hc.mul hρc
  · -- the product rule
    intro t ht p hp
    obtain ⟨hLd, -⟩ := hL p t (hI t ht) (hD hp)
    have hρq : HasFDerivWithinAt (fun q : ℝ^2 × ℝ ↦ ρ q.1)
        ((fderiv ℝ ρ p).comp (ContinuousLinearMap.fst ℝ (ℝ^2) ℝ)) (quadrant ×ˢ Ici t) (p, t) :=
      ((hρ p (hD hp)).hasFDerivAt.comp (p, t) hasFDerivAt_fst).hasFDerivWithinAt
    exact hLd.mul hρq
  · -- the value along the particle field
    intro t ht p hp
    obtain ⟨-, hLv⟩ := hL p t (hI t ht) (hD hp)
    have htI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self (hI t ht)
    have hW : (S.remainder t).component i p * fderiv ℝ ρ p (v t p) =
        (S.remainder t).component i p * fderiv ℝ ρ p (transportField S.sol S.scale S.cl t p) := by
      by_cases hpr : ‖p‖ < 1 / (8 * S.scale t)
      · rw [hv.eq_transportField t (Icc_subset_lifeSpan hT htI) p (hD hp).2.le hpr]
      · rw [hs.remainder_eq_zero hb hν hν0 htI (hD hp).2
          ((hs.two_mul_support_lt htI).trans_le (not_lt.mp hpr)) i]
        simp
    rw [hFeq t (hI t ht) p (hD hp)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, hLv, weightedForcing]
    linarith

end SplitHistory

end Euler.BoundaryBlowup
