/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Localization.Decomposition
public import PDE.Fluid.NavierStokes.Nonuniqueness.CutoffField
public import PDE.Parabolic.Heat.WholeSpace.GaussianFlowDilation

/-!
# (2.26) and (2.28) for every localization

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, pp. 16-17:

> Combining (2.25), (2.24), and the bound on the `p`-norm of `w`, we conclude the estimate
>
> `‖U^cut‖_{W^{k,r}} ≲ t^{1/2 - 3/(2p)} ‖w‖_{L^p} ≲ (e^{τ/2}/R)^{1 - 3/p}`   (2.26).
>
> We fix `p = 4` from now on. The constants in the inequalities are independent of `R` and `τ`.
> […] `‖L_far f(·, s)‖_{H²} ≲ (e^{s/2}/R)^{1 - 3/p} ‖f‖_{H³}`, […]
> `‖F(·, s)‖_{H²} ≲ (e^{s/2}/R)^{1 - 3/p}`   (2.28).

## Motivation

PDEAtlas proves (2.26) and (2.28) for its explicit cutoff, with `p = 4`. Do they hold for every
decomposition `u_in = u_loc + w` with the printed properties, the cutoff with the Bogovskii
operator included, and for every `p > 3`?

## The idea

In similarity variables `U^cut(τ) = -(G₁ * w_τ)` with `w_τ(x) = e^{τ/2} w(e^{τ/2} x)` and the
heat kernel `G₁` at time one. Young's inequality and the scaling of the `Lᵖ` norm give
`‖U^cut(τ)‖_{W^{k,r}} ≤ C e^{(τ/2)(1 - 3/p)} ‖w‖_{Lᵖ}`, which is PDEAtlas's
`norm_gaussianFlowOneDilateWkp_le`. A localization has `‖w‖_{Lᵖ} ≤ K R^{3/p - 1}`.

`L_far` is the transport by `U^cut` in `W^{k+1,∞}`, and `F` is a sum of three products of
`W^{k,4}` fields, so their bounds follow from (2.26) with `r = ∞` and `r = 4`. The quadratic
term of `F` has the factor squared, which is at most the factor when `R ≥ 1` and `τ ≤ 0`.

## Main results

* `IsLocalization.memLp` (**all** localizations, `3 < p < ∞`, `R > 0`): `w ∈ Lᵖ`.
* `IsLocalization.cutoffSobolev`: `U^cut(τ)` as an element of `W^{k,r}(ℝ³)`, `p ≤ r ≤ ∞`.
* `IsLocalization.norm_cutoffSobolev_le` (**all** localizations, all `3 < p < ∞`, `p ≤ r ≤ ∞`, all
  `k`, all `R > 0`, all `τ`): (2.26), with a constant that does not depend on `R` and `τ`.
* `IsLocalization.cutoffCoefficient`, `IsLocalization.norm_cutoffCoefficient_le` (**all**
  localizations, all `3 < p < ∞`, all `k`, `R > 0`, all `τ`): `L_far` and the first bound of
  (2.28), from `H^{k+1}` to `H^k`.
* `IsLocalization.cutoffForcing`, `IsLocalization.norm_cutoffForcing_le` (**all**
  localizations, all unstable profiles of PDEAtlas, `3 < p ≤ 4`, all `k`, `R ≥ 1`, `τ ≤ 0`):
  `F` and the third bound of (2.28), in `H^k`.
* `IsLocalization.continuous_cutoffSobolev`, `continuous_cutoffCoefficient`,
  `continuous_cutoffForcing`: the three depend continuously on `τ`.
* `cutoffSobolev_explicit`, `cutoffCoefficient_explicit`, `cutoffForcing_explicit` (**all**
  unstable profiles of PDEAtlas): PDEAtlas's cutoff field, `L_far` and `F` are the ones of the
  explicit localization, with `p = 4`.

## Readings

* `U^cut(τ)` is defined as the time-one heat flow of `x ↦ -e^{τ/2} w(e^{τ/2} x)`. By the scaling
  of the heat flow this is `-e^{τ/2} (e^{e^τ Δ} w)(e^{τ/2} ξ)`, the field `u_cut = -e^{tΔ} w` in
  similarity variables with `t = e^τ`; the identity is PDEAtlas's `cutoffField_eq_conv` for its
  cutoff and is not restated for a general localization.
* The norm is the one of PDEAtlas's `W^{k,r}(ℝ³)`, the maximum over the three components.
* `F` needs `p ≤ 4`, because the products are taken in `W^{k,4}`; the paper fixes `p = 4`.
  The second bound of (2.28), for `N`, does not involve the cutoff
  (`NavierStokes.SobolevConvection.norm_convection_le`).

## Relations

Uses `HeatEquation.WholeSpace.gaussianFlowOneDilateWkp`,
`norm_gaussianFlowOneDilateWkp_le`, `norm_profileTransport_le` and
`norm_lebesgueConvection_le`. PDEAtlas's `norm_cutoffSobolev_le_rpow`,
`norm_cutoffCoefficient_le_rpow` and `norm_cutoffForcing_le_rpow` are the same bounds for the
explicit localization with `p = 4` (`cutoffSobolev_explicit`, `cutoffCoefficient_explicit`,
`cutoffForcing_explicit`), with explicit constants. `isLocalization_bogovskii` provides a
localization built with a Bogovskii operator, to which the estimates apply.

## What stays open

Nothing in this file. The paths `τ ↦ L_far(τ)` and `τ ↦ F(τ)` in the weights of `X` and the
fixed point are in `Exact.Leray.FixedPointLocalization`, and the solutions of the Navier–Stokes
equations for every localization are in `Exact.Leray.Family`.
-/

@[expose] public noncomputable section

open MeasureTheory HeatEquation HeatEquation.WholeSpace SobolevSpace SobolevSpace.GraphSpace
open IncompressibleFlow NavierStokes.SobolevConvection
open scoped ContDiff ENNReal NNReal Sobolev

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

namespace IsLocalization

variable {uin : ℝ^3 → ℝ^3} {uloc w : ℝ → ℝ^3 → ℝ^3}

/-- The remainder of a localization is in `Lᵖ` for `3 < p < ∞`. -/
theorem memLp (h : IsLocalization uin uloc w) {p : ℝ≥0∞} (hp3 : 3 < p) (hp : p ≠ ⊤) {R : ℝ}
    (hR : 0 < R) : MemLp (w R) p volume := by
  obtain ⟨K, hK, hle⟩ := h.norm_le p hp3 hp
  exact (hle R hR).trans_lt (ENNReal.mul_lt_top hK.lt_top ENNReal.ofReal_lt_top)

/-- **The cutoff field `U^cut(τ)` of a localization**, as an element of `W^{k,r}(ℝ³)` in each
component: the time-one heat flow of `x ↦ -e^{τ/2} w(e^{τ/2} x)`. By the scaling of the heat flow
this is `U^cut(τ, ξ) = -e^{τ/2} (e^{e^τ Δ} w)(e^{τ/2} ξ)`; PDEAtlas proves that identity for its
cutoff (`cutoffField_eq_conv`), and it is not restated here. -/
def cutoffSobolev (h : IsLocalization uin uloc w) {p r : ℝ≥0∞} (hp3 : 3 < p) (hp : p ≠ ⊤)
    (hpr : p ≤ r) {R : ℝ} (hR : 0 < R) (k : ℕ) (τ : ℝ) : Fin 3 → W^{k,r}(ℝ^3) :=
  gaussianFlowOneDilateWkp (-(w R)) (h.memLp hp3 hp hR).neg
    ((by norm_num : (1 : ℝ≥0∞) ≤ 3).trans hp3.le) hpr k τ

/-- The cutoff field of a localization is a continuous path in `W^{k,r}(ℝ³)`. -/
theorem continuous_cutoffSobolev (h : IsLocalization uin uloc w) {p r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hp3 : 3 < p) (hp : p ≠ ⊤) (hpr : p ≤ r) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    Continuous (h.cutoffSobolev hp3 hp hpr hR k) :=
  continuous_gaussianFlowOneDilateWkp (-(w R)) (h.memLp hp3 hp hR).neg
    ((by norm_num : (1 : ℝ≥0∞) ≤ 3).trans hp3.le) hp hpr k

/-- **(2.26)** (arXiv:2509.25116v3, p. 17) for every localization: for `3 < p < ∞`,
`p ≤ r ≤ ∞` and every `k` there is a constant `C` such that for all `R > 0` and all `τ`

`‖U^cut(τ)‖_{W^{k,r}} ≤ C (e^{τ/2}/R)^{1 - 3/p}`.

The constant does not depend on `R` and `τ`. The paper fixes `p = 4`. -/
theorem norm_cutoffSobolev_le (h : IsLocalization uin uloc w) {p r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hp3 : 3 < p) (hp : p ≠ ⊤) (hpr : p ≤ r) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (hR : 0 < R) (τ : ℝ),
      ‖h.cutoffSobolev hp3 hp hpr hR k τ‖ ≤
        C * (Real.exp (τ / 2) / R) ^ (1 - 3 / p.toReal) := by
  obtain ⟨K, hK, hle⟩ := h.norm_le p hp3 hp
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ a : DerivIndex 3 k,
      (eLpNorm (iteratedFDeriv ℝ a.toList.length (heatKernelSchwartz 3))
        (ENNReal.youngExponent p r) volume).toReal := ⟨_, rfl⟩
  have hS : 0 ≤ S := hSdef ▸ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  refine ⟨S * K.toReal, mul_nonneg hS ENNReal.toReal_nonneg, fun R hR τ ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hS ENNReal.toReal_nonneg)
    (Real.rpow_nonneg (div_nonneg (Real.exp_pos _).le hR.le) _))).mpr fun i ↦ ?_
  have h1 := norm_gaussianFlowOneDilateWkp_le (-(w R)) (h.memLp hp3 hp hR).neg
    ((by norm_num : (1 : ℝ≥0∞) ≤ 3).trans hp3.le) hpr k τ i
  rw [eLpNorm_neg, ← hSdef] at h1
  have h2 : (eLpNorm (w R) p volume).toReal ≤ K.toReal * R ^ (3 / p.toReal - 1) := by
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) (hle R hR)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)] at h3
  have h4 : Real.exp (τ / 2 * (1 - ((3 : ℕ) : ℝ) * p⁻¹.toReal)) * R ^ (3 / p.toReal - 1) =
      (Real.exp (τ / 2) / R) ^ (1 - 3 / p.toReal) := by
    have e1 : (1 - ((3 : ℕ) : ℝ) * p⁻¹.toReal) = 1 - 3 / p.toReal := by
      rw [ENNReal.toReal_inv]
      push_cast
      ring
    have e2 : 3 / p.toReal - 1 = -(1 - 3 / p.toReal) := by ring
    rw [e1, e2, Real.div_rpow (Real.exp_pos _).le hR.le, ← Real.exp_mul, Real.rpow_neg hR.le]
    exact (div_eq_mul_inv _ _).symm
  calc ‖h.cutoffSobolev hp3 hp hpr hR k τ i‖
      ≤ S * Real.exp (τ / 2 * (1 - ((3 : ℕ) : ℝ) * p⁻¹.toReal)) *
          (eLpNorm (w R) p volume).toReal := h1
    _ ≤ S * Real.exp (τ / 2 * (1 - ((3 : ℕ) : ℝ) * p⁻¹.toReal)) *
          (K.toReal * R ^ (3 / p.toReal - 1)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hS (Real.exp_pos _).le)
    _ = S * K.toReal * (Real.exp (τ / 2) / R) ^ (1 - 3 / p.toReal) := by
        rw [← h4]
        ring

/-! ### (2.28) -/

/-- **The linear coefficient `L_far(τ) v = -Π(U^cut(τ)·∇v + v·∇U^cut(τ))`** of a localization
(p. 17), from vector `H^{k+1}` to vector `H^k`. -/
def cutoffCoefficient (h : IsLocalization uin uloc w) {p : ℝ≥0∞} (hp3 : 3 < p) (hp : p ≠ ⊤)
    {R : ℝ} (hR : 0 < R) (k : ℕ) (τ : ℝ) : VectorH 3 (k + 1) →L[ℝ] VectorH 3 k :=
  profileTransport k (h.cutoffSobolev hp3 hp le_top hR (k + 1) τ)

/-- The linear coefficient of a localization depends continuously on `τ`. -/
theorem continuous_cutoffCoefficient (h : IsLocalization uin uloc w) {p : ℝ≥0∞} (hp3 : 3 < p)
    (hp : p ≠ ⊤) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    Continuous (h.cutoffCoefficient hp3 hp hR k) :=
  (continuous_profileTransport k).comp (h.continuous_cutoffSobolev hp3 hp le_top hR (k + 1))

/-- **(2.28), the first bound**, for every localization: for `3 < p < ∞` and every `k` there is
a constant `C` such that `‖L_far(τ)‖_{H^{k+1} → H^k} ≤ C (e^{τ/2}/R)^{1 - 3/p}` for all `R > 0`
and all `τ`. The paper states it for `k = 2`. -/
theorem norm_cutoffCoefficient_le (h : IsLocalization uin uloc w) {p : ℝ≥0∞} (hp3 : 3 < p)
    (hp : p ≠ ⊤) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (hR : 0 < R) (τ : ℝ),
      ‖h.cutoffCoefficient hp3 hp hR k τ‖ ≤
        C * (Real.exp (τ / 2) / R) ^ (1 - 3 / p.toReal) := by
  obtain ⟨C, hC, hle⟩ := h.norm_cutoffSobolev_le hp3 hp le_top (k + 1)
  have hT := profileTransportBound_nonneg 3 k
  refine ⟨profileTransportBound 3 k * C, mul_nonneg hT hC, fun R hR τ ↦ ?_⟩
  refine (norm_profileTransport_le k _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle R hR τ) hT

/-- **The forcing `F(τ) = -Π(U^cut·∇U^cut + Ũ·∇U^cut + U^cut·∇Ũ)`** of a localization and a
profile (p. 17), in vector `H^k`. The three products are taken in `W^{k,4}`. -/
def cutoffForcing (h : IsLocalization uin uloc w) (D : Nonuniqueness.UnstableProfile)
    {p : ℝ≥0∞} (hp3 : 3 < p) (hp4 : p ≤ 4) {R : ℝ} (hR : 0 < R) (k : ℕ) (τ : ℝ) :
    VectorH 3 k :=
  -leraySobolev 3 k
    (lebesgueConvection k (h.cutoffSobolev hp3 (ne_top_of_le_ne_top (by simp) hp4) hp4 hR k τ)
        (h.cutoffSobolev hp3 (ne_top_of_le_ne_top (by simp) hp4) hp4 hR (k + 1) τ) +
      lebesgueConvection k (D.velocityWkFour k)
        (h.cutoffSobolev hp3 (ne_top_of_le_ne_top (by simp) hp4) hp4 hR (k + 1) τ) +
      lebesgueConvection k
        (h.cutoffSobolev hp3 (ne_top_of_le_ne_top (by simp) hp4) hp4 hR k τ)
        (D.velocityWkFour (k + 1)))

/-- The forcing of a localization depends continuously on `τ`. -/
theorem continuous_cutoffForcing (h : IsLocalization uin uloc w)
    (D : Nonuniqueness.UnstableProfile) {p : ℝ≥0∞} (hp3 : 3 < p) (hp4 : p ≤ 4) {R : ℝ}
    (hR : 0 < R) (k : ℕ) : Continuous (h.cutoffForcing D hp3 hp4 hR k) := by
  have hp : p ≠ ⊤ := ne_top_of_le_ne_top (by simp) hp4
  have h₁ := h.continuous_cutoffSobolev hp3 hp hp4 hR k
  have h₂ := h.continuous_cutoffSobolev hp3 hp hp4 hR (k + 1)
  have hL := (lebesgueConvection (n := 3) k).continuous
  unfold cutoffForcing
  exact ((leraySobolev 3 k).continuous.comp
    ((((hL.comp h₁).clm_apply h₂).add ((hL.comp continuous_const).clm_apply h₂)).add
      ((hL.comp h₁).clm_apply continuous_const))).neg

/-- **(2.28), the third bound**, for every localization and every unstable profile: for
`3 < p ≤ 4` and every `k` there is a constant `C` such that
`‖F(τ)‖_{H^k} ≤ C (e^{τ/2}/R)^{1 - 3/p}` for all `R ≥ 1` and all `τ ≤ 0`. The paper states it
for `k = 2`. The quadratic term has the factor squared, and the factor is at most one. -/
theorem norm_cutoffForcing_le (h : IsLocalization uin uloc w)
    (D : Nonuniqueness.UnstableProfile) {p : ℝ≥0∞} (hp3 : 3 < p) (hp4 : p ≤ 4) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (hR : 1 ≤ R) (τ : ℝ), τ ≤ 0 →
      ‖h.cutoffForcing D hp3 hp4 (zero_lt_one.trans_le hR) k τ‖ ≤
        C * (Real.exp (τ / 2) / R) ^ (1 - 3 / p.toReal) := by
  have hp : p ≠ ⊤ := ne_top_of_le_ne_top (by simp) hp4
  obtain ⟨C₁, hC₁, h₁⟩ := h.norm_cutoffSobolev_le hp3 hp hp4 k
  obtain ⟨C₂, hC₂, h₂⟩ := h.norm_cutoffSobolev_le hp3 hp hp4 (k + 1)
  have hH := holderProductBound_nonneg 3 k
  have hU₁ := norm_nonneg (D.velocityWkFour k)
  have hU₂ := norm_nonneg (D.velocityWkFour (k + 1))
  refine ⟨(3 : ℝ) ^ 2 * holderProductBound 3 k *
    (C₁ * C₂ + ‖D.velocityWkFour k‖ * C₂ + C₁ * ‖D.velocityWkFour (k + 1)‖), by positivity,
    fun R hR τ hτ ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hexp : 0 ≤ 1 - 3 / p.toReal := by
    have h3 : (3 : ℝ) ≤ p.toReal := by
      have := ENNReal.toReal_mono hp hp3.le
      simpa using this
    rw [sub_nonneg, div_le_one (by linarith)]
    exact h3
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (Real.exp (τ / 2) / R) ^ (1 - 3 / p.toReal) := ⟨_, rfl⟩
  have hρ : 0 ≤ ρ := hρdef ▸ Real.rpow_nonneg (div_nonneg (Real.exp_pos _).le hR0.le) _
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef]
    refine Real.rpow_le_one (div_nonneg (Real.exp_pos _).le hR0.le) ?_ hexp
    rw [div_le_one hR0]
    exact (Real.exp_le_one_iff.mpr (by linarith)).trans hR
  have ha₁ := h₁ R hR0 τ
  have ha₂ := h₂ R hR0 τ
  rw [← hρdef] at ha₁ ha₂ ⊢
  have hconv : ‖lebesgueConvection k (h.cutoffSobolev hp3 hp hp4 hR0 k τ)
        (h.cutoffSobolev hp3 hp hp4 hR0 (k + 1) τ) +
      lebesgueConvection k (D.velocityWkFour k) (h.cutoffSobolev hp3 hp hp4 hR0 (k + 1) τ) +
      lebesgueConvection k (h.cutoffSobolev hp3 hp hp4 hR0 k τ) (D.velocityWkFour (k + 1))‖ ≤
      (3 : ℝ) ^ 2 * holderProductBound 3 k *
        (‖h.cutoffSobolev hp3 hp hp4 hR0 k τ‖ * ‖h.cutoffSobolev hp3 hp hp4 hR0 (k + 1) τ‖ +
          ‖D.velocityWkFour k‖ * ‖h.cutoffSobolev hp3 hp hp4 hR0 (k + 1) τ‖ +
          ‖h.cutoffSobolev hp3 hp hp4 hR0 k τ‖ * ‖D.velocityWkFour (k + 1)‖) := by
    have e₁ := norm_lebesgueConvection_le k (h.cutoffSobolev hp3 hp hp4 hR0 k τ)
      (h.cutoffSobolev hp3 hp hp4 hR0 (k + 1) τ)
    have e₂ := norm_lebesgueConvection_le k (D.velocityWkFour k)
      (h.cutoffSobolev hp3 hp hp4 hR0 (k + 1) τ)
    have e₃ := norm_lebesgueConvection_le k (h.cutoffSobolev hp3 hp hp4 hR0 k τ)
      (D.velocityWkFour (k + 1))
    push_cast at e₁ e₂ e₃
    refine (norm_add₃_le).trans ?_
    calc
      _ ≤ _ := add_le_add (add_le_add e₁ e₂) e₃
      _ = _ := by ring
  rw [cutoffForcing, norm_neg]
  calc
    _ ≤ _ := norm_leraySobolev_le _
    _ ≤ (3 : ℝ) ^ 2 * holderProductBound 3 k * (C₁ * ρ * (C₂ * ρ) +
        ‖D.velocityWkFour k‖ * (C₂ * ρ) + C₁ * ρ * ‖D.velocityWkFour (k + 1)‖) := by
      refine hconv.trans ?_
      gcongr
    _ = (3 : ℝ) ^ 2 * holderProductBound 3 k * (C₁ * C₂ * ρ +
        (‖D.velocityWkFour k‖ * C₂ + C₁ * ‖D.velocityWkFour (k + 1)‖)) * ρ := by ring
    _ ≤ (3 : ℝ) ^ 2 * holderProductBound 3 k * (C₁ * C₂ * 1 +
        (‖D.velocityWkFour k‖ * C₂ + C₁ * ‖D.velocityWkFour (k + 1)‖)) * ρ := by
      gcongr
    _ = (3 : ℝ) ^ 2 * holderProductBound 3 k *
        (C₁ * C₂ + ‖D.velocityWkFour k‖ * C₂ + C₁ * ‖D.velocityWkFour (k + 1)‖) * ρ := by ring

end IsLocalization

/-- **PDEAtlas's cutoff field is the cutoff field of the explicit localization**, with
`p = 4`: `Nonuniqueness.cutoffSobolev D R k hr τ` is `IsLocalization.cutoffSobolev` of
`isLocalization_explicit` for the far field `‖x‖⁻¹ A(x)` of the profile. PDEAtlas's
`norm_cutoffSobolev_le_rpow` is the bound of `IsLocalization.norm_cutoffSobolev_le` for it, with an
explicit constant. -/
theorem cutoffSobolev_explicit (D : Nonuniqueness.UnstableProfile) {R : ℝ} (hR : 0 < R)
    (k : ℕ) {r : ℝ≥0∞} (hr : 4 ≤ r) (τ : ℝ) :
    (isLocalization_explicit (fun x _ hc ↦ D.farField_smul x hc)
      (fun _ hx ↦ D.contDiffAt_farField hx) D.datum_divergenceFree).cutoffSobolev
        (p := 4) (by norm_num) (by simp) hr hR k τ = Nonuniqueness.cutoffSobolev D R k hr τ :=
  rfl

/-- PDEAtlas's `L_far` is the one of the explicit localization, with `p = 4`. PDEAtlas's
`norm_cutoffCoefficient_le_rpow` is the bound of `IsLocalization.norm_cutoffCoefficient_le` for
it, with an explicit constant. -/
theorem cutoffCoefficient_explicit (D : Nonuniqueness.UnstableProfile) {R : ℝ} (hR : 0 < R)
    (k : ℕ) (τ : ℝ) :
    (isLocalization_explicit (fun x _ hc ↦ D.farField_smul x hc)
      (fun _ hx ↦ D.contDiffAt_farField hx) D.datum_divergenceFree).cutoffCoefficient
        (p := 4) (by norm_num) (by simp) hR k τ = Nonuniqueness.cutoffCoefficient D R k τ :=
  rfl

/-- PDEAtlas's forcing `F` is the one of the explicit localization, with `p = 4`. PDEAtlas's
`norm_cutoffForcing_le_rpow` is the bound of `IsLocalization.norm_cutoffForcing_le` for it, with
an explicit constant. -/
theorem cutoffForcing_explicit (D : Nonuniqueness.UnstableProfile) {R : ℝ} (hR : 0 < R)
    (k : ℕ) (τ : ℝ) :
    (isLocalization_explicit (fun x _ hc ↦ D.farField_smul x hc)
      (fun _ hx ↦ D.contDiffAt_farField hx) D.datum_divergenceFree).cutoffForcing D
        (p := 4) (by norm_num) le_rfl hR k τ = Nonuniqueness.cutoffForcing D R k τ :=
  rfl

end NavierStokes.Nonuniqueness.Exact
