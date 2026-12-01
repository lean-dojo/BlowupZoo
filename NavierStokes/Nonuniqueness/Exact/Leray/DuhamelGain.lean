/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.RealOrders
public import PDE.Analysis.MeasureTheory.IntervalIntegral
public import PDE.Analysis.Evolution.Semigroup.Duhamel.AncientLowerIntegral
public import PDE.Spaces.Sobolev.Fractional.WholeSpace.BochnerIntegral

/-!
# The Duhamel integrals of (2.30) at real Sobolev orders

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes equation*, arXiv:2509.25116v3: the map (2.30) and the estimate
(2.32) (p. 18), the display before (2.34) (p. 19), and on p. 20 "The smoothing estimates and
(2.30) bootstrap the correction to all spatial Sobolev orders on each positive-time interval,
so `u` is smooth for `t > 0`."

## Motivation

On a time interval the correction is `e^{(t-a)L_Ũ} U(a)` plus a Duhamel integral
`∫_a^t e^{(t-s)L_Ũ} G(s) ds` of the forcing `G = L_far U + F + N(U, U)`. The forcing is one order
below `U` by (2.28). The first term is in every `H^σ` for `t > a` by the smoothing estimate. Is
the integral, a Bochner integral in `L²`, bounded in `H^{σ₂}` when the forcing is bounded in
`H^{σ₁}`, for `σ₂ < σ₁ + 2`? With `σ₂ = σ₁ + 3/2` this is the estimate behind a gain of half an
order in a step of the bootstrap on the paper's route. The same question for the integrals of
(2.30) over the past is the estimate (2.32).

## The idea

The `H^σ` norm of a Bochner integral in `L²` is at most the integral of the `H^σ` norms
(`SobolevSpace.Fractional.besselEnergy_integral_le`); nothing is asked about the measurability
of the integrand in `H^σ`. The smoothing estimate bounds the norm of `e^{(t-s)L_Ũ} G(s)` in
`H^{σ₂}` by `(t - s)^{-(σ₂-σ₁)/2}` times the norm of `G(s)` in `H^{σ₁}`, and the power is
integrable at `s = t` exactly when `σ₂ - σ₁ < 2`.

The statements bound the Bochner integral in `L²`. If the integrand is not Bochner integrable
in `L²`, the integral is zero by convention and the bounds say nothing. For a continuous
forcing the integrand over a finite interval is continuous (PDEAtlas's
`continuous_duhamelIntegrand`), so it is integrable.

## Main results

For **all** unstable profiles `D` of PDEAtlas.

* `sobolevNorm_integral_le` (all real `σ`, all measures, all functions with values in complex
  vector `L²`): **`‖∫ g‖_{H^σ} ≤ ∫ ‖g‖_{H^σ}`**; `rpow_fieldEnergy_integral_le`: the same for
  real fields.
* `sobolevNorm_integral_kernel_le` (all sets `S` of lags, all kernels `K x`, `x ∈ S`, with
  `‖K x z‖²_{H^{σ₂}} ≤ k(x) ‖z‖²_{H^{σ₁}}`, all forcings, all measures with `t - s ∈ S` almost
  everywhere): `‖∫ K(t - s) G(s) dμ(s)‖_{H^{σ₂}} ≤ ∫ k(t - s)^{1/2} ‖G(s)‖_{H^{σ₁}} dμ(s)`.
* `exists_sobolevNorm_duhamel_le` (all real `0 ≤ σ₁ ≤ σ₂`, all forcings `G`, all `a ≤ t`):
  `‖∫_a^t e^{(t-s)L_Ũ} G(s) ds‖_{H^{σ₂}} ≤ ∫_a^t (C (t-s)^{-(σ₂-σ₁)} e^{ω(t-s)})^{1/2}
  ‖G(s)‖_{H^{σ₁}} ds`.
* `exists_sobolevNorm_stableDuhamel_le` (every `δ > 0`, all real `0 ≤ σ₁ ≤ σ₂`, all forcings, all
  `τ`): the same for the stable part of (2.30),
  `‖∫_{-∞}^τ e^{(τ-s)A_s} P_s G(s) ds‖_{H^{σ₂}} ≤ ∫_{-∞}^τ (C (τ-s)^{-(σ₂-σ₁)} e^{2δ(τ-s)})^{1/2}
  ‖G(s)‖_{H^{σ₁}} ds`; at `(σ₁, σ₂) = (2, 3)` this is the first step of (2.32).
* `exists_sobolevNorm_duhamel_le_mul` (all real `0 ≤ σ₁ ≤ σ₂ < σ₁ + 2`, all `T`, all forcings
  with `‖G(s)‖_{H^{σ₁}} ≤ M` on `(a, t)`, `t - a ≤ T`): **the Duhamel integral has norm at most
  `K M` in `H^{σ₂}`**, `K` depending on `σ₁`, `σ₂`, `T` and the profile only. This is the
  estimate that a step of the bootstrap uses.
* `exists_sobolevNorm_stableDuhamel_le_mul` (all `0 < δ < δ₁`, all real
  `0 ≤ σ₁ ≤ σ₂ < σ₁ + 2`, all `τ`, all forcings with `‖G(s)‖_{H^{σ₁}} ≤ M e^{δ₁s}` for `s < τ`):
  `‖∫_{-∞}^τ e^{(τ-s)A_s} P_s G(s) ds‖_{H^{σ₂}} ≤ K M e^{δ₁τ}`; at `(σ₁, σ₂) = (2, 3)` this is the
  stable part of (2.32).
* `exists_sobolevNorm_unstableDuhamel_le_mul` (all eigenvalues `λ_j` with positive real part,
  all `0 < δ < δ₁` with `2δ ≤ Re λ_j`, all real `σ ≥ 0`, all `τ ≤ 0`, all forcings with
  `‖G(s)‖_{L²} ≤ M e^{δ₁s}` for `τ < s ≤ 0`):
  `‖∫_τ^0 e^{(τ-s)A_j} P_{λ_j} G(s) ds‖_{H^σ} ≤ K M e^{δτ}`, the unstable parts of (2.30).

## Relations

Uses `SobolevSpace.Fractional.besselEnergy_integral_comp_le`,
`SobolevSpace.Fractional.complexFamilyCLM`, `sobolevEnergy_eq_besselEnergy`, the smoothing
estimates `exists_sobolevEnergy_linearizedSemigroup_le`, `exists_sobolevEnergy_stableFlow_le`
and `exists_sobolevEnergy_unstableFlow_le`, `PDE.Analysis.integral_rpow_sub_left` and the mass
of the kernel `PDE.Analysis.Evolution.lintegral_Iio_rpow_mul_exp`. The integral over `[a, t]` is
PDEAtlas's `StronglyContinuousSemigroup.duhamel` when `a = 0` (an `example` in this file).

Not linked in Lean: PDEAtlas's `PDE.Analysis.Evolution.norm_ancientDuhamel_le` and
`PDE.Analysis.Evolution.norm_forwardDuhamel_le_of_le` are the bounds of the integral over the
past and of the forward integral for a forcing with values in a Banach space and a kernel of
bounded operators (the instance of the first for the spaces `H^σ` is
`exists_norm_ancientDuhamel_stableFlowH_le`), and level 9's
`Breakdown.SmoothFlow.hsNormSq_heatIntegral_le` is the gain of one order for the heat kernel
with a jointly measurable forcing. Here the forcing has values in `L²` and is not assumed
measurable in `H^{σ₁}`.

## What stays open

* The bootstrap on the paper's route, at real orders: the induction over the orders needs the
  mild form of the correction with `linearizedSemigroup D` in complex `L²`, and (2.28) at real
  orders (`exists_besselEnergy_cutoffCoefficient_le`, `exists_besselEnergy_nonlinear_le`,
  `exists_besselEnergy_cutoffForcing_le`) applied to its forcing. Neither is written. PDEAtlas
  proves the conclusion for its family at integer orders by another route:
  `NavierStokes.Nonuniqueness.forwardMild_of_mixed` is the mild form in real `H³`, and
  `NavierStokes.Nonuniqueness.exists_correctionLift` puts the correction in every `H^m`.
* The bounds of the three parts of (2.30) are not assembled into the bound of the map `T` in
  the norm of the space `X` at real orders; the forcing is a hypothesis here, and (2.28) at real
  orders bounds it.
* Integrability of the integrands in `L²` is not proved here; it is a matter of measurability.

## Readings

* The norms are the Bessel norms of real order of reading 59, with values in `[0, ∞]`; the
  integral on the right is the lower integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open PDE.Analysis PDE.Analysis.Complexification PDE.Analysis.Evolution
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Fractional
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.Exact

/-- Real vector `L²(ℝ³; ℝ³)` as a Hilbert space. -/
local notation "L2" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-- **Minkowski's inequality for the `H^σ` norm of a Bochner integral in `L²`.** For every real
`σ`, every measure `μ` and every function `g` with values in complex vector `L²`,

`‖∫ g dμ‖_{H^σ} ≤ ∫ ‖g‖_{H^σ} dμ`.

The integral on the left is the Bochner integral in `L²`, and the one on the right is the lower
integral, which may be infinite. Nothing is asked about the measurability of `g` in `H^σ`. -/
theorem sobolevNorm_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (σ : ℝ)
    (g : α → Complexification L2) :
    sobolevNorm σ (∫ a, g a ∂μ) ≤ ∫⁻ a, sobolevNorm σ (g a) ∂μ := by
  simp only [sobolevNorm, sobolevEnergy_eq_besselEnergy]
  exact besselEnergy_integral_comp_le σ ((complexFamilyCLM 3 3).restrictScalars ℝ) g

/-- **Minkowski's inequality for real fields**: for every real `σ`, every measure `μ` and every
function `g` with values in real vector `L²`, `‖∫ g dμ‖_{H^σ} ≤ ∫ ‖g‖_{H^σ} dμ`. A real field is a
complex field with the same energy. -/
theorem rpow_fieldEnergy_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (σ : ℝ)
    (g : α → L2) :
    fieldEnergy σ (∫ a, g a ∂μ) ^ (1 / 2 : ℝ) ≤ ∫⁻ a, fieldEnergy σ (g a) ^ (1 / 2 : ℝ) ∂μ := by
  have h := sobolevNorm_integral_le (μ := μ) σ fun a ↦ ofRealLI (g a)
  rw [ofRealLI.integral_comp_comm] at h
  simpa only [sobolevNorm, ofRealLI_apply, sobolevEnergy_ofReal] using h

/-- **A kernel with a smoothing estimate, under a Bochner integral.** Let `K x`, for the lags
`x` in a set `S`, be maps of complex vector `L²` with `‖K x z‖²_{H^{σ₂}} ≤ k(x) ‖z‖²_{H^{σ₁}}`.
Then, for every forcing `G`, every `t` and every measure `μ` on the line with `t - s ∈ S` for
almost every `s`,

`‖∫ K(t - s) G(s) dμ(s)‖_{H^{σ₂}} ≤ ∫ k(t - s)^{1/2} ‖G(s)‖_{H^{σ₁}} dμ(s)`.

Minkowski's inequality moves the norm inside the integral. -/
theorem sobolevNorm_integral_kernel_le {σ₁ σ₂ : ℝ}
    {K : ℝ → Complexification L2 → Complexification L2} {k : ℝ → ℝ} {S : Set ℝ}
    (hK : ∀ x ∈ S, ∀ z, sobolevEnergy σ₂ (K x z) ≤ ENNReal.ofReal (k x) * sobolevEnergy σ₁ z)
    (G : ℝ → Complexification L2) (t : ℝ) {μ : Measure ℝ} (hμ : ∀ᵐ s ∂μ, t - s ∈ S) :
    sobolevNorm σ₂ (∫ s, K (t - s) (G s) ∂μ) ≤
      ∫⁻ s, ENNReal.ofReal (k (t - s)) ^ (1 / 2 : ℝ) * sobolevNorm σ₁ (G s) ∂μ := by
  refine (sobolevNorm_integral_le σ₂ _).trans (lintegral_mono_ae ?_)
  filter_upwards [hμ] with s hs
  change sobolevEnergy σ₂ (K (t - s) (G s)) ^ (1 / 2 : ℝ) ≤ _
  refine (ENNReal.rpow_le_rpow (hK (t - s) hs (G s)) (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  rfl

variable (D : Nonuniqueness.UnstableProfile)

/-- The integral over `[0, t]` is PDEAtlas's Duhamel integral of the linearized evolution. -/
example (G : ℝ → Complexification L2) (t : ℝ) :
    (linearizedSemigroup D).duhamel G t =
      ∫ s in (0 : ℝ)..t, linearizedSemigroup D (t - s).toNNReal (G s) := rfl

/-- **The smoothing estimate under the Duhamel integral** (p. 20). For all real `0 ≤ σ₁ ≤ σ₂`
there are `C > 0` and `ω ≥ 0` such that, for every forcing `G` with values in complex vector `L²`
and all `a ≤ t`,

`‖∫_a^t e^{(t-s)L_Ũ} G(s) ds‖_{H^{σ₂}} ≤ ∫_a^t (C (t-s)^{-(σ₂-σ₁)} e^{ω(t-s)})^{1/2}
‖G(s)‖_{H^{σ₁}} ds`.

The integral on the left is the Bochner integral in `L²`. Minkowski's inequality moves the norm
inside, and the smoothing estimate is applied for each `s < t`. -/
theorem exists_sobolevNorm_duhamel_le {σ₁ σ₂ : ℝ} (h₁ : 0 ≤ σ₁) (h₁₂ : σ₁ ≤ σ₂) :
    ∃ C ω : ℝ, 0 < C ∧ 0 ≤ ω ∧ ∀ (G : ℝ → Complexification L2) (a t : ℝ), a ≤ t →
      sobolevNorm σ₂ (∫ s in a..t, linearizedSemigroup D (t - s).toNNReal (G s)) ≤
        ∫⁻ s in Ioo a t,
          ENNReal.ofReal ((C * (t - s) ^ (-(σ₂ - σ₁)) * Real.exp (ω * (t - s))) ^ (1 / 2 : ℝ)) *
            sobolevNorm σ₁ (G s) := by
  obtain ⟨C, ω, hC, hω, h⟩ := exists_sobolevEnergy_linearizedSemigroup_le D h₁ h₁₂
  refine ⟨C, ω, hC, hω, fun G a t hat ↦ ?_⟩
  have hK : ∀ x ∈ Ioi (0 : ℝ), ∀ z : Complexification L2,
      sobolevEnergy σ₂ (linearizedSemigroup D x.toNNReal z) ≤
        ENNReal.ofReal (C * x ^ (-(σ₂ - σ₁)) * Real.exp (ω * x)) * sobolevEnergy σ₁ z := by
    intro x hx z
    have hx : 0 < x := hx
    have hE := h x.toNNReal (Real.toNNReal_pos.2 hx) z
    rwa [Real.coe_toNNReal _ hx.le] at hE
  rw [intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo]
  refine (sobolevNorm_integral_kernel_le (K := fun x z ↦ linearizedSemigroup D x.toNNReal z) hK G t
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ sub_pos.2 hs.2)).trans
    (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ le_of_eq ?_)
  have hts : 0 < t - s := sub_pos.2 hs.2
  rw [ENNReal.ofReal_rpow_of_pos (by positivity)]

/-- **(2.30) and (2.31): the stable part of the Duhamel map at real orders** (pp. 18-19, the
first step of (2.32), "by (2.30), (2.31)"). For every `δ > 0` and all real `0 ≤ σ₁ ≤ σ₂` there is
`C > 0` such that, for every forcing `G` with values in complex vector `L²` and every `τ`,

`‖∫_{-∞}^τ e^{(τ-s)A_s} P_s G(s) ds‖_{H^{σ₂}} ≤ ∫_{-∞}^τ (C (τ-s)^{-(σ₂-σ₁)} e^{2δ(τ-s)})^{1/2}
‖G(s)‖_{H^{σ₁}} ds`.

The paper has `(σ₁, σ₂) = (2, 3)`, where the kernel is `(τ - s)^{-1/2} e^{δ(τ-s)}`. -/
theorem exists_sobolevNorm_stableDuhamel_le {δ σ₁ σ₂ : ℝ} (hδ : 0 < δ) (h₁ : 0 ≤ σ₁)
    (h₁₂ : σ₁ ≤ σ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : ℝ → Complexification L2) (τ : ℝ),
      sobolevNorm σ₂
          (∫ s in Iic τ, linearizedSemigroup D (τ - s).toNNReal (stableProjection D (G s))) ≤
        ∫⁻ s in Iio τ,
          ENNReal.ofReal
              ((C * (τ - s) ^ (-(σ₂ - σ₁)) * Real.exp (2 * δ * (τ - s))) ^ (1 / 2 : ℝ)) *
            sobolevNorm σ₁ (G s) := by
  obtain ⟨C, hC, h⟩ := exists_sobolevEnergy_stableFlow_le D hδ h₁ h₁₂
  refine ⟨C, hC, fun G τ ↦ ?_⟩
  have hK : ∀ x ∈ Ioi (0 : ℝ), ∀ z : Complexification L2,
      sobolevEnergy σ₂ (linearizedSemigroup D x.toNNReal (stableProjection D z)) ≤
        ENNReal.ofReal (C * x ^ (-(σ₂ - σ₁)) * Real.exp (2 * δ * x)) * sobolevEnergy σ₁ z := by
    intro x hx z
    have hx : 0 < x := hx
    have hE := h x.toNNReal (Real.toNNReal_pos.2 hx) z
    rwa [Real.coe_toNNReal _ hx.le] at hE
  rw [integral_Iic_eq_integral_Iio]
  refine (sobolevNorm_integral_kernel_le
    (K := fun x z ↦ linearizedSemigroup D x.toNNReal (stableProjection D z)) hK G τ
    ((ae_restrict_mem measurableSet_Iio).mono fun s hs ↦ sub_pos.2 hs)).trans
    (setLIntegral_mono' measurableSet_Iio fun s hs ↦ le_of_eq ?_)
  have hts : 0 < τ - s := sub_pos.2 hs
  rw [ENNReal.ofReal_rpow_of_pos (by positivity)]

/-- The kernel of the smoothing estimate is at most a constant times `x^{-(σ₂-σ₁)/2}` on
`0 < x ≤ T`. -/
private theorem rpow_half_kernel_le {C ω d x T : ℝ} (hC : 0 < C) (hω : 0 ≤ ω) (hx : 0 < x)
    (hxT : x ≤ T) :
    (C * x ^ (-d) * Real.exp (ω * x)) ^ (1 / 2 : ℝ) ≤
      C ^ (1 / 2 : ℝ) * Real.exp (ω * T / 2) * x ^ (-(d / 2)) := by
  have h1 : (C * x ^ (-d) * Real.exp (ω * x)) ^ (1 / 2 : ℝ) =
      C ^ (1 / 2 : ℝ) * x ^ (-(d / 2)) * Real.exp (ω * x / 2) := by
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow hC.le (by positivity),
      ← Real.rpow_mul hx.le, ← Real.exp_mul]
    congr 2
    · congr 1
      ring
    · congr 1
      ring
  rw [h1, mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  exact Real.exp_le_exp.2 (by nlinarith)

/-- **The Duhamel estimate of a step of the bootstrap** (p. 20, "The smoothing estimates and
(2.30) bootstrap the correction to all spatial Sobolev orders on each positive-time interval").
Let `0 ≤ σ₁ ≤ σ₂ < σ₁ + 2` and `T` be real. There is `K` such that, for every forcing `G` with
values in complex vector `L²`, all `a ≤ t` with `t - a ≤ T` and every `M`, if
`‖G(s)‖_{H^{σ₁}} ≤ M` for `a < s < t`, then

`‖∫_a^t e^{(t-s)L_Ũ} G(s) ds‖_{H^{σ₂}} ≤ K M`.

So the Duhamel integral of a forcing that is bounded in `H^{σ₁}` is bounded in `H^{σ₂}`, with a
gain of less than two orders. The kernel `(t - s)^{-(σ₂-σ₁)/2}` is integrable because
`σ₂ - σ₁ < 2`. The integral is the Bochner integral in `L²`; if the integrand is not integrable
there, it is zero and the bound says nothing. -/
theorem exists_sobolevNorm_duhamel_le_mul {σ₁ σ₂ : ℝ} (h₁ : 0 ≤ σ₁) (h₁₂ : σ₁ ≤ σ₂)
    (h₂ : σ₂ < σ₁ + 2) (T : ℝ) :
    ∃ K : ℝ≥0, ∀ (G : ℝ → Complexification L2) (a t : ℝ), a ≤ t → t - a ≤ T → ∀ M : ℝ≥0∞,
      (∀ s ∈ Ioo a t, sobolevNorm σ₁ (G s) ≤ M) →
      sobolevNorm σ₂ (∫ s in a..t, linearizedSemigroup D (t - s).toNNReal (G s)) ≤ K * M := by
  obtain ⟨C, ω, hC, hω, h⟩ := exists_sobolevNorm_duhamel_le D h₁ h₁₂
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (σ₂ - σ₁) / 2 := ⟨_, rfl⟩
  have hβ1 : β < 1 := by rw [hβ]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = C ^ (1 / 2 : ℝ) * Real.exp (ω * T / 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨(c * (T ^ (-β + 1) / (-β + 1))).toNNReal, fun G a t hat hT M hM ↦ ?_⟩
  refine (h G a t hat).trans ?_
  have hmeas : Measurable fun s : ℝ ↦ ENNReal.ofReal (c * (t - s) ^ (-β)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_const.sub measurable_id).pow_const _))
  have hint : IntegrableOn (fun s : ℝ ↦ c * (t - s) ^ (-β)) (Ioo a t) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hat).1
      (intervalIntegrable_rpow_sub_left (a := a) (t := t) (r := -β) (by linarith))).const_mul c
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a t)] fun s : ℝ ↦ c * (t - s) ^ (-β) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      mul_nonneg hc0.le (Real.rpow_nonneg (sub_nonneg.2 hs.2.le) _)
  have hval : ∫ s in Ioo a t, c * (t - s) ^ (-β) = c * ((t - a) ^ (-β + 1) / (-β + 1)) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hat, integral_rpow_sub_left (by linarith)]
  calc ∫⁻ s in Ioo a t,
        ENNReal.ofReal ((C * (t - s) ^ (-(σ₂ - σ₁)) * Real.exp (ω * (t - s))) ^ (1 / 2 : ℝ)) *
          sobolevNorm σ₁ (G s)
      ≤ ∫⁻ s in Ioo a t, ENNReal.ofReal (c * (t - s) ^ (-β)) * M := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦
          mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hM s hs)
        have hk := rpow_half_kernel_le (d := σ₂ - σ₁) hC hω (sub_pos.2 hs.2)
          (by linarith [hs.1] : t - s ≤ T)
        rw [hc, hβ]
        exact hk
    _ = (∫⁻ s in Ioo a t, ENNReal.ofReal (c * (t - s) ^ (-β))) * M := lintegral_mul_const _ hmeas
    _ = ENNReal.ofReal (c * ((t - a) ^ (-β + 1) / (-β + 1))) * M := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hval]
    _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        refine mul_le_mul_of_nonneg_left ?_ hc0.le
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_nonneg.2 hat) hT (by linarith)) (by linarith)

/-- The kernel of (2.31) times the weight of the forcing: for `s < τ`,
`(C (τ-s)^{-d} e^{2δ(τ-s)})^{1/2} e^{δ₁s} = C^{1/2} e^{δτ} (τ-s)^{-d/2} e^{(δ₁-δ)s}`. -/
private theorem rpow_half_stableKernel_mul {C δ δ₁ d τ s : ℝ} (hC : 0 < C) (hs : s < τ) :
    (C * (τ - s) ^ (-d) * Real.exp (2 * δ * (τ - s))) ^ (1 / 2 : ℝ) * Real.exp (δ₁ * s) =
      C ^ (1 / 2 : ℝ) * Real.exp (δ * τ) *
        ((τ - s) ^ (-(d / 2)) * Real.exp ((δ₁ - δ) * s)) := by
  have hx : 0 < τ - s := sub_pos.2 hs
  have e1 : -d * (1 / 2) = -(d / 2) := by ring
  have e2 : Real.exp (2 * δ * (τ - s) * (1 / 2)) * Real.exp (δ₁ * s) =
      Real.exp (δ * τ) * Real.exp ((δ₁ - δ) * s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow hC.le (by positivity),
    ← Real.rpow_mul hx.le, ← Real.exp_mul, e1, mul_assoc, e2]
  ring

/-- **The stable part of the Duhamel map, with the weights of the fixed point** (pp. 18-19,
(2.32)). Let `0 < δ < δ₁` and `0 ≤ σ₁ ≤ σ₂ < σ₁ + 2`. There is `K` such that, for every forcing
`G` with values in complex vector `L²`, every `τ` and every `M`, if
`‖G(s)‖_{H^{σ₁}} ≤ M e^{δ₁s}` for `s < τ`, then

`‖∫_{-∞}^τ e^{(τ-s)A_s} P_s G(s) ds‖_{H^{σ₂}} ≤ K M e^{δ₁τ}`.

This is (2.30), (2.31) and "the integral computation for `δ₁ > δ`" of p. 18, at real orders; the
paper has `(σ₁, σ₂) = (2, 3)` and bounds the integral by `e^{δτ}` for `τ ≤ 0`, where
`e^{δ₁τ} ≤ e^{δτ}`. The integral of the kernel is computed exactly, with the Gamma function:
`K = C^{1/2} Γ(1 - β) / (δ₁ - δ)^{1-β}`, `β = (σ₂ - σ₁)/2`. -/
theorem exists_sobolevNorm_stableDuhamel_le_mul {δ δ₁ σ₁ σ₂ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < δ₁)
    (h₁ : 0 ≤ σ₁) (h₁₂ : σ₁ ≤ σ₂) (h₂ : σ₂ < σ₁ + 2) :
    ∃ K : ℝ≥0, ∀ (G : ℝ → Complexification L2) (τ : ℝ) (M : ℝ≥0∞),
      (∀ s < τ, sobolevNorm σ₁ (G s) ≤ M * ENNReal.ofReal (Real.exp (δ₁ * s))) →
      sobolevNorm σ₂
          (∫ s in Iic τ, linearizedSemigroup D (τ - s).toNNReal (stableProjection D (G s))) ≤
        K * M * ENNReal.ofReal (Real.exp (δ₁ * τ)) := by
  obtain ⟨C, hC, h⟩ := exists_sobolevNorm_stableDuhamel_le D hδ h₁ h₁₂
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (σ₂ - σ₁) / 2 := ⟨_, rfl⟩
  have hβ1 : β < 1 := by rw [hβ]; linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = δ₁ - δ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith
  refine ⟨(C ^ (1 / 2 : ℝ) * smoothingMass β a).toNNReal, fun G τ M hM ↦ ?_⟩
  refine (h G τ).trans ?_
  have hmeas : Measurable fun s : ℝ ↦ ENNReal.ofReal ((τ - s) ^ (-β) * Real.exp (a * s)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_const.sub measurable_id).pow_const _).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
  have hK : ((C ^ (1 / 2 : ℝ) * smoothingMass β a).toNNReal : ℝ≥0∞) =
      ENNReal.ofReal (C ^ (1 / 2 : ℝ) * smoothingMass β a) := rfl
  have hexp : Real.exp (a * τ) * Real.exp (δ * τ) = Real.exp (δ₁ * τ) := by
    rw [← Real.exp_add, ha]
    congr 1
    ring
  calc ∫⁻ s in Iio τ,
        ENNReal.ofReal
            ((C * (τ - s) ^ (-(σ₂ - σ₁)) * Real.exp (2 * δ * (τ - s))) ^ (1 / 2 : ℝ)) *
          sobolevNorm σ₁ (G s)
      ≤ ∫⁻ s in Iio τ, ENNReal.ofReal ((τ - s) ^ (-β) * Real.exp (a * s)) *
          (ENNReal.ofReal (C ^ (1 / 2 : ℝ) * Real.exp (δ * τ)) * M) := by
        refine setLIntegral_mono' measurableSet_Iio fun s hs ↦ ?_
        have hts : 0 < τ - s := sub_pos.2 hs
        refine (mul_le_mul' le_rfl (hM s hs)).trans_eq ?_
        rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
          rpow_half_stableKernel_mul hC hs, ← hβ, ← ha, ENNReal.ofReal_mul (by positivity)]
        ring
    _ = (∫⁻ s in Iio τ, ENNReal.ofReal ((τ - s) ^ (-β) * Real.exp (a * s))) *
          (ENNReal.ofReal (C ^ (1 / 2 : ℝ) * Real.exp (δ * τ)) * M) :=
        lintegral_mul_const _ hmeas
    _ = _ := by
        rw [lintegral_Iio_rpow_mul_exp hβ1 ha0 τ, hK, ← hexp,
          ENNReal.ofReal_mul (Real.exp_pos (a * τ)).le,
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ C ^ (1 / 2 : ℝ)),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ C ^ (1 / 2 : ℝ)),
          ENNReal.ofReal_mul (Real.exp_pos (a * τ)).le]
        ring

/-- **The unstable parts of the Duhamel map at every real order** (pp. 18-19, (2.30) and the
display before (2.34)). Let `λ_j` be an eigenvalue with positive real part, `0 < δ` with
`2δ ≤ Re λ_j`, `δ < δ₁` and `σ ≥ 0`. There is `K` such that, for every forcing `G` with values
in complex vector `L²`, every `τ ≤ 0` and every `M`, if `‖G(s)‖_{L²} ≤ M e^{δ₁s}` for
`τ < s ≤ 0`, then

`‖∫_τ^0 e^{(τ-s)A_j} P_{λ_j} G(s) ds‖_{H^σ} ≤ K M e^{δτ}`.

The kernel is bounded from `L²` to every `H^σ` with the rate of (2.29), and for `s ≥ τ` that
rate is at most `e^{δ(τ-s)}`. -/
theorem exists_sobolevNorm_unstableDuhamel_le_mul {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D)
    {δ δ₁ σ : ℝ} (hδ : 0 < δ) (hδμ : 2 * δ ≤ μ.re) (hδ₁ : δ < δ₁) (hσ : 0 ≤ σ) :
    ∃ K : ℝ≥0, ∀ (G : ℝ → Complexification L2) (τ : ℝ), τ ≤ 0 → ∀ M : ℝ≥0∞,
      (∀ s ∈ Ioc τ 0, sobolevNorm 0 (G s) ≤ M * ENNReal.ofReal (Real.exp (δ₁ * s))) →
      sobolevNorm σ (∫ s in τ..0, unstableFlow D μ (τ - s) (G s)) ≤
        K * M * ENNReal.ofReal (Real.exp (δ * τ)) := by
  obtain ⟨C, h⟩ := exists_sobolevEnergy_unstableFlow_le hμ hδ hσ
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = δ₁ - δ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith
  refine ⟨(√|C| * (1 / a)).toNNReal, fun G τ hτ M hM ↦ ?_⟩
  have hK : ∀ x ∈ Iic (0 : ℝ), ∀ z : Complexification L2,
      sobolevEnergy σ (unstableFlow D μ x z) ≤
        ENNReal.ofReal (|C| * Real.exp (2 * (δ * x))) * sobolevEnergy 0 z := by
    intro x hx z
    have hx : x ≤ 0 := hx
    refine (h x z).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have he : μ.re * x + δ * |x| ≤ δ * x := by
      rw [abs_of_nonpos hx]
      nlinarith
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (abs_nonneg C))
  have hmeas : Measurable fun s : ℝ ↦ ENNReal.ofReal (Real.exp (a * s)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hmass : ∫⁻ s in Ioc τ 0, ENNReal.ofReal (Real.exp (a * s)) ≤ ENNReal.ofReal (1 / a) := by
    refine (lintegral_mono_set Ioc_subset_Iic_self).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic ha0 0)
      (Filter.Eventually.of_forall fun s ↦ (Real.exp_pos _).le), integral_exp_mul_Iic ha0,
      mul_zero, Real.exp_zero]
  rw [intervalIntegral.integral_of_le hτ]
  refine (sobolevNorm_integral_kernel_le (K := fun x z ↦ unstableFlow D μ x z) hK G τ
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ sub_nonpos.2 hs.1.le)).trans ?_
  calc ∫⁻ s in Ioc τ 0, ENNReal.ofReal (|C| * Real.exp (2 * (δ * (τ - s)))) ^ (1 / 2 : ℝ) *
        sobolevNorm 0 (G s)
      ≤ ∫⁻ s in Ioc τ 0, ENNReal.ofReal (Real.exp (a * s)) *
          (ENNReal.ofReal (√|C| * Real.exp (δ * τ)) * M) := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
        refine (mul_le_mul' le_rfl (hM s hs)).trans_eq ?_
        have hk : (|C| * Real.exp (2 * (δ * (τ - s)))) ^ (1 / 2 : ℝ) * Real.exp (δ₁ * s) =
            √|C| * Real.exp (δ * τ) * Real.exp (a * s) := by
          have e1 : Real.exp (2 * (δ * (τ - s))) ^ (1 / 2 : ℝ) = Real.exp (δ * (τ - s)) := by
            rw [← Real.exp_mul]
            congr 1
            ring
          have e2 : Real.exp (δ * (τ - s)) * Real.exp (δ₁ * s) =
              Real.exp (δ * τ) * Real.exp (a * s) := by
            rw [← Real.exp_add, ← Real.exp_add, ha]
            congr 1
            ring
          rw [Real.mul_rpow (abs_nonneg C) (Real.exp_pos _).le, e1, ← Real.sqrt_eq_rpow,
            mul_assoc, e2, mul_assoc]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), mul_left_comm,
          ← ENNReal.ofReal_mul (by positivity), hk, ENNReal.ofReal_mul (by positivity)]
        ring
    _ = (∫⁻ s in Ioc τ 0, ENNReal.ofReal (Real.exp (a * s))) *
          (ENNReal.ofReal (√|C| * Real.exp (δ * τ)) * M) := lintegral_mul_const _ hmeas
    _ ≤ ENNReal.ofReal (1 / a) * (ENNReal.ofReal (√|C| * Real.exp (δ * τ)) * M) :=
        mul_le_mul' hmass le_rfl
    _ = _ := by
        have hKc : ((√|C| * (1 / a)).toNNReal : ℝ≥0∞) =
            ENNReal.ofReal (√|C|) * ENNReal.ofReal (1 / a) := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          rfl
        rw [hKc, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        ring

end NavierStokes.Nonuniqueness.Exact
