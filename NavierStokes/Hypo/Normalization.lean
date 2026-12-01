/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Hypo.SmallOrder
import NavierStokes.Hypo.FourierMultiplier
import PDE.Analysis.Calculus.GaussianIntegral.Bounds
import PDE.Spaces.Sobolev.Fractional.WholeSpace.Gagliardo.GraphNorm
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Questions.NavierStokes

/-!
# The constant of the fractional Laplacian, and small order in the standard normalization

## Motivation

Question `unforced` (from Hou's second question), thought experiment `hypo` (the order of the
dissipation); the theorem on small order also answers the question `perturbation` (Hou's
first question). The operator `Dissipation.fractional s`, `0 < s < 1`, of
`NavierStokes/Hypo/FracLaplacian.lean` is the singular integral

`𝓛ₛu = ½ ∫ |z|^{-(3 + 2s)} (2u - u(· + z) - u(· - z)) dz`

on the smooth fields on `ℝ³` all of whose derivatives are square integrable, without a
normalizing constant. By which constant does it differ from the fractional Laplacian `(-Δ)^s`
in its standard normalization, how does that constant behave as `s → 0+`, and what does the
theorem on small order of `NavierStokes/Hypo/SmallOrder.lean` say for the coefficient of
`(-Δ)^s` itself?

## The idea

On the Fourier side the singular integral multiplies by a symbol that is homogeneous of degree
`2s` and invariant under rotations. So it is a constant `C(s)` times the symbol `(2π|ξ|)^{2s}`
of `(-Δ)^s`. To find the constant as `s → 0+`, the symbol is tested against the Gaussian
`e^{-π|ξ|²}`, which is its own Fourier transform. For every jump kernel with the Lévy condition
the average of the symbol against the Gaussian is the integral of the kernel against
`1 - e^{-π|z|²}`, with no oscillating factor. For a nonnegative kernel that integral is the
mass of the long jumps, up to an error bounded by the supremum of the kernel on the long jumps
and by its second moment on the short ones. For the
kernel `|z|^{-(3 + 2s)}` the mass of the long jumps is `2π/s`, the errors stay bounded, and the
Gaussian average of `|ξ|^{2s}` tends to one. So `s C(s) → 2π`: the symbol at unit frequency is
asymptotic to the mass of the long jumps. With this limit, the window for the coefficient in
the theorem on small order becomes a fixed interval around `κ` for the coefficient `μ` of
`(-Δ)^s`.

In the convention of Mathlib's Fourier transform (kernel `e^{-2πi x·ξ}`) the fractional
Laplacian `(-Δ)^s` is the Fourier multiplier with the symbol `(2π|ξ|)^{2s}`. The constants:

* `fracSymbol s` is the symbol of `𝓛ₛ` at unit frequency: half the kernel integral `gagJ 3 s e`
  of the PDE library at the unit vector `e = EuclideanSpace.single 0 1`. For `s > 0` every unit
  vector gives the same number (`fracSymbol_eq`), and
  `∫ |z|^{-(3 + 2s)} (1 - cos (2π z·ξ)) dz = fracSymbol s · |ξ|^{2s}`
  (`integral_fracKernel_eq_fracSymbol_mul`). It is half the constant
  `gagliardoFourierConstant 3 s` of the PDE library (`fracSymbol_eq_gagliardoFourierConstant`).
* `fracConstant s = fracSymbol s / (2π)^{2s}`. For `s > 0`,
  `∫ |z|^{-(3 + 2s)} (1 - cos (2π z·ξ)) dz = fracConstant s · (2π|ξ|)^{2s}`
  (`integral_fracKernel_eq_fracConstant_mul`), and in the convention `e^{i x·ξ}`,
  `∫ |z|^{-(3 + 2s)} (1 - cos (z·ξ)) dz = fracConstant s · |ξ|^{2s}`
  (`integral_fracKernel_mul_one_sub_cos_inner`). So `fracConstant s` is the constant `C_s` of
  `NavierStokes/Hypo/FracLaplacian.lean`. The identities are meant for `0 < s < 1`; for `s ≥ 1`
  and `ξ ≠ 0` both sides are zero by the convention of the Bochner integral.
* Both numbers are positive for `0 < s < 1` (`fracSymbol_pos`, `fracConstant_pos`). They are
  defined as integrals and are not evaluated in closed form.
* The quadratic form of `(μ / fracConstant s) 𝓛ₛ` is `μ` times the quadratic form of the
  multiplier `(2π|ξ|)^{2s}` (`Dissipation.div_fracConstant_mul_inner_fractional`).

The limit. The Gaussian `e^{-π|ξ|²}` is its own Fourier transform (`integral_cos_mul_gaussian`:
`∫ cos (2π v·w) e^{-π|v|²} dv = e^{-π|w|²}`, in every finite-dimensional real inner product
space). For a kernel `k` on `ℝ³` with integrable Lévy weight and the symbol
`m(ξ) = ∫ k(z) (1 - cos (2π z·ξ)) dz` (`levySymbol` of
`NavierStokes/Hypo/FourierMultiplier.lean`), `integral_levySymbol_mul_gaussian` exchanges the
two integrals (Fubini), and for `k ≥ 0` `integral_mul_one_sub_gaussian_mem_Icc` bounds the
result by the far mass and the near moment. Along a family of kernels whose far mass `Mᵢ`
dominates
(`FarMassDominates` of `NavierStokes/Hypo/SmallOrder.lean`),
`(∫ kᵢ(z) (1 - e^{-π|z|²}) dz) / Mᵢ → 1`
(`FarMassDominates.tendsto_integral_mul_one_sub_gaussian`). For the kernel `|z|^{-(3 + 2s)}`
the first statement is
`fracSymbol s · ∫ |ξ|^{2s} e^{-π|ξ|²} dξ = ∫ |z|^{-(3 + 2s)} (1 - e^{-π|z|²}) dz`
(`fracSymbol_mul_integral_gaussian`), and the second bounds this number between `2π/s - 1` and
`2π/s + 2π²/(1 - s)` (`fracSymbol_mul_integral_gaussian_mem_Icc`). The far mass of the kernel
dominates as `s → 0+` (`farMassDominates_fracKernel`), and `∫ |ξ|^{2s} e^{-π|ξ|²} dξ → 1` by
dominated convergence (`tendsto_integral_rpow_mul_gaussian`).

## Main results

* **definition** `NavierStokes.Hypo.fracConstant`: the constant
  `C(s) = fracSymbol s / (2π)^{2s}` of the fractional Laplacian in the standard normalization,
  with `NavierStokes.Hypo.fracSymbol` the symbol of `𝓛ₛ` at unit frequency. Both are positive
  for `0 < s < 1`. No closed form is proved.
* **general lemma** `NavierStokes.Hypo.Dissipation.fourier_fractional_eq_fracConstant_mul`: the
  fractional Laplacian as a Fourier multiplier, in the standard normalization. For every smooth
  field `A` all of whose derivatives are square integrable, every `0 < s < 1` and every component
  `j`: `𝓕((𝓛ₛA)ⱼ)(ξ) = C(s) (2π|ξ|)^{2s} 𝓕(Aⱼ)(ξ)` for almost every `ξ`, with `𝓕` the Fourier
  transform of Mathlib on `L²`. So on these fields `(μ/C(s)) 𝓛ₛ` is the Fourier multiplier
  `μ (2π|ξ|)^{2s}`, for every real `μ`.
* **all** `NavierStokes.Hypo.Flow.IsDissipative.fourier_source_fractional`: for every flow of
  the equation with the dissipation `(μ/C(s)) 𝓛ₛ`, `0 < s < 1`, the Fourier transform of the
  source is `-μ (2π|ξ|)^{2s}` times that of the velocity, at every time and for every
  component.
* **general lemma** `NavierStokes.Hypo.Dissipation.inner_fractional_eq_fracConstant_mul`: for every
  such field and `0 < s < 1`, `⟨A, 𝓛ₛA⟩ = C(s) ∑ⱼ ∫ (2π|ξ|)^{2s} |𝓕Aⱼ(ξ)|² dξ`. The quadratic form
  of `𝓛ₛ` is `C(s)` times the quadratic form of the multiplier `(2π|ξ|)^{2s}`.
* **general lemma** `NavierStokes.Hypo.integral_levySymbol_mul_gaussian`: for every kernel `k` on
  `ℝ³` with integrable Lévy weight and its symbol `m`:
  `∫ m(ξ) e^{-π|ξ|²} dξ = ∫ k(z) (1 - e^{-π|z|²}) dz`. The kernel need not be nonnegative.
* **general lemma** `NavierStokes.Hypo.integral_mul_one_sub_gaussian_mem_Icc`: for every such kernel
  `k ≥ 0` with far mass `M`, near moment `n` and `k ≤ b` almost everywhere on `|z| ≥ 1`:
  `M - b ≤ ∫ k(z) (1 - e^{-π|z|²}) dz ≤ M + π n`.
* **family** `NavierStokes.Hypo.tendsto_mul_fracConstant`: the constant of the fractional
  Laplacian as the exponent tends to zero: `s · C(s) → 2π` as `s → 0+`. It comes from
  `NavierStokes.Hypo.tendsto_mul_fracSymbol`: `s · fracSymbol s → 2π`. A family: the kernels
  `|z|^{-(3 + 2s)}` on `ℝ³`, as `s → 0+`.
* **general lemma** `NavierStokes.Hypo.eventually_sqrt_wordEnergy_fractional_normalized_le`:
  `μ (-Δ)^s` tends to `μ` times the identity as the exponent tends to zero. For every path `A` of
  smooth fields over a compact space whose jets are continuous in `L²`, every order `m` of
  derivatives, every real `μ` and every `η > 0`: for all sufficiently small `s > 0`,
  `√E_m((μ/C(s)) 𝓛ₛA(t) - μ A(t)) ≤ η` at every `t`. Convergence in the word energies along
  compact families, not in an operator norm.
* **all** `NavierStokes.Hypo.exists_gradient_gt_of_small_order_normalized`: small order in the
  standard normalization. For every datum `A` with a finite Euler lifespan `T*`, `0 ≤ κ` with
  `κ T* < 1` and every `G` there are a time `0 < S < T_κ = dampedTime κ T*`, a point `x` and
  `s₀, γ₁, ε₀ > 0`, `s₀ ≤ 1/2`, such that for every `0 < s ≤ s₀` and every `μ ≥ 0` with
  `|μ - κ| ≤ γ₁`, every solution on `[0, S]` of
  `∂ₜv + (v · ∇)v + ∇p = -(μ / fracConstant s) 𝓛ₛv` from a datum within `ε₀` of `A` in `H³` has
  `‖∇v(S, x)‖ > G`. This is the equation with the dissipation `μ (-Δ)^s`, with `(-Δ)^s` given
  on the smooth fields by its symbol. The window for `μ` is a fixed interval around `κ`, the
  same for all `0 < s ≤ s₀`. The existence of the solution is not asserted, and `s₀` depends on
  `G`: this is not a blowup theorem.
* **family** `NavierStokes.Hypo.initialDatum_gradient_gt_of_small_order_normalized`: the case
  of the datum of level 6, `0 ≤ κ < 1`. One reference datum, with the family of the data near
  it.

## Relations

Used here: `NavierStokes.Hypo.Dissipation.fourier_fractional` and
`NavierStokes.Hypo.levySymbol` (`NavierStokes/Hypo/FourierMultiplier.lean`);
`NavierStokes.Hypo.integral_fracKernel_mul_one_sub_cos`, `NavierStokes.Hypo.gagJ_div_two_pos`
and `NavierStokes.Hypo.Dissipation.inner_fractional_eq_integral`
(`NavierStokes/Hypo/FourierSymbol.lean`); `NavierStokes.Hypo.exists_gradient_gt_of_small_order`,
`NavierStokes.Hypo.eventually_sqrt_wordEnergy_levy_le`, `NavierStokes.Hypo.FarMassDominates`,
`NavierStokes.Hypo.farMassDominates_fracKernel`, `NavierStokes.Hypo.farMass_fracKernel` and
`NavierStokes.Hypo.nearMoment_fracKernel` (`NavierStokes/Hypo/SmallOrder.lean`); the kernel
integral `SobolevSpace.Fractional.GagliardoKernel.gagJ` and
`PDE.Analysis.GaussianIntegral.integrable_polynomial_gaussian` of the PDE library; the Fourier
transform of the Gaussian of Mathlib (`GaussianFourier.integral_cexp_neg_mul_sq_norm_add`).

The links are proofs:

* `NavierStokes.Hypo.Dissipation.fourier_fractional_eq_fracConstant_mul` is
  `NavierStokes.Hypo.Dissipation.fourier_fractional` with the constant `fracConstant s`, and
  `NavierStokes.Hypo.Flow.IsDissipative.fourier_source_fractional` is its corollary for a flow.
  `NavierStokes.Hypo.Dissipation.inner_fractional_eq_fracConstant_mul` is
  `NavierStokes.Hypo.Dissipation.inner_fractional_eq_integral` with that constant.
* `NavierStokes.Hypo.tendsto_mul_fracConstant` is a corollary of
  `NavierStokes.Hypo.tendsto_mul_fracSymbol`, which follows from
  `NavierStokes.Hypo.integral_levySymbol_mul_gaussian` and
  `NavierStokes.Hypo.integral_mul_one_sub_gaussian_mem_Icc` for the family of the fractional
  kernels.
* `NavierStokes.Hypo.eventually_sqrt_wordEnergy_fractional_normalized_le` is
  `NavierStokes.Hypo.eventually_sqrt_wordEnergy_levy_le` with
  `NavierStokes.Hypo.tendsto_mul_fracConstant`.
* `NavierStokes.Hypo.exists_gradient_gt_of_small_order_normalized` is a corollary of
  `NavierStokes.Hypo.exists_gradient_gt_of_small_order` and of
  `NavierStokes.Hypo.tendsto_mul_fracConstant`; the Fourier identity is not used in its proof.
  `NavierStokes.Hypo.initialDatum_gradient_gt_of_small_order_normalized` is its corollary for
  the datum of level 6.

`NavierStokes.Hypo.tendsto_mul_fracConstant` is the limit of Section 4 of Di Nezza, Palatucci
and Valdinoci for `n = 3` (see the references). No module of the folder imports this one.

## What stays open

* The existence of a solution of an equation with a dissipation of positive order and a
  positive coefficient, on any interval, is not proved here, and neither is a blowup of such a
  solution. The theorem on small order takes the solution on `[0, S]` as a hypothesis; all its
  thresholds depend on `G`. In this library a flow in its scope is constructed only for
  `μ = 0`.
* A closed form of the constant is not proved. On paper
  `fracConstant s = π^{3/2} |Γ(-s)| / (4^s Γ(3/2 + s))`; it follows from
  `fracSymbol_mul_integral_gaussian` when the two radial integrals are evaluated by the Gamma
  function. That is not done here.
* No rate is proved for the limit. On paper `s · fracConstant s = 2π + O(s)`. Here the
  convergence is proved, and for `0 < s < 1` the bound
  `2π/s - 1 ≤ fracSymbol s · ∫ |ξ|^{2s} e^{-π|ξ|²} dξ ≤ 2π/s + 2π²/(1 - s)`
  (`fracSymbol_mul_integral_gaussian_mem_Icc`); no rate is proved for the Gaussian integral on
  the left.
* No operator `(-Δ)^s` on a domain is defined. The statements are about the symbol
  `(2π|ξ|)^{2s}`: the identity `𝓕(𝓛ₛA)ⱼ = fracConstant s · (2π|ξ|)^{2s} 𝓕Aⱼ` is proved on the
  smooth fields, and no extension of `𝓛ₛ` to the domain of the multiplier is constructed.
* No pointwise limit is proved for the symbols of a family of kernels whose far mass
  dominates. For such a family only the average of the symbol against the Gaussian is
  computed. The symbol of the kernel `|z|^{-(3 + 2s)}` is homogeneous, so this average
  determines it.

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. 136 (2012), 521–573, Section 4 (Proposition 4.1 and Corollary 4.2):
  `s ∫ (1 - cos ζ₁) |ζ|^{-(n + 2s)} dζ → ω_{n-1}/2` as `s → 0+`, with `ω_{n-1}` the measure of the
  unit sphere of `ℝⁿ`; their constant `C(n, s)` is the reciprocal of the integral. For `n = 3`,
  `ω₂ = 4π` and the integral is `fracConstant s`: this is `tendsto_mul_fracConstant`.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace EulerLpTranslation EulerOrdinarySobolev Metric
  SobolevSpace.Fractional.GagliardoKernel
open Euler (dampedTime)
open scoped Topology Real FourierTransform

namespace NavierStokes.Hypo

/-! ### The symbol at unit frequency and the constant -/

/-- The symbol at unit frequency of the singular integral of the kernel `|z|^{-(3 + 2s)}` on
`ℝ³`: half the kernel integral `gagJ 3 s e` of the PDE library at the unit vector
`e = EuclideanSpace.single 0 1`. For `s > 0` every unit vector gives the same number
(`fracSymbol_eq`), and `∫ |z|^{-(3 + 2s)} (1 - cos (2π z·ξ)) dz = fracSymbol s · |ξ|^{2s}`
(`integral_fracKernel_eq_fracSymbol_mul`). It is positive for `0 < s < 1` (`fracSymbol_pos`).
The definition is meant for `0 < s < 1`: for other `s` the integral diverges on paper, and the
value in Lean is then zero by the convention of the Bochner integral. -/
def fracSymbol (s : ℝ) : ℝ := gagJ 3 s (EuclideanSpace.single 0 1) / 2

/-- The constant of the fractional Laplacian in the standard normalization:
`fracConstant s = fracSymbol s / (2π)^{2s}`. For `s > 0` the symbol of the singular integral `𝓛ₛ`
of the kernel `|z|^{-(3 + 2s)}` is `fracConstant s · (2π|ξ|)^{2s}`
(`integral_fracKernel_eq_fracConstant_mul`), where `(2π|ξ|)^{2s}` is the symbol of `(-Δ)^s` in
the convention of Mathlib's Fourier transform. It is positive for `0 < s < 1`
(`fracConstant_pos`), and `s · fracConstant s → 2π` as `s → 0+` (`tendsto_mul_fracConstant`). On
the smooth fields `𝓛ₛ` is `fracConstant s` times the Fourier multiplier `(2π|ξ|)^{2s}`, for
`0 < s < 1` (`Dissipation.fourier_fractional_eq_fracConstant_mul`). On paper
`fracConstant s = π^{3/2} |Γ(-s)| / (4^s Γ(3/2 + s))`; that value is not formalized. The
definition is meant for `0 < s < 1`, as `fracSymbol`. -/
def fracConstant (s : ℝ) : ℝ := fracSymbol s / (2 * π) ^ (2 * s)

/-- For `s > 0` the symbol at unit frequency is half the kernel integral `gagJ 3 s e` of the
PDE library at every unit vector `e` of `ℝ³`. -/
theorem fracSymbol_eq {s : ℝ} (hs : 0 < s) {e : ℝ^3} (he : ‖e‖ = 1) :
    fracSymbol s = gagJ 3 s e / 2 := by
  rw [fracSymbol, gagJ_eq_mul_rpow hs he]
  simp

/-- The symbol at unit frequency is positive for `0 < s < 1`. -/
theorem fracSymbol_pos {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : 0 < fracSymbol s :=
  gagJ_div_two_pos hs hs1 (by simp)

/-- The symbol at unit frequency is half the constant `gagliardoFourierConstant 3 s` of the PDE
library, for every real `s`. -/
theorem fracSymbol_eq_gagliardoFourierConstant (s : ℝ) :
    fracSymbol s = SobolevSpace.Fractional.gagliardoFourierConstant 3 s (by norm_num) / 2 :=
  rfl

/-- `fracConstant s · (2π)^{2s} = fracSymbol s`, for every real `s`. -/
theorem fracConstant_mul_rpow (s : ℝ) : fracConstant s * (2 * π) ^ (2 * s) = fracSymbol s :=
  div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- The constant of the fractional Laplacian is positive for `0 < s < 1`. -/
theorem fracConstant_pos {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : 0 < fracConstant s :=
  div_pos (fracSymbol_pos hs hs1) (Real.rpow_pos_of_pos (by positivity) _)

/-- The symbol of the fractional kernel: for `s > 0` and every frequency `ξ` of `ℝ³`,
`∫ |z|^{-(3 + 2s)} (1 - cos (2π z·ξ)) dz = fracSymbol s · |ξ|^{2s}`. This is
`integral_fracKernel_mul_one_sub_cos` at the unit vector of the definition. For `s ≥ 1` and
`ξ ≠ 0` the integrand is not integrable on paper, and then both sides are zero by the convention
of the Bochner integral. -/
theorem integral_fracKernel_eq_fracSymbol_mul {s : ℝ} (hs : 0 < s) (ξ : ℝ^3) :
    ∫ z, fracKernel s z * (1 - Real.cos (2 * π * ⟪z, ξ⟫_ℝ)) = fracSymbol s * ‖ξ‖ ^ (2 * s) :=
  integral_fracKernel_mul_one_sub_cos hs (by simp) ξ

/-- **The symbol of the fractional kernel in the standard normalization.** For `s > 0` and
every frequency `ξ` of `ℝ³`:
`∫ |z|^{-(3 + 2s)} (1 - cos (2π z·ξ)) dz = fracConstant s · (2π|ξ|)^{2s}`. For `0 < s < 1` the left
side is the factor by which the singular integral of the kernel `|z|^{-(3 + 2s)}` multiplies the
plane wave `e^{2πi x·ξ}` on paper, and `(2π|ξ|)^{2s}` is the factor of `(-Δ)^s`. -/
theorem integral_fracKernel_eq_fracConstant_mul {s : ℝ} (hs : 0 < s) (ξ : ℝ^3) :
    ∫ z, fracKernel s z * (1 - Real.cos (2 * π * ⟪z, ξ⟫_ℝ)) =
      fracConstant s * (2 * π * ‖ξ‖) ^ (2 * s) := by
  rw [integral_fracKernel_eq_fracSymbol_mul hs, Real.mul_rpow (by positivity) (norm_nonneg ξ),
    ← mul_assoc, fracConstant_mul_rpow]

/-- The symbol of the fractional kernel for the plane wave `e^{i x·ξ}`: for `s > 0` and every
`ξ` of `ℝ³`, `∫ |z|^{-(3 + 2s)} (1 - cos (z·ξ)) dz = fracConstant s · |ξ|^{2s}`. At a unit vector
`ξ` the left side is the constant `C_s` of the module docstring of
`NavierStokes/Hypo/FracLaplacian.lean`. The reading as the factor of a plane wave is for
`0 < s < 1`; for `s ≥ 1` and `ξ ≠ 0` the integrand is not integrable on paper, and then both
sides are zero by the convention of the Bochner integral. -/
theorem integral_fracKernel_mul_one_sub_cos_inner {s : ℝ} (hs : 0 < s) (ξ : ℝ^3) :
    ∫ z, fracKernel s z * (1 - Real.cos ⟪z, ξ⟫_ℝ) = fracConstant s * ‖ξ‖ ^ (2 * s) := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have h := integral_fracKernel_eq_fracConstant_mul hs ((2 * π)⁻¹ • ξ)
  simp only [real_inner_smul_right, norm_smul, norm_inv,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π), mul_inv_cancel_left₀ hπ] at h
  exact h

/-! ### The operator in the standard normalization -/

/-- **The fractional Laplacian as a Fourier multiplier, in the standard normalization.** For
`0 < s < 1`, a smooth field `A` on `ℝ³` all of whose derivatives are square integrable and every
component `j`: `𝓕(𝓛ₛA)ⱼ(ξ) = fracConstant s · (2π|ξ|)^{2s} 𝓕Aⱼ(ξ)` for almost every `ξ`. Here
`𝓛ₛ` is `Dissipation.fractional s`, `𝓕` the Fourier transform of Mathlib on `L²`, and
`(2π|ξ|)^{2s}` the symbol of `(-Δ)^s` in that convention. It is `Dissipation.fourier_fractional`
with the constant `fracConstant s`. So on these fields `(μ / fracConstant s) 𝓛ₛ` is the Fourier
multiplier with the symbol `μ (2π|ξ|)^{2s}`, for every real `μ`.

Why it matters: on the smooth fields the operator of this folder is `C(s) (-Δ)^s`, with
`(-Δ)^s` given by its symbol. So the theorems about `Dissipation.fractional s` are theorems
about the hypodissipative equations in their standard form. No operator `(-Δ)^s` on a domain
is defined.
Proof idea: `Dissipation.fourier_fractional` gives the symbol `(J/2) |ξ|^{2s}` with
`J = gagJ 3 s e` at a unit vector `e`. This number and `fracConstant s · (2π|ξ|)^{2s}` are both
the integral `∫ |z|^{-(3 + 2s)} (1 - cos (2π z·ξ)) dz` (`integral_fracKernel_mul_one_sub_cos`,
`integral_fracKernel_eq_fracConstant_mul`). -/
@[answers unforced : lemma]
theorem Dissipation.fourier_fractional_eq_fracConstant_mul {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (A : SmoothL2Field ℝ^3) (j : Fin 3) :
    (𝓕 (componentLp j ((Dissipation.fractional s hs hs1).op A).toLp) : L2Space ℂ) =ᵐ[volume]
      fun ξ ↦ ((fracConstant s * (2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) *
        (𝓕 (componentLp j A.toLp) : L2Space ℂ) ξ := by
  refine (Dissipation.fourier_fractional hs hs1 (e := EuclideanSpace.single 0 1) (by simp)
    A j).trans (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [← integral_fracKernel_eq_fracConstant_mul hs ξ,
    integral_fracKernel_mul_one_sub_cos hs (e := EuclideanSpace.single 0 1) (by simp) ξ]

/-- **The dissipative term of a flow on the Fourier side.** Let `V` be a flow that solves the
equation with the dissipation `(μ / fracConstant s) 𝓛ₛ`, `0 < s < 1`, `𝓛ₛ` the singular integral of
the kernel `|z|^{-(3 + 2s)}` (`Dissipation.fractional s`). Then at every time `t` and for every
component `j` the Fourier transform of its source is `-μ (2π|ξ|)^{2s}` times the Fourier transform
of its velocity, almost everywhere: the source is `-μ (-Δ)^s v`, with `(-Δ)^s` given by its
symbol in the convention of Mathlib's Fourier transform.

Why it matters: it shows that `μ` is the coefficient of `(-Δ)^s` in the equation of the flow,
so the theorem on small order in the standard normalization is about the equation with the
dissipation `μ (-Δ)^s`.
Proof idea: the source of the flow is `-(μ / fracConstant s) 𝓛ₛv`. Apply
`Dissipation.fourier_fractional_eq_fracConstant_mul` to the velocity at the time `t`; the
constant cancels. -/
theorem Flow.IsDissipative.fourier_source_fractional {T : ℝ} {hT : 0 ≤ T} {V : Flow T hT}
    {s : ℝ} {hs : 0 < s} {hs1 : s < 1} {μ : ℝ}
    (hV : V.IsDissipative (Dissipation.fractional s hs hs1) (μ / fracConstant s))
    (t : Icc (0 : ℝ) T) (j : Fin 3) :
    (𝓕 (componentLp j (V.source t).toLp) : L2Space ℂ) =ᵐ[volume]
      fun ξ ↦ ((-(μ * (2 * π * ‖ξ‖) ^ (2 * s)) : ℝ) : ℂ) *
        (𝓕 (componentLp j (V.velocity t).toLp) : L2Space ℂ) ξ := by
  have hC : fracConstant s ≠ 0 := (fracConstant_pos hs hs1).ne'
  set w : L2Space ℂ :=
    componentLp j ((Dissipation.fractional s hs hs1).op (V.velocity t)).toLp with hw
  have hF : (𝓕 (componentLp j (V.source t).toLp) : L2Space ℂ) =
      (-(μ / fracConstant s)) • (𝓕 w : L2Space ℂ) := by
    rw [hV t, scaleField_toLp, map_smul]
    exact map_real_smul (Lp.fourierTransformₗᵢ ℝ^3 ℂ) (Lp.fourierTransformₗᵢ ℝ^3 ℂ).continuous _ _
  rw [hF]
  filter_upwards [Lp.coeFn_smul (-(μ / fracConstant s)) (𝓕 w : L2Space ℂ),
    Dissipation.fourier_fractional_eq_fracConstant_mul hs hs1 (V.velocity t) j] with ξ h1 h2
  rw [h1, Pi.smul_apply, h2, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  field_simp

/-! ### The quadratic form in the standard normalization -/

/-- **The quadratic form of the fractional Laplacian in the standard normalization.** For
`0 < s < 1` and a smooth field `A` on `ℝ³` all of whose derivatives are square integrable:

`⟨A, 𝓛ₛA⟩ = fracConstant s · ∑ⱼ ∫ (2π|ξ|)^{2s} |𝓕Aⱼ(ξ)|² dξ`.

Here `𝓛ₛ` is `Dissipation.fractional s`, the singular integral of the kernel `|z|^{-(3 + 2s)}`
without a normalizing constant, `Aⱼ = componentLp j A.toLp` is the `j`-th component as a complex
function in `L²`, `𝓕` is the Fourier transform of Mathlib on `L²`, and `(2π|ξ|)^{2s}` is the symbol
of `(-Δ)^s` in that convention. It is `Dissipation.inner_fractional_eq_integral` with the
constant `fracConstant s`; it computes the quadratic form (the operator is
`Dissipation.fourier_fractional_eq_fracConstant_mul`). Each integrand is `(2π)^{2s}` times the
integrand of that theorem, which is integrable (`integrable_fourier_componentLp`).

Why it matters: the sum on the right is the quadratic form of the multiplier `(2π|ξ|)^{2s}`, so
the pairing `⟨A, 𝓛ₛA⟩` is `fracConstant s` times the quadratic form of `(-Δ)^s` given by its
symbol.
Proof idea: `Dissipation.inner_fractional_eq_integral`, with
`(2π|ξ|)^{2s} = (2π)^{2s} |ξ|^{2s}` under each integral. -/
theorem Dissipation.inner_fractional_eq_fracConstant_mul {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (A : SmoothL2Field ℝ^3) :
    ⟪A.toLp, ((Dissipation.fractional s hs hs1).op A).toLp⟫_ℝ = fracConstant s *
      ∑ j, ∫ ξ, (2 * π * ‖ξ‖) ^ (2 * s) * ‖(𝓕 (componentLp j A.toLp) : L2Space ℂ) ξ‖ ^ 2 := by
  have h (j : Fin 3) :
      ∫ ξ, (2 * π * ‖ξ‖) ^ (2 * s) * ‖(𝓕 (componentLp j A.toLp) : L2Space ℂ) ξ‖ ^ 2 =
        (2 * π) ^ (2 * s) *
          ∫ ξ, ‖ξ‖ ^ (2 * s) * ‖(𝓕 (componentLp j A.toLp) : L2Space ℂ) ξ‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Real.mul_rpow (by positivity) (norm_nonneg ξ), mul_assoc]
  rw [Dissipation.inner_fractional_eq_integral hs hs1 (e := EuclideanSpace.single 0 1)
    (by simp) A]
  simp only [h, ← Finset.mul_sum]
  rw [← mul_assoc, fracConstant_mul_rpow, fracSymbol]

/-- The quadratic form of `(μ / fracConstant s) 𝓛ₛ` is `μ` times the quadratic form of the
multiplier `(2π|ξ|)^{2s}`: for `0 < s < 1`, every real `μ` and a smooth field `A` on `ℝ³` all of
whose derivatives are square integrable,
`(μ / fracConstant s) ⟨A, 𝓛ₛA⟩ = μ ∑ⱼ ∫ (2π|ξ|)^{2s} |𝓕Aⱼ(ξ)|² dξ`, with the notation of
`Dissipation.inner_fractional_eq_fracConstant_mul`. -/
theorem Dissipation.div_fracConstant_mul_inner_fractional {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (μ : ℝ) (A : SmoothL2Field ℝ^3) :
    μ / fracConstant s * ⟪A.toLp, ((Dissipation.fractional s hs hs1).op A).toLp⟫_ℝ = μ *
      ∑ j, ∫ ξ, (2 * π * ‖ξ‖) ^ (2 * s) * ‖(𝓕 (componentLp j A.toLp) : L2Space ℂ) ξ‖ ^ 2 := by
  rw [Dissipation.inner_fractional_eq_fracConstant_mul hs hs1 A, ← mul_assoc,
    div_mul_cancel₀ _ (fracConstant_pos hs hs1).ne']

/-! ### The Gaussian `e^{-π|v|²}` and its Fourier transform, in real form -/

section Gaussian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Gaussian `e^{-π|v|²}` is its own Fourier transform, in real form: in a finite-dimensional
real inner product space, `∫ cos (2π v·w) e^{-π|v|²} dv = e^{-π|w|²}` for every `w`. It is the real
part of `GaussianFourier.integral_cexp_neg_mul_sq_norm_add` of Mathlib. -/
theorem integral_cos_mul_gaussian (w : V) :
    ∫ v : V, Real.cos (2 * π * ⟪w, v⟫_ℝ) * Real.exp (-π * ‖v‖ ^ 2) = Real.exp (-π * ‖w‖ ^ 2) := by
  have hb : 0 < (π : ℂ).re := by simpa using Real.pi_pos
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hv (v : V) :
      (Complex.exp (-(π : ℂ) * (‖v‖ : ℂ) ^ 2 + 2 * π * Complex.I * (⟪w, v⟫_ℝ : ℂ))).re =
        Real.cos (2 * π * ⟪w, v⟫_ℝ) * Real.exp (-π * ‖v‖ ^ 2) := by
    have h : -(π : ℂ) * (‖v‖ : ℂ) ^ 2 + 2 * π * Complex.I * (⟪w, v⟫_ℝ : ℂ) =
        ((-π * ‖v‖ ^ 2 : ℝ) : ℂ) + ((2 * π * ⟪w, v⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, mul_comm]
  have he : (2 * π * Complex.I) ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * π) = ((-π * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    have hI : (2 * (π : ℂ) * Complex.I) ^ 2 = -(4 * π ^ 2) := by
      rw [mul_pow, Complex.I_sq]
      ring
    rw [hI]
    push_cast
    field_simp
  have h := congrArg Complex.re
    (GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb (2 * π * Complex.I) w)
  rw [div_self hπ, Complex.one_cpow, one_mul, he, Complex.exp_ofReal_re] at h
  rw [← h]
  exact (integral_congr_ae (Eventually.of_forall fun v ↦ (hv v).symm)).trans
    (Complex.reCLM.integral_comp_comm
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb (2 * π * Complex.I) w))

/-- The Gaussian `e^{-π|v|²}` has integral one, in a finite-dimensional real inner product
space. -/
private theorem integral_exp_neg_pi_sq : ∫ v : V, Real.exp (-π * ‖v‖ ^ 2) = 1 := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm Real.pi_pos, div_self Real.pi_ne_zero,
    Real.one_rpow]

/-- The Gaussian `e^{-π|v|²}` is integrable, in a finite-dimensional real inner product
space. -/
private theorem integrable_exp_neg_pi_sq : Integrable fun v : V ↦ Real.exp (-π * ‖v‖ ^ 2) :=
  integrable_of_integral_eq_one integral_exp_neg_pi_sq

/-- In a finite-dimensional real inner product space, `v ↦ cos (2π v·w) e^{-π|v|²}` is
integrable, for every `w`. -/
private theorem integrable_cos_mul_gaussian (w : V) :
    Integrable fun v : V ↦ Real.cos (2 * π * ⟪w, v⟫_ℝ) * Real.exp (-π * ‖v‖ ^ 2) :=
  .of_integral_ne_zero (by rw [integral_cos_mul_gaussian]; exact (Real.exp_pos _).ne')

/-- In a finite-dimensional real inner product space, `v ↦ (1 - cos (2π v·w)) e^{-π|v|²}` is
integrable, for every `w`. -/
theorem integrable_one_sub_cos_mul_gaussian (w : V) :
    Integrable fun v : V ↦ (1 - Real.cos (2 * π * ⟪w, v⟫_ℝ)) * Real.exp (-π * ‖v‖ ^ 2) :=
  (integrable_exp_neg_pi_sq.sub (integrable_cos_mul_gaussian w)).congr
    (Eventually.of_forall fun v ↦ by simp only [Pi.sub_apply]; ring)

/-- In a finite-dimensional real inner product space,
`∫ (1 - cos (2π v·w)) e^{-π|v|²} dv = 1 - e^{-π|w|²}` for every `w`. -/
theorem integral_one_sub_cos_mul_gaussian (w : V) :
    ∫ v : V, (1 - Real.cos (2 * π * ⟪w, v⟫_ℝ)) * Real.exp (-π * ‖v‖ ^ 2) =
      1 - Real.exp (-π * ‖w‖ ^ 2) :=
  calc ∫ v : V, (1 - Real.cos (2 * π * ⟪w, v⟫_ℝ)) * Real.exp (-π * ‖v‖ ^ 2)
      = ∫ v : V, (Real.exp (-π * ‖v‖ ^ 2) -
          Real.cos (2 * π * ⟪w, v⟫_ℝ) * Real.exp (-π * ‖v‖ ^ 2)) :=
        integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
    _ = 1 - Real.exp (-π * ‖w‖ ^ 2) := by
        rw [integral_sub integrable_exp_neg_pi_sq (integrable_cos_mul_gaussian w),
          integral_exp_neg_pi_sq, integral_cos_mul_gaussian]

end Gaussian

/-! ### A kernel against one minus the Gaussian -/

/-- `e^{-π r²} ≤ 1` for every real `r`. -/
private theorem exp_neg_pi_sq_le_one (r : ℝ) : Real.exp (-π * r ^ 2) ≤ 1 := by
  have h := mul_nonneg Real.pi_pos.le (sq_nonneg r)
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- `1 - e^{-π r²} ≤ π min(1, r²)` for every real `r`. -/
private theorem one_sub_exp_neg_pi_sq_le (r : ℝ) :
    1 - Real.exp (-π * r ^ 2) ≤ π * min 1 (r ^ 2) := by
  have h1 := Real.one_sub_le_exp_neg (π * r ^ 2)
  rw [← neg_mul] at h1
  have h2 := (Real.exp_pos (-π * r ^ 2)).le
  have h3 := Real.pi_gt_three
  rcases le_total 1 (r ^ 2) with hr | hr
  · rw [min_eq_left hr]
    linarith
  · rw [min_eq_right hr]
    linarith

/-- For a kernel `k` on `ℝ³` with integrable Lévy weight, `z ↦ k(z) (1 - e^{-π|z|²})` is
integrable: its absolute value is at most `π` times that of the weight. -/
theorem integrable_mul_one_sub_gaussian {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k)) :
    Integrable fun z ↦ k z * (1 - Real.exp (-π * ‖z‖ ^ 2)) := by
  have hc : Continuous fun z : ℝ^3 ↦ 1 - Real.exp (-π * ‖z‖ ^ 2) := by fun_prop
  refine (hk.norm.const_mul π).mono'
    ((aestronglyMeasurable_of_levyWeight hk).mul hc.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (exp_neg_pi_sq_le_one ‖z‖)), levyWeight,
    norm_mul,
    Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg ‖z‖))]
  calc ‖k z‖ * (1 - Real.exp (-π * ‖z‖ ^ 2)) ≤ ‖k z‖ * (π * min 1 (‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (one_sub_exp_neg_pi_sq_le ‖z‖) (norm_nonneg _)
    _ = π * (‖k z‖ * min 1 (‖z‖ ^ 2)) := by ring

/-- **A kernel against one minus the Gaussian, by the far mass and the near moment.** For a
kernel `k ≥ 0` on `ℝ³` with integrable Lévy weight, far mass `m` (`farMass`), near moment `n`
(`nearMoment`) and `k ≤ b` at almost every jump of length at least one:
`m - b ≤ ∫ k(z) (1 - e^{-π|z|²}) dz ≤ m + π n`.

Why it matters: divided by the far mass, the two bounds tend to one along a family of kernels
whose far mass dominates. With `integral_levySymbol_mul_gaussian` this gives the Gaussian
average of the symbol of such a family.
Proof idea: split the integral at `|z| = 1`. On the short jumps
`0 ≤ 1 - e^{-π|z|²} ≤ π |z|²`. On the long jumps the integral is the far mass minus
`∫ k(z) e^{-π|z|²} dz`, where `k ≤ b` and the Gaussian has integral one. -/
theorem integral_mul_one_sub_gaussian_mem_Icc {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k))
    (hk0 : ∀ z, 0 ≤ k z) {b : ℝ} (hb : ∀ᵐ z, 1 ≤ ‖z‖ → k z ≤ b) :
    ∫ z, k z * (1 - Real.exp (-π * ‖z‖ ^ 2)) ∈
      Icc (farMass k - b) (farMass k + π * nearMoment k) := by
  have hint := integrable_mul_one_sub_gaussian hk
  have hg : Integrable fun v : ℝ^3 ↦ Real.exp (-π * ‖v‖ ^ 2) := integrable_exp_neg_pi_sq
  have hfar := integrableOn_compl_ball_of_levyWeight hk
  have hb0 : 0 ≤ b := by
    obtain ⟨y, hy⟩ := (ae_farKernel_le hk0 hb).exists
    exact (farKernel_nonneg hk0 y).trans hy
  -- the short jumps: between zero and `π` times the near moment
  have hn0 : 0 ≤ ∫ z in ball (0 : ℝ^3) 1, k z * (1 - Real.exp (-π * ‖z‖ ^ 2)) :=
    setIntegral_nonneg measurableSet_ball fun z _ ↦
      mul_nonneg (hk0 z) (sub_nonneg.mpr (exp_neg_pi_sq_le_one ‖z‖))
  have hn1 : ∫ z in ball (0 : ℝ^3) 1, k z * (1 - Real.exp (-π * ‖z‖ ^ 2)) ≤
      π * nearMoment k := by
    rw [nearMoment, ← integral_const_mul]
    refine setIntegral_mono_on hint.integrableOn
      ((integrableOn_ball_of_levyWeight hk).const_mul π) measurableSet_ball fun z _ ↦ ?_
    have h := Real.one_sub_le_exp_neg (π * ‖z‖ ^ 2)
    rw [← neg_mul] at h
    calc k z * (1 - Real.exp (-π * ‖z‖ ^ 2)) ≤ k z * (π * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (hk0 z)
      _ = π * (k z * ‖z‖ ^ 2) := by ring
  -- the long jumps: between the far mass minus `b` and the far mass
  have hf1 : ∫ z in (ball (0 : ℝ^3) 1)ᶜ, k z * (1 - Real.exp (-π * ‖z‖ ^ 2)) ≤ farMass k :=
    setIntegral_mono_on hint.integrableOn hfar measurableSet_ball.compl fun z _ ↦
      mul_le_of_le_one_right (hk0 z) (sub_le_self _ (Real.exp_pos _).le)
  have hf0 : farMass k - b ≤
      ∫ z in (ball (0 : ℝ^3) 1)ᶜ, k z * (1 - Real.exp (-π * ‖z‖ ^ 2)) := by
    have h2 : ∫ z in (ball (0 : ℝ^3) 1)ᶜ, (k z - b * Real.exp (-π * ‖z‖ ^ 2)) =
        farMass k - b * ∫ z in (ball (0 : ℝ^3) 1)ᶜ, Real.exp (-π * ‖z‖ ^ 2) := by
      rw [integral_sub hfar (hg.integrableOn.const_mul b), integral_const_mul, farMass]
    have h3 : ∫ z in (ball (0 : ℝ^3) 1)ᶜ, Real.exp (-π * ‖z‖ ^ 2) ≤ 1 :=
      (setIntegral_le_integral hg (Eventually.of_forall fun z ↦
        (Real.exp_pos _).le)).trans_eq integral_exp_neg_pi_sq
    have h4 : ∫ z in (ball (0 : ℝ^3) 1)ᶜ, (k z - b * Real.exp (-π * ‖z‖ ^ 2)) ≤
        ∫ z in (ball (0 : ℝ^3) 1)ᶜ, k z * (1 - Real.exp (-π * ‖z‖ ^ 2)) := by
      refine setIntegral_mono_on_ae (hfar.sub (hg.integrableOn.const_mul b)) hint.integrableOn
        measurableSet_ball.compl ?_
      filter_upwards [hb] with z hz hmem
      have hz1 : 1 ≤ ‖z‖ := by simpa using hmem
      have h := mul_le_mul_of_nonneg_right (hz hz1) (Real.exp_pos (-π * ‖z‖ ^ 2)).le
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 hb0
    linarith
  rw [← integral_add_compl (measurableSet_ball (x := (0 : ℝ^3)) (ε := 1)) hint]
  exact ⟨by linarith, by linarith⟩

/-- **The mass of the long jumps against one minus the Gaussian.** Along a family of kernels
`kᵢ` on `ℝ³` whose far mass `mᵢ` dominates (`FarMassDominates`):
`(∫ kᵢ(z) (1 - e^{-π|z|²}) dz) / mᵢ → 1` along the filter. It is the two-sided bound of
`integral_mul_one_sub_gaussian_mem_Icc` divided by the far mass. -/
theorem FarMassDominates.tendsto_integral_mul_one_sub_gaussian {ι : Type*} {l : Filter ι}
    {k : ι → ℝ^3 → ℝ} (h : FarMassDominates l k) :
    Tendsto (fun i ↦ (∫ z, k i z * (1 - Real.exp (-π * ‖z‖ ^ 2))) / farMass (k i)) l
      (𝓝 1) := by
  obtain ⟨hk, hk0, hM, ⟨b, hb, hbM⟩, hnM⟩ := h
  have hlo : Tendsto (fun i ↦ 1 - b i / farMass (k i)) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hbM
  have hhi : Tendsto (fun i ↦ 1 + π * (nearMoment (k i) / farMass (k i))) l (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hnM.const_mul π)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hk, hk0, hM, hb] with i hki hk0i hMi hbi
    rw [le_div_iff₀ hMi, sub_mul, one_mul, div_mul_cancel₀ _ hMi.ne']
    exact (integral_mul_one_sub_gaussian_mem_Icc hki hk0i hbi).1
  · filter_upwards [hk, hk0, hM, hb] with i hki hk0i hMi hbi
    rw [div_le_iff₀ hMi, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hMi.ne']
    exact (integral_mul_one_sub_gaussian_mem_Icc hki hk0i hbi).2

/-! ### The symbol of a kernel averaged against the Gaussian -/

/-- For a kernel `k` on `ℝ³` with integrable Lévy weight, the function
`(z, ξ) ↦ k(z) (1 - cos (2π z·ξ)) e^{-π|ξ|²}` is integrable on `ℝ³ × ℝ³`: at fixed `z` the integral
over `ξ` of its absolute value is `|k(z)| (1 - e^{-π|z|²})`. -/
private theorem integrable_prod_mul_gaussian {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k)) :
    Integrable (fun p : ℝ^3 × ℝ^3 ↦
      k p.1 * (1 - Real.cos (2 * π * ⟪p.1, p.2⟫_ℝ)) * Real.exp (-π * ‖p.2‖ ^ 2))
      (volume.prod volume) := by
  have hc : Continuous fun p : ℝ^3 × ℝ^3 ↦ 1 - Real.cos (2 * π * ⟪p.1, p.2⟫_ℝ) := by fun_prop
  have hg : Continuous fun p : ℝ^3 × ℝ^3 ↦ Real.exp (-π * ‖p.2‖ ^ 2) := by fun_prop
  have hm : AEStronglyMeasurable (fun p : ℝ^3 × ℝ^3 ↦
      k p.1 * (1 - Real.cos (2 * π * ⟪p.1, p.2⟫_ℝ)) * Real.exp (-π * ‖p.2‖ ^ 2))
      (volume.prod volume) :=
    ((aestronglyMeasurable_of_levyWeight hk).comp_fst.mul hc.aestronglyMeasurable).mul
      hg.aestronglyMeasurable
  rw [integrable_prod_iff hm]
  dsimp only
  refine ⟨Eventually.of_forall fun z ↦ ?_,
    (integrable_mul_one_sub_gaussian hk).norm.congr (Eventually.of_forall fun z ↦ ?_)⟩
  · exact ((integrable_one_sub_cos_mul_gaussian z).const_mul (k z)).congr
      (Eventually.of_forall fun ξ ↦ (mul_assoc _ _ _).symm)
  · have h (ξ : ℝ^3) :
        ‖k z * (1 - Real.cos (2 * π * ⟪z, ξ⟫_ℝ)) * Real.exp (-π * ‖ξ‖ ^ 2)‖ =
          ‖k z‖ * ((1 - Real.cos (2 * π * ⟪z, ξ⟫_ℝ)) * Real.exp (-π * ‖ξ‖ ^ 2)) := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
    dsimp only
    simp_rw [h]
    rw [integral_const_mul, integral_one_sub_cos_mul_gaussian, norm_mul,
      Real.norm_of_nonneg (sub_nonneg.mpr (exp_neg_pi_sq_le_one ‖z‖))]

/-- For a kernel `k` on `ℝ³` with integrable Lévy weight and the symbol `m = levySymbol k`,
`m(ξ) = ∫ k(z) (1 - cos (2π z·ξ)) dz`, the function `ξ ↦ m(ξ) e^{-π|ξ|²}` is integrable. -/
theorem integrable_levySymbol_mul_gaussian {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k)) :
    Integrable fun ξ : ℝ^3 ↦ levySymbol k ξ * Real.exp (-π * ‖ξ‖ ^ 2) :=
  (integrable_prod_mul_gaussian hk).integral_prod_right.congr
    (Eventually.of_forall fun ξ ↦ integral_mul_const (Real.exp (-π * ‖ξ‖ ^ 2)) _)

/-- **The symbol of a kernel averaged against the Gaussian.** For every kernel `k` on `ℝ³` with
integrable Lévy weight, with the symbol `m = levySymbol k`,
`m(ξ) = ∫ k(z) (1 - cos (2π z·ξ)) dz`, of its singular integral:

`∫ m(ξ) e^{-π|ξ|²} dξ = ∫ k(z) (1 - e^{-π|z|²}) dz`.

Both integrands are integrable (`integrable_levySymbol_mul_gaussian`,
`integrable_mul_one_sub_gaussian`). The kernel need not be nonnegative. The proof exchanges the
two integrals and uses `integral_one_sub_cos_mul_gaussian`; that the integral `m(ξ)` converges
at every `ξ` (`integrable_mul_one_sub_cos`) is not used.

Why it matters: the right side has no oscillating factor, so it can be bounded by the far mass
and the near moment of the kernel (`integral_mul_one_sub_gaussian_mem_Icc`). This gives the
asymptotics of the constant of the fractional Laplacian without an evaluation of the symbol. -/
theorem integral_levySymbol_mul_gaussian {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k)) :
    ∫ ξ : ℝ^3, levySymbol k ξ * Real.exp (-π * ‖ξ‖ ^ 2) =
      ∫ z, k z * (1 - Real.exp (-π * ‖z‖ ^ 2)) :=
  calc ∫ ξ : ℝ^3, levySymbol k ξ * Real.exp (-π * ‖ξ‖ ^ 2)
      = ∫ ξ : ℝ^3, ∫ z : ℝ^3, k z * (1 - Real.cos (2 * π * ⟪z, ξ⟫_ℝ)) *
          Real.exp (-π * ‖ξ‖ ^ 2) :=
        integral_congr_ae (Eventually.of_forall fun ξ ↦ (integral_mul_const _ _).symm)
    _ = ∫ z : ℝ^3, ∫ ξ : ℝ^3, k z * (1 - Real.cos (2 * π * ⟪z, ξ⟫_ℝ)) *
          Real.exp (-π * ‖ξ‖ ^ 2) :=
        (integral_integral_swap (integrable_prod_mul_gaussian hk)).symm
    _ = ∫ z, k z * (1 - Real.exp (-π * ‖z‖ ^ 2)) := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        simp_rw [mul_assoc (k z)]
        rw [integral_const_mul, integral_one_sub_cos_mul_gaussian]

/-! ### The fractional kernel: the limit `s → 0+` -/

/-- `r^{2s} ≤ (1 + r²)^n` for `r ≥ 0`, `s ≥ 0` and a natural number `n ≥ s`. -/
private theorem rpow_two_mul_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {n : ℕ} (hn : s ≤ n) :
    r ^ (2 * s) ≤ (1 + r ^ 2) ^ n :=
  calc r ^ (2 * s) = (r ^ 2) ^ s := by rw [Real.rpow_mul hr, Real.rpow_two]
    _ ≤ (1 + r ^ 2) ^ s := Real.rpow_le_rpow (sq_nonneg r) (by linarith) hs
    _ ≤ (1 + r ^ 2) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg r]) hn
    _ = (1 + r ^ 2) ^ n := Real.rpow_natCast _ _

/-- `r^{2s} → 1` as `s → 0+`, for a real `r ≠ 0`. -/
private theorem tendsto_rpow_two_mul {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun s : ℝ ↦ r ^ (2 * s)) (𝓝[>] 0) (𝓝 1) := by
  have h2 : Tendsto (fun s : ℝ ↦ 2 * s) (𝓝 0) (𝓝 0) := by
    have h := (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul 2
    rwa [mul_zero] at h
  have h := (tendsto_const_nhds (x := r)).rpow h2 (Or.inl hr)
  rw [Real.rpow_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- For `s ≥ 0` and a natural number `n ≥ s` the function `|ξ|^{2s} e^{-π|ξ|²}` on `ℝ³` is almost
everywhere strongly measurable and at most `(1 + |ξ|²)^n e^{-π|ξ|²}`, which is integrable
(`PDE.Analysis.GaussianIntegral.integrable_polynomial_gaussian`). -/
private theorem norm_rpow_mul_gaussian_le {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : s ≤ n) :
    AEStronglyMeasurable (fun ξ : ℝ^3 ↦ ‖ξ‖ ^ (2 * s) * Real.exp (-π * ‖ξ‖ ^ 2)) volume ∧
      ∀ ξ : ℝ^3, ‖‖ξ‖ ^ (2 * s) * Real.exp (-π * ‖ξ‖ ^ 2)‖ ≤
        (1 + ‖ξ‖ ^ 2) ^ n * Real.exp (-π * ‖ξ‖ ^ 2) := by
  refine ⟨((measurable_norm.pow_const _).mul (Real.measurable_exp.comp
    (measurable_const.mul (measurable_norm.pow_const 2)))).aestronglyMeasurable, fun ξ ↦ ?_⟩
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (rpow_two_mul_le (norm_nonneg ξ) hs hn) (Real.exp_pos _).le

/-- For every `s ≥ 0` the function `|ξ|^{2s} e^{-π|ξ|²}` is integrable on `ℝ³`. -/
theorem integrable_rpow_mul_gaussian {s : ℝ} (hs : 0 ≤ s) :
    Integrable fun ξ : ℝ^3 ↦ ‖ξ‖ ^ (2 * s) * Real.exp (-π * ‖ξ‖ ^ 2) :=
  (PDE.Analysis.GaussianIntegral.integrable_polynomial_gaussian (n := 3) π Real.pi_pos
    ⌈s⌉₊).mono' (norm_rpow_mul_gaussian_le hs (Nat.le_ceil s)).1
      (Eventually.of_forall (norm_rpow_mul_gaussian_le hs (Nat.le_ceil s)).2)

/-- `∫ |ξ|^{2s} e^{-π|ξ|²} dξ → 1` on `ℝ³` as `s → 0+`, by dominated convergence. -/
theorem tendsto_integral_rpow_mul_gaussian :
    Tendsto (fun s : ℝ ↦ ∫ ξ : ℝ^3, ‖ξ‖ ^ (2 * s) * Real.exp (-π * ‖ξ‖ ^ 2)) (𝓝[>] 0)
      (𝓝 1) := by
  rw [← integral_exp_neg_pi_sq (V := ℝ^3)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ξ : ℝ^3 ↦ (1 + ‖ξ‖ ^ 2) ^ 1 * Real.exp (-π * ‖ξ‖ ^ 2)) ?_ ?_
    (PDE.Analysis.GaussianIntegral.integrable_polynomial_gaussian π Real.pi_pos 1) ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      using (norm_rpow_mul_gaussian_le hs.1.le (n := 1) (by simpa using hs.2)).1
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      using Eventually.of_forall
        (norm_rpow_mul_gaussian_le hs.1.le (n := 1) (by simpa using hs.2)).2
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ^3))] with ξ hξ
    have h := (tendsto_rpow_two_mul (norm_ne_zero_iff.mpr hξ)).mul_const
      (Real.exp (-π * ‖ξ‖ ^ 2))
    rwa [one_mul] at h

/-- Along a family of kernels on `ℝ³` whose far mass `mᵢ` dominates (`FarMassDominates`), the
symbols divided by `mᵢ` and averaged against the Gaussian `e^{-π|ξ|²}` tend to one. -/
theorem FarMassDominates.tendsto_integral_levySymbol_mul_gaussian {ι : Type*} {l : Filter ι}
    {k : ι → ℝ^3 → ℝ} (h : FarMassDominates l k) :
    Tendsto (fun i ↦ (∫ ξ, levySymbol (k i) ξ * Real.exp (-π * ‖ξ‖ ^ 2)) / farMass (k i)) l
      (𝓝 1) :=
  h.tendsto_integral_mul_one_sub_gaussian.congr' (h.integrable.mono fun i hi ↦
    (congrArg (· / farMass (k i)) (integral_levySymbol_mul_gaussian hi)).symm)

/-- **The symbol of the fractional kernel averaged against the Gaussian.** For `0 < s < 1`:
`fracSymbol s · ∫ |ξ|^{2s} e^{-π|ξ|²} dξ = ∫ |z|^{-(3 + 2s)} (1 - e^{-π|z|²}) dz` on `ℝ³`. It is
`integral_levySymbol_mul_gaussian` for the kernel `|z|^{-(3 + 2s)}`, whose symbol is
`fracSymbol s · |ξ|^{2s}`. Both integrands are integrable (`integrable_rpow_mul_gaussian`,
`integrable_mul_one_sub_gaussian`). On paper the two integrals are values of the Gamma
function, which gives the closed form of `fracSymbol s`; that is not formalized. -/
theorem fracSymbol_mul_integral_gaussian {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    fracSymbol s * ∫ ξ : ℝ^3, ‖ξ‖ ^ (2 * s) * Real.exp (-π * ‖ξ‖ ^ 2) =
      ∫ z : ℝ^3, fracKernel s z * (1 - Real.exp (-π * ‖z‖ ^ 2)) := by
  rw [← integral_levySymbol_mul_gaussian (integrable_levyWeight_fracKernel hs hs1),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [show levySymbol (fracKernel s) ξ = fracSymbol s * ‖ξ‖ ^ (2 * s) from
    integral_fracKernel_eq_fracSymbol_mul hs ξ, mul_assoc]

/-- The symbol of the fractional kernel averaged against the Gaussian is the mass `2π/s` of the
long jumps up to a bounded error: for `0 < s < 1`,
`2π/s - 1 ≤ fracSymbol s · ∫ |ξ|^{2s} e^{-π|ξ|²} dξ ≤ 2π/s + 2π²/(1 - s)` on `ℝ³`. It is
`integral_mul_one_sub_gaussian_mem_Icc` for the kernel `|z|^{-(3 + 2s)}`, which is at most one on
the jumps of length at least one and has the near moment `2π/(1 - s)`. -/
theorem fracSymbol_mul_integral_gaussian_mem_Icc {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    fracSymbol s * ∫ ξ : ℝ^3, ‖ξ‖ ^ (2 * s) * Real.exp (-π * ‖ξ‖ ^ 2) ∈
      Icc (2 * π / s - 1) (2 * π / s + 2 * π ^ 2 / (1 - s)) := by
  have h := integral_mul_one_sub_gaussian_mem_Icc (integrable_levyWeight_fracKernel hs hs1)
    (fracKernel_nonneg s) (Eventually.of_forall (fracKernel_le_one hs.le))
  rwa [farMass_fracKernel hs, nearMoment_fracKernel hs1,
    ← fracSymbol_mul_integral_gaussian hs hs1,
    show π * (2 * π / (1 - s)) = 2 * π ^ 2 / (1 - s) by ring] at h

/-- **The symbol of the fractional kernel at unit frequency as the exponent tends to zero.**
`s · fracSymbol s → 2π` as `s → 0+`: the symbol at unit frequency of the singular integral of the
kernel `|z|^{-(3 + 2s)}` on `ℝ³` is asymptotic to the mass `2π/s` of the kernel on the jumps of
length at least one. The proof: `fracSymbol_mul_integral_gaussian`, the kernels
`|z|^{-(3 + 2s)}` are a family whose far mass dominates (`farMassDominates_fracKernel`,
`FarMassDominates.tendsto_integral_mul_one_sub_gaussian`), and
`tendsto_integral_rpow_mul_gaussian`.

Why it matters: this is the limit of the constant before the factor `(2π)^{2s}` of the
normalization is divided out (`tendsto_mul_fracConstant`). No rate is proved. -/
theorem tendsto_mul_fracSymbol :
    Tendsto (fun s ↦ s * fracSymbol s) (𝓝[>] 0) (𝓝 (2 * π)) := by
  have hM := tendsto_integral_rpow_mul_gaussian
  have h := ((farMassDominates_fracKernel.tendsto_integral_mul_one_sub_gaussian).div hM
    one_ne_zero).const_mul (2 * π)
  rw [div_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hM.eventually_ne one_ne_zero] with s hs hMs
  have hs0 : s ≠ 0 := hs.1.ne'
  simp only [Pi.div_apply]
  rw [farMass_fracKernel hs.1, ← fracSymbol_mul_integral_gaussian hs.1 hs.2, div_right_comm,
    mul_div_cancel_right₀ _ hMs]
  field_simp

/-- **The constant of the fractional Laplacian as the exponent tends to zero.**
`s · fracConstant s → 2π` as `s → 0+`, where `fracConstant s` is the constant of the singular
integral of the kernel `|z|^{-(3 + 2s)}` on `ℝ³` against the symbol `(2π|ξ|)^{2s}` of `(-Δ)^s`.
It is `tendsto_mul_fracSymbol` and `(2π)^{2s} → 1`. For the integral
`fracConstant s = ∫ |z|^{-(3 + 2s)} (1 - cos (z·e)) dz`, `e` a unit vector
(`integral_fracKernel_mul_one_sub_cos_inner`), this is the limit of Section 4 of Di Nezza,
Palatucci and Valdinoci for `n = 3`. A closed form of the constant and a rate are not proved.

Why it matters: the coefficient `ν` of the singular integral and the coefficient
`μ = ν · fracConstant s` of `(-Δ)^s` can be compared as `s → 0+`:
`ν (2π/s) = μ · 2π/(s · fracConstant s)`, and the last factor tends to one. So the theorem on
small order holds with a fixed window for `μ` (`exists_gradient_gt_of_small_order_normalized`). -/
@[answers unforced : family]
theorem tendsto_mul_fracConstant :
    Tendsto (fun s ↦ s * fracConstant s) (𝓝[>] 0) (𝓝 (2 * π)) := by
  have h := tendsto_mul_fracSymbol.div (tendsto_rpow_two_mul (r := 2 * π) (by positivity))
    one_ne_zero
  rw [div_one] at h
  exact h.congr fun s ↦ mul_div_assoc _ _ _

/-! ### The limit of the operator -/

/-- **`μ (-Δ)^s` tends to `μ` times the identity as the exponent tends to zero.** Let `A` be a
path of smooth fields over a compact space whose jets are continuous in `L²`. For every order
`m` of derivatives, every real `μ` and every `η > 0`, for all sufficiently small `s > 0`:
`√E_m((μ / fracConstant s) 𝓛ₛA(t) - μ A(t)) ≤ η` at every `t`. Here `𝓛ₛ` is
`Dissipation.fractional s`, and on the smooth fields `(μ / fracConstant s) 𝓛ₛ` is the Fourier
multiplier with the symbol `μ (2π|ξ|)^{2s}` of `μ (-Δ)^s`
(`Dissipation.fourier_fractional_eq_fracConstant_mul`). The convergence is in the word energies
along the path, not in an operator norm. It is `eventually_sqrt_wordEnergy_levy_le` of
`NavierStokes/Hypo/SmallOrder.lean` with `tendsto_mul_fracConstant`.

Why it matters: in the standard normalization the dissipation `μ (-Δ)^s` of small order acts
on a compact family of smooth fields as the damping with the coefficient `μ`.
Proof idea: the coefficient `ν = μ / fracConstant s` of the singular integral times the far
mass `2π/s` tends to `μ`, because `s · fracConstant s → 2π`. So for small `s` it is within the
tolerance of `eventually_sqrt_wordEnergy_levy_le` for the family of the fractional kernels. -/
@[answers unforced : lemma]
theorem eventually_sqrt_wordEnergy_fractional_normalized_le {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (A : K → SmoothL2Field ℝ^3) (hA : ∀ n, Continuous fun t ↦ (A t).jetLp n)
    (m : ℕ) (μ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (hs : 0 < s) (hs1 : s < 1) (t : K),
      Real.sqrt (wordEnergy m (SmoothL2Field.addField
        (scaleField (μ / fracConstant s) ((Dissipation.fractional s hs hs1).op (A t)))
          (scaleField (-μ) (A t)))) ≤ η := by
  obtain ⟨γ, hγ, hev⟩ := eventually_sqrt_wordEnergy_levy_le A hA m μ hη
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have h1 : Tendsto (fun s ↦ 2 * π / (s * fracConstant s)) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := 2 * π)).div tendsto_mul_fracConstant h2π
    rwa [div_self h2π] at h
  have hlim : Tendsto (fun s ↦ μ / fracConstant s * (2 * π / s) - μ) (𝓝[>] 0) (𝓝 0) := by
    have h := (h1.const_mul μ).sub_const μ
    rw [mul_one, sub_self] at h
    refine h.congr fun s ↦ ?_
    ring
  have hwin : ∀ᶠ s in 𝓝[>] (0 : ℝ), |μ / fracConstant s * (2 * π / s) - μ| ≤ γ := by
    filter_upwards [hlim.eventually (closedBall_mem_nhds (0 : ℝ) hγ)] with s hs
    simpa [Real.dist_eq] using hs
  filter_upwards [hev farMassDominates_fracKernel, hwin] with s hi hw hs hs1 t
  exact hi (integrable_levyWeight_fracKernel hs hs1) (fracKernel_nonneg s) (μ / fracConstant s)
    (by rwa [farMass_fracKernel hs]) t

/-! ### Small order in the standard normalization -/

/-- **Small order, in the standard normalization of the fractional Laplacian.** Let `A` be a
datum with a finite Euler lifespan `T*`, and `0 ≤ κ`, `κ T* < 1`. For every `G` there are a time
`0 < S < T_κ = dampedTime κ T*`, a point `x` and `s₀, γ₁, ε₀ > 0`, `s₀ ≤ 1/2`, such that for every
exponent `0 < s ≤ s₀` and every `μ ≥ 0` with `|μ - κ| ≤ γ₁`, every solution `V` on `[0, S]` of

`∂ₜv + (v · ∇)v + ∇p = -(μ / fracConstant s) 𝓛ₛv`, `𝓛ₛ` the singular integral of `|z|^{-(3 + 2s)}`,

whose initial velocity is within `ε₀` of `A` in `H³` has `‖∇v(S, x)‖ > G`. On the smooth fields
`(μ / fracConstant s) 𝓛ₛ` is the Fourier multiplier with the symbol `μ (2π|ξ|)^{2s}`, and
`(2π|ξ|)^{2s}` is the symbol of `(-Δ)^s` (`Dissipation.fourier_fractional_eq_fracConstant_mul`): the
equation is
`∂ₜv + (v · ∇)v + ∇p = -μ (-Δ)^s v`, with `(-Δ)^s` given by its symbol
(`Flow.IsDissipative.fourier_source_fractional`). The window `|μ - κ| ≤ γ₁` is a fixed interval
around `κ`: it is the same for all `0 < s ≤ s₀`, and it contains `μ = κ`. The gradient is read at
the end of the interval. The existence of `V` is not asserted, and all thresholds depend on `G`. In
this library a flow in the scope of the theorem is constructed only for `μ = 0`: the Euler flow from
`A`, which is in the window when `κ ≤ γ₁` and exists on `[0, S]` when `S < T*` (always for `κ = 0`).
The theorem is `exists_gradient_gt_of_small_order` with `tendsto_mul_fracConstant`.

Why it matters: it states the theorem on small order for the equation with the dissipation
`μ (-Δ)^s` itself, with the coefficient `μ` in a window that does not shrink with `s`. It is a
comparison theorem, not a blowup theorem: `s₀` depends on `G`.
Proof idea: the coefficient of the singular integral is `ν = μ / fracConstant s`. The window
`|ν - κ s/(2π)| ≤ γ₀ s` of `exists_gradient_gt_of_small_order` is `|μ a - κ| ≤ 2π γ₀` with
`a = 2π / (s · fracConstant s)`, and `a → 1` as `s → 0+`. -/
@[answers perturbation unforced : all]
theorem exists_gradient_gt_of_small_order_normalized {A : SmoothL2Field ℝ^3}
    (L : FiniteLifespan A) {κ : ℝ} (hκ : 0 ≤ κ) (hκL : κ * L.duration < 1) (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < dampedTime κ L.duration) (x : ℝ^3) (s₀ γ₁ ε₀ : ℝ),
      0 < s₀ ∧ s₀ ≤ 1 / 2 ∧ 0 < γ₁ ∧ 0 < ε₀ ∧
        ∀ (s : ℝ) (hs : 0 < s) (hs1 : s < 1), s ≤ s₀ → ∀ μ : ℝ, 0 ≤ μ → |μ - κ| ≤ γ₁ →
          ∀ V : Flow S hS.le,
            V.IsDissipative (Dissipation.fractional s hs hs1) (μ / fracConstant s) →
              tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hS.le⟩) A) ≤ ε₀ →
                G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖ := by
  -- the theorem for the coefficient `ν` of the singular integral, with its window `γ₀`
  obtain ⟨S, hS, hSL, x, s₀, γ₀, ε₀, hs₀, hs₀', hγ₀, hε₀, hmain⟩ :=
    exists_gradient_gt_of_small_order L hκ hκL G
  -- `a = 2π / (s · fracConstant s)` tends to one; take `s` so small that `|a - 1| ≤ δ`
  have hδ : 0 < min 1 (π * γ₀ / (κ + 1)) := lt_min one_pos (by positivity)
  have ha : Tendsto (fun s ↦ 2 * π / (s * fracConstant s)) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := 2 * π)).div tendsto_mul_fracConstant (by positivity)
    rwa [div_self (by positivity)] at h
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |2 * π / (s * fracConstant s) - 1| ≤ min 1 (π * γ₀ / (κ + 1)) := by
    filter_upwards [ha.eventually (closedBall_mem_nhds 1 hδ)] with s hs
    rwa [Real.dist_eq] at hs
  obtain ⟨s₁, hs₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  refine ⟨S, hS, hSL, x, min s₀ s₁, π * γ₀ / 2, ε₀, lt_min hs₀ hs₁,
    (min_le_left _ _).trans hs₀', by positivity, hε₀,
    fun s hs hs1 hss μ hμ hwin V hV hinit ↦ ?_⟩
  have hC := fracConstant_pos hs hs1
  have has : |2 * π / (s * fracConstant s) - 1| ≤ min 1 (π * γ₀ / (κ + 1)) :=
    hsub ⟨hs, hss.trans (min_le_right _ _)⟩
  refine hmain s hs hs1 (hss.trans (min_le_left _ _)) (μ / fracConstant s)
    (div_nonneg hμ hC.le) ?_ V hV hinit
  -- the window `|μ / fracConstant s - κ s/(2π)| ≤ γ₀ s` is `|μ a - κ| ≤ 2π γ₀`
  have ha0 : 0 < 2 * π / (s * fracConstant s) := by positivity
  have he : μ / fracConstant s - κ * s / (2 * π) = s / (2 * π) *
      ((μ - κ) * (2 * π / (s * fracConstant s)) +
        κ * (2 * π / (s * fracConstant s) - 1)) := by
    field_simp
    ring
  have ha2 : 2 * π / (s * fracConstant s) ≤ 2 := by
    have h1 := (abs_le.mp has).2
    have h2 := min_le_left 1 (π * γ₀ / (κ + 1))
    linarith
  have hκa : κ * |2 * π / (s * fracConstant s) - 1| ≤ π * γ₀ := by
    have h1 := mul_le_mul_of_nonneg_left (has.trans (min_le_right _ _)) hκ
    have h2 : κ * (π * γ₀ / (κ + 1)) ≤ π * γ₀ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_pos Real.pi_pos hγ₀]
    exact h1.trans h2
  rw [he, abs_mul, abs_of_pos (by positivity)]
  calc s / (2 * π) * |(μ - κ) * (2 * π / (s * fracConstant s)) +
        κ * (2 * π / (s * fracConstant s) - 1)|
      ≤ s / (2 * π) * (2 * π * γ₀) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |(μ - κ) * (2 * π / (s * fracConstant s)) +
              κ * (2 * π / (s * fracConstant s) - 1)|
            ≤ |μ - κ| * (2 * π / (s * fracConstant s)) +
              κ * |2 * π / (s * fracConstant s) - 1| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg hκ]
          _ ≤ π * γ₀ / 2 * 2 + π * γ₀ :=
              add_le_add (mul_le_mul hwin ha2 ha0.le (by positivity)) hκa
          _ = 2 * π * γ₀ := by ring
    _ = γ₀ * s := by field_simp

open EulerPacketInduction in
/-- The case of the datum of level 6: for the smooth, compactly supported, divergence-free
initial velocity `u₀` of the unforced Euler blowup, with Euler lifespan `T* ≤ 1`, every
`0 ≤ κ < 1` and every `G`, there are a time `0 < S < dampedTime κ T*`, a point `x` and
`s₀, γ₁, ε₀ > 0`, `s₀ ≤ 1/2`, such that for every `0 < s ≤ s₀` and every `μ ≥ 0` with
`|μ - κ| ≤ γ₁`, every solution on `[0, S]` of the equation with the dissipation
`(μ / fracConstant s) 𝓛ₛ`, `𝓛ₛ` the singular integral of the kernel `|z|^{-(3 + 2s)}`, from a
datum within `ε₀` of `u₀` in `H³` has `‖∇v(S, x)‖ > G`. The dissipation is `μ (-Δ)^s`, with
`(-Δ)^s` given on the smooth fields by its symbol `(2π|ξ|)^{2s}`.
The existence of the solution is not asserted. One reference datum, with the family of the
data near it.

Why it matters: the datum of level 6 has a finite Euler lifespan, so the premise of the
general theorem has an instance, for every `0 ≤ κ < 1`.
Proof idea: `exists_gradient_gt_of_small_order_normalized` for `EulerPacketInduction.lifespan`.
The condition `κ T* < 1` follows from `T* ≤ 1` (`EulerPacketInduction.lifespan_le_one`). -/
theorem initialDatum_gradient_gt_of_small_order_normalized {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (G : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (_ : S < dampedTime κ lifespan.duration) (x : ℝ^3)
      (s₀ γ₁ ε₀ : ℝ), 0 < s₀ ∧ s₀ ≤ 1 / 2 ∧ 0 < γ₁ ∧ 0 < ε₀ ∧
        ∀ (s : ℝ) (hs : 0 < s) (hs1 : s < 1), s ≤ s₀ → ∀ μ : ℝ, 0 ≤ μ → |μ - κ| ≤ γ₁ →
          ∀ V : Flow S hS.le,
            V.IsDissipative (Dissipation.fractional s hs hs1) (μ / fracConstant s) →
              tensorNorm 3 (fieldSub (V.velocity ⟨0, le_rfl, hS.le⟩) initialDatum) ≤ ε₀ →
                G < ‖fderiv ℝ (V.velocity ⟨S, hS.le, le_rfl⟩).field x‖ :=
  exists_gradient_gt_of_small_order_normalized lifespan hκ
    ((mul_le_of_le_one_right hκ lifespan_le_one).trans_lt hκ1) G

end NavierStokes.Hypo
