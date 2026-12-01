/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Hypo.FourierSymbol
import PDE.Spaces.Sobolev.Fractional.WholeSpace.Translation
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Questions.NavierStokes

/-!
# The singular integral of a Lévy kernel is a Fourier multiplier

## Motivation

Question `unforced` (from Hou's second question), thought experiment `hypo`: the fractional
Laplacian of this folder is a singular integral without a normalizing constant. Is it, up to a
positive constant, the operator `(-Δ)^s` of the hypodissipative Navier–Stokes equations? This
module answers for the operator, not only for its quadratic form: the singular integral of
every kernel acts on the Fourier side as the multiplication by a symbol, and for the kernel
`|z|^{-(3 + 2s)}` the symbol is a positive constant times `|ξ|^{2s}`.

## The idea

A kernel `k` on `ℝ³` defines the singular integral

`𝓛u = ½ ∫ k(z) (2u - u(· + z) - u(· - z)) dz`,

a Bochner integral in `L²`. A translation by `z` multiplies the Fourier transform by
`e^{2πi z·ξ}`, so the Fourier transform of the integrand at the jump `z` is
`k(z) (1 - cos (2π z·ξ))` times the Fourier transform of `u`. The Fourier transform is a linear
isometry of `L²`, so it commutes with the Bochner integral. It remains to evaluate a Bochner
integral of `L²` functions at almost every frequency. This gives the symbol

`m(ξ) = ∫ k(z) (1 - cos (2π z·ξ)) dz`.

The evaluation is a general fact: the Bochner integral of an integrable function `G` with
values in `Lᵖ(ν; E)` is almost everywhere `x ↦ ∫ g(t, x) dμ(t)`, for every function `g` on the
product that is almost everywhere strongly measurable and whose sections represent `G` (`μ`
s-finite, `ν` σ-finite, `1 ≤ p ≤ ∞`, `E` complete). The integral over a set of finite measure is
a continuous linear map on `Lᵖ`, so it commutes with the Bochner integral; on the product of
the parameter space and such a set `g` is integrable, by Hölder, and Fubini applies; two
functions with the same integrals over the sets of finite measure agree almost everywhere.

The joint measurability needs a measurable kernel, and the hypothesis on `u` gives it. For
`u ≠ 0` and `z ≠ 0` the second difference `D = 2u - u(· + z) - u(· - z)` is not zero: its Fourier
transform is `2 (1 - cos (2π z·ξ)) 𝓕u`, and `cos (2π z·ξ) ≠ 1` for almost every `ξ`. Then
`k(z) = 2 Re ⟨D, ℓ⟩ / ‖D‖²` with `ℓ` the integrand at `z`.

Remark (on paper, not formalized). For `k ≥ 0` with integrable Lévy weight, `m(ξ)` is the
characteristic exponent at `2πξ` of the Lévy process with the jump measure
`½ (k(z) + k(-z)) dz` (the Lévy–Khintchine formula).

## Main results

Here `𝓛` is `NavierStokes.Hypo.levyIntegral` of `NavierStokes/Hypo/FracLaplacian.lean`, and `𝓕` is
the Fourier transform of Mathlib on `L²`, the unitary extension of
`𝓕f(ξ) = ∫ f(x) e^{-2πi x·ξ} dx`.

* **definition** `NavierStokes.Hypo.levySymbol`: the symbol
  `m(ξ) = ∫ k(z) (1 - cos (2π z·ξ)) dz` of a kernel `k` on `ℝ³`, a Bochner integral.
* **general lemma** `NavierStokes.Hypo.fourier_levyIntegral`: for every kernel `k`, every complex
  Hilbert space `F` and every `u` in `L²(ℝ³; F)` at which the integrand of the singular integral is
  integrable: `𝓕(𝓛u)(ξ) = m(ξ) 𝓕u(ξ)` for almost every `ξ`. The statement is about the operator,
  not only about its quadratic form. There is no separate hypothesis on the kernel: the
  hypothesis on `u` carries it. At a field `u ≠ 0` the integrability of the integrand makes the
  kernel almost everywhere measurable
  (`NavierStokes.Hypo.aestronglyMeasurable_of_integrable_levyIntegrand`), and the integral
  `m(ξ)` converges absolutely at almost every `ξ` with `𝓕u(ξ) ≠ 0`
  (`NavierStokes.Hypo.ae_integrable_mul_one_sub_cos`). On paper it even forces
  `∫ |k(z)| min(1, |z|²) dz < ∞` (the `L²` norm of the second difference of `u ≠ 0` is at least a
  positive multiple of `min(1, |z|²)`), so the theorem is about Lévy kernels; that is not
  formalized. At `u = 0` the identity reads `0 = 0`. Where the integrand of the singular integral
  is not integrable, `𝓛u` is zero by the convention of the Bochner integral and nothing is
  claimed.
* **general lemma** `NavierStokes.Hypo.integrable_mul_one_sub_cos`: for a kernel with integrable
  Lévy weight `w(z) = k(z) min(1, |z|²)`, the hypothesis of `NavierStokes/Hypo/FracLaplacian.lean`,
  the integral `m(ξ)` converges absolutely at every frequency. Then
  `|m(ξ)| ≤ (2 + 2π² |ξ|²) ∫ |w|` (`NavierStokes.Hypo.abs_levySymbol_le`) and `m` is continuous
  (`NavierStokes.Hypo.continuous_levySymbol`). For every kernel, `m` is even and `m(0) = 0`; for
  `k ≥ 0`, `m ≥ 0`.
* **general lemma** `NavierStokes.Hypo.levySymbol_fracKernel`: the symbol of the kernel
  `|z|^{-(3 + 2s)}`, `s > 0`, is `(J/2) |ξ|^{2s}` with `J = gagJ 3 s e`, `e` a unit vector. It is
  `NavierStokes.Hypo.integral_fracKernel_mul_one_sub_cos` of
  `NavierStokes/Hypo/FourierSymbol.lean`.
* **general lemma** `NavierStokes.Hypo.coeFn_integral_ae_eq`: the evaluation of a Bochner integral
  with values in `Lᵖ`. For every integrable function `G` on `(α, μ)` with values in `Lᵖ(ν; E)` and
  every function `g` on the product that is almost everywhere strongly measurable and whose
  sections represent `G`, the Bochner integral of `G` is almost everywhere
  `x ↦ ∫ g(t, x) dμ(t)`. Here `μ` is s-finite, `ν` is σ-finite, `1 ≤ p ≤ ∞` and `E` is complete.
* **general lemma** `NavierStokes.Hypo.fourier_compLpL_levyIntegral`: fields with real values. The
  Fourier transform of Mathlib on `L²` needs complex values. A field `u` with values in a real
  Banach space `V` is observed through a continuous real-linear map `L` from `V` to a complex
  Hilbert space: `L ∘ 𝓛u = 𝓛(L ∘ u)`, hence `𝓕(L ∘ 𝓛u) = m 𝓕(L ∘ u)` almost everywhere, when the
  integrand of `𝓛u` is integrable. For a field with values in `ℝᵐ` the maps are the components
  `componentLp j`, the `j`-th component as a complex function
  (`NavierStokes.Hypo.fourier_componentLp_levyIntegral`).
* **general lemma** `NavierStokes.Hypo.Dissipation.fourier_ofLevyKernel`: for a kernel `k ≥ 0` with
  integrable Lévy weight, every smooth field `A` on `ℝ³` all of whose derivatives are square
  integrable (`SmoothL2Field`) and every component `j`: `𝓕((𝓛A)ⱼ) = m 𝓕(Aⱼ)` almost everywhere,
  with `𝓛` the operator `Dissipation.ofLevyKernel k`.
* **general lemma** `NavierStokes.Hypo.Dissipation.fourier_fractional`: for every such field `A`,
  every `0 < s < 1`, every unit vector `e` and every component `j`:
  `𝓕((𝓛ₛA)ⱼ) = (J/2) |ξ|^{2s} 𝓕(Aⱼ)` almost everywhere, with `𝓛ₛ` the operator
  `Dissipation.fractional s`. So `Dissipation.fractional s` is the Fourier multiplier with the
  symbol `(J/2) |ξ|^{2s}` on these fields: a positive constant
  (`NavierStokes.Hypo.gagJ_div_two_pos`) times the symbol `(2π|ξ|)^{2s}` of `(-Δ)^s` in the
  normalization of Mathlib's Fourier transform.
* **general lemma** `NavierStokes.Hypo.inner_levyIntegral_eq_sum_integral`: the bilinear form. By
  Plancherel, for `u` with an integrable integrand and every `v` in `L²`:
  `⟨v, 𝓛u⟩ = ∫ m(ξ) ⟨𝓕v(ξ), 𝓕u(ξ)⟩ dξ` in `L²(ℝ³; F)`
  (`NavierStokes.Hypo.inner_levyIntegral_fourier`), and for fields with values in `ℝᵐ`,
  `⟨v, 𝓛u⟩ = ∑ⱼ ∫ m(ξ) Re (conj (𝓕vⱼ(ξ)) 𝓕uⱼ(ξ)) dξ`. For `v = u`:
  `⟨u, 𝓛u⟩ = ∑ⱼ ∫ m(ξ) |𝓕uⱼ(ξ)|² dξ`
  (`NavierStokes.Hypo.inner_levyIntegral_self_eq_sum_integral`). For the kernel
  `|z|^{-(3 + 2s)}`, `0 < s < 1`: `⟨v, 𝓛ₛu⟩ = (J/2) ∑ⱼ ∫ |ξ|^{2s} Re (conj (𝓕vⱼ(ξ)) 𝓕uⱼ(ξ)) dξ`
  (`NavierStokes.Hypo.inner_levyIntegral_fracKernel_eq_sum_integral`). Every integrand is
  integrable. Only the integrand at `u` is assumed integrable, not the one at `v`.
* **general lemma** `NavierStokes.Hypo.Dissipation.inner_fractional_eq_sum_integral`: the bilinear
  form of the fractional Laplacian. For `0 < s < 1`, a unit vector `e` and all smooth fields `A`,
  `B` of the class: `⟨B, 𝓛ₛA⟩ = (J/2) ∑ⱼ ∫ |ξ|^{2s} Re (conj (𝓕Bⱼ(ξ)) 𝓕Aⱼ(ξ)) dξ`.

## Relations

* Inside the module the operator identities are corollaries of one another.
  `NavierStokes.Hypo.Dissipation.fourier_fractional` is
  `NavierStokes.Hypo.Dissipation.fourier_ofLevyKernel` for the kernel `|z|^{-(3 + 2s)}`, with
  `NavierStokes.Hypo.levySymbol_fracKernel`. That theorem is
  `NavierStokes.Hypo.fourier_componentLp_levyIntegral` at the class of a smooth field, which is
  `NavierStokes.Hypo.fourier_compLpL_levyIntegral` for the map `v ↦ (vⱼ : ℂ)`, which is
  `NavierStokes.Hypo.fourier_levyIntegral` after `NavierStokes.Hypo.compLpL_levyIntegral`
  (`NavierStokes.Hypo.componentLp_levyIntegral` for the components).
* The steps of `NavierStokes.Hypo.fourier_levyIntegral` are
  `NavierStokes.Hypo.fourier_levyIntegrand` (the Fourier transform of the integrand at one
  jump, by `SobolevSpace.Fractional.fourier_translateL2` of the PDE library),
  `NavierStokes.Hypo.coeFn_integral_ae_eq` with `NavierStokes.Hypo.ae_integrable_section`, and
  `NavierStokes.Hypo.secondDifference_ne_zero` for the measurability of the kernel.
  `PDE.Analysis.convolutionL2CLM_ae_eq` of the PDE library is the case of
  `NavierStokes.Hypo.coeFn_integral_ae_eq` for the convolution of a real function in `L²` with
  an integrable kernel.
* The symbol is even, vanishes at zero and is nonnegative for `k ≥ 0` by
  `NavierStokes.Hypo.levySymbol_neg`, `NavierStokes.Hypo.levySymbol_zero` and
  `NavierStokes.Hypo.levySymbol_nonneg`.
* The bilinear forms follow from the operator identity by Plancherel
  (`MeasureTheory.Lp.inner_fourier_eq` of Mathlib). Their integrands are integrable by
  `NavierStokes.Hypo.integrable_levySymbol_mul_inner`,
  `NavierStokes.Hypo.integrable_levySymbol_mul_re`,
  `NavierStokes.Hypo.integrable_levySymbol_mul_norm_sq` and
  `NavierStokes.Hypo.integrable_rpow_mul_re`. The cases of the smooth fields are
  `NavierStokes.Hypo.Dissipation.inner_ofLevyKernel_eq_sum_integral`,
  `NavierStokes.Hypo.Dissipation.inner_ofLevyKernel_self_eq_sum_integral` and
  `NavierStokes.Hypo.Dissipation.inner_fractional_eq_sum_integral`.
* From `NavierStokes/Hypo/FourierSymbol.lean` the module uses `NavierStokes.Hypo.componentLp`,
  the symbol `NavierStokes.Hypo.integral_fracKernel_mul_one_sub_cos` and
  `NavierStokes.Hypo.gagJ_div_two_pos`. The quadratic form of that module,
  `NavierStokes.Hypo.inner_levyIntegral_fracKernel`, agrees with
  `NavierStokes.Hypo.inner_levyIntegral_self_eq_sum_integral` for the kernel `|z|^{-(3 + 2s)}`,
  `0 < s < 1`. It is proved there through the Gagliardo seminorm.
* From `NavierStokes/Hypo/FracLaplacian.lean` the module uses `NavierStokes.Hypo.levyIntegral`,
  `NavierStokes.Hypo.levyIntegrand`, `NavierStokes.Hypo.levyWeight`,
  `NavierStokes.Hypo.levyIntegrand_integrable` (the hypothesis on `u` holds for the class of a
  smooth field when the Lévy weight is integrable), `NavierStokes.Hypo.Dissipation.ofLevyKernel`
  and `NavierStokes.Hypo.Dissipation.fractional`.
* `NavierStokes/Hypo/Normalization.lean` restates the operator identity in the standard
  normalization: `𝓕((𝓛ₛA)ⱼ) = C_s (2π|ξ|)^{2s} 𝓕(Aⱼ)` with `C_s = fracConstant s > 0`
  (`NavierStokes.Hypo.Dissipation.fourier_fractional_eq_fracConstant_mul`, a corollary of
  `NavierStokes.Hypo.Dissipation.fourier_fractional`). So on these fields `𝓛ₛ = C_s (-Δ)^s`, with
  `(-Δ)^s` given by its symbol. That module also uses the identity for the source of a flow
  (`NavierStokes.Hypo.Flow.IsDissipative.fourier_source_fractional`) and uses
  `NavierStokes.Hypo.levySymbol` for the limit of the constant
  (`NavierStokes.Hypo.integral_levySymbol_mul_gaussian`,
  `NavierStokes.Hypo.tendsto_mul_fracConstant`).

## What stays open

* A closed form of `J`. `NavierStokes/Hypo/Normalization.lean` proves `J/2 = (2π)^{2s} C_s` with
  `C_s = fracConstant s`, the integral `∫ (1 - cos (z·e)) |z|^{-(3 + 2s)} dz` at a unit vector `e`;
  the value of `C_s` in Gamma functions is on paper only. No operator `(-Δ)^s` on a domain is
  defined; the statements are about the symbol.
* The identity outside the fields at which the integrand of the singular integral is integrable
  in `L²`. That class contains the smooth fields with square-integrable derivatives when the
  Lévy weight is integrable. No extension of `𝓛` to the domain `{u : m 𝓕u ∈ L²}` of the
  multiplier is constructed, and no converse is proved: a field with `m 𝓕u` in `L²` need not have
  an integrable integrand. On paper, for the kernel `|z|^{-(3 + 2s)}` with `0 < s < 1` the
  integrand is integrable exactly on the Besov space `B^{2s}_{2,1}`, which is smaller than the
  domain `H^{2s}` of the multiplier `|ξ|^{2s}`; on the rest of `H^{2s}` the singular integral does
  not converge absolutely in `L²`, and `levyIntegral` is zero there by convention. An identity
  on all of `H^{2s}` would need another construction of the operator (for example the limit in
  `L²` of the integrals over `|z| > ε`).
* The values of `𝓛u` at a point: no statement identifies the Bochner integral with the integral
  `½ ∫ k(z) (2u(x) - u(x + z) - u(x - z)) dz` at almost every `x`. The evaluation lemma
  `coeFn_integral_ae_eq` applies to it; that is not written here.
* Two statements above are on paper only: that the hypothesis at a field `u ≠ 0` forces the
  Lévy condition `∫ |k(z)| min(1, |z|²) dz < ∞`, and the reading of `m` as a characteristic
  exponent.
* The quadratic form of `NavierStokes/Hypo/FourierSymbol.lean` is not derived here from the
  operator identity; `NavierStokes/Hypo/Relations.lean` derives it, for the smooth fields.

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. 136 (2012), 521–573: Proposition 3.3 is the Fourier symbol of the
  singular integral of the kernel `|z|^{-(n + 2s)}` on Schwartz functions.
* M. Kwaśnicki, *Ten equivalent definitions of the fractional Laplace operator*, Fract. Calc.
  Appl. Anal. 20 (2017), 7–51, [arXiv:1507.07356](https://arxiv.org/abs/1507.07356): the
  Fourier definition and the singular-integral definitions agree.
-/

noncomputable section

open MeasureTheory Filter InnerProductSpace EulerLpTranslation EulerLpTranslation.SmoothL2Field
  SobolevSpace.Fractional SobolevSpace.Fractional.GagliardoKernel
open scoped ENNReal FourierTransform ComplexConjugate

namespace NavierStokes.Hypo

/-! ### Evaluation of a Bochner integral with values in `Lᵖ` -/

section Evaluation

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Hölder's inequality on a set `s` of finite measure: `∫_s ‖h‖ ≤ ν(s)^{1 - 1/p} ‖h‖_p` for `h`
in `Lᵖ(ν; E)`, `1 ≤ p ≤ ∞`. -/
private theorem setIntegral_norm_le (h : Lp E p ν) {s : Set β} (hs : ν s ≠ ∞) :
    ∫ x in s, ‖h x‖ ∂ν ≤ (ν s).toReal ^ (1 - 1 / p.toReal) * ‖h‖ := by
  have hm : AEStronglyMeasurable h (ν.restrict s) := (Lp.aestronglyMeasurable h).restrict
  have hpow : 0 ≤ 1 - 1 / p.toReal := by
    by_cases hp : p = ∞
    · simp [hp]
    · have hp1 : 1 ≤ p.toReal := by
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
      exact sub_nonneg.mpr (by
        simpa only [div_one] using one_div_le_one_div_of_le (by norm_num) hp1)
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := ν.restrict s) (Fact.out : 1 ≤ p) hm
  rw [ENNReal.toReal_one, div_one, Measure.restrict_apply_univ] at h1
  have h2 : eLpNorm h 1 (ν.restrict s) ≤ ν s ^ (1 - 1 / p.toReal) * ‖h‖ₑ := by
    rw [mul_comm, Lp.eNorm_def]
    exact h1.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
  have h3 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hpow hs) eNorm_ne_top) h2
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eNorm,
    eLpNorm_one_eq_lintegral_eNorm, ← integral_norm_eq_lintegral_eNorm hm] at h3

/-- A joint representative of an integrable function with values in `Lᵖ` is integrable on the
product of the parameter space and a set of finite measure. -/
private theorem integrable_prod_restrict [SFinite μ] [SFinite ν] {G : α → Lp E p ν}
    (hG : Integrable G μ) {g : α × β → E} (hg : AEStronglyMeasurable g (μ.prod ν))
    (hsec : ∀ᵐ t ∂μ, (fun x ↦ g (t, x)) =ᵐ[ν] G t) {s : Set β} (hs : ν s ≠ ∞) :
    Integrable g (μ.prod (ν.restrict s)) := by
  have hm : AEStronglyMeasurable g (μ.prod (ν.restrict s)) := by
    have he : μ.prod (ν.restrict s) = (μ.prod ν).restrict (Set.univ ×ˢ s) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [he]
    exact hg.restrict
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [hsec] with t ht
    exact (integrableOn_Lp_of_measure_ne_top (G t) Fact.out hs).congr (ae_restrict_of_ae ht.symm)
  · refine (hG.norm.const_mul ((ν s).toReal ^ (1 - 1 / p.toReal))).mono'
      hm.norm.integral_prod_right' ?_
    filter_upwards [hsec] with t ht
    have he : ∫ x in s, ‖g (t, x)‖ ∂ν = ∫ x in s, ‖G t x‖ ∂ν :=
      integral_congr_ae (ae_restrict_of_ae (ht.mono fun x hx ↦ congrArg norm hx))
    rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _), he]
    exact setIntegral_norm_le (G t) hs

variable [SFinite μ] [SigmaFinite ν]

/-- Let `G` be an integrable function on an s-finite measure space `(α, μ)` with values in
`Lᵖ(ν; E)`, `1 ≤ p ≤ ∞`, `ν` σ-finite, and `g` a joint representative of `G`: a function on
`α × β`, almost everywhere strongly measurable for the product measure, whose section `g(t, ·)`
represents `G t` for almost every `t`. Then for almost every `x` the section `t ↦ g(t, x)` is
integrable. -/
theorem ae_integrable_section {G : α → Lp E p ν} (hG : Integrable G μ) {g : α × β → E}
    (hg : AEStronglyMeasurable g (μ.prod ν)) (hsec : ∀ᵐ t ∂μ, (fun x ↦ g (t, x)) =ᵐ[ν] G t) :
    ∀ᵐ x ∂ν, Integrable (fun t ↦ g (t, x)) μ := by
  have h (n : ℕ) : ∀ᵐ x ∂ν, x ∈ spanningSets ν n → Integrable (fun t ↦ g (t, x)) μ :=
    (ae_restrict_iff' (measurableSet_spanningSets ν n)).mp
      (integrable_prod_restrict hG hg hsec (measure_spanningSets_lt_top ν n).ne).prod_left_ae
  filter_upwards [ae_all_iff.2 h] with x hx
  exact hx _ (mem_spanningSetsIndex ν x)

variable [NormedSpace ℝ E]

/-- The integral over a set `s` of finite measure as a continuous linear map on `Lᵖ(ν; E)`,
`1 ≤ p ≤ ∞`. -/
private def setIntegralCLM {s : Set β} (hs : ν s ≠ ∞) : Lp E p ν →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ x in s, h x ∂ν
      map_add' := fun h₁ h₂ ↦ by
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add h₁ h₂))]
        exact integral_add (integrableOn_Lp_of_measure_ne_top h₁ Fact.out hs)
          (integrableOn_Lp_of_measure_ne_top h₂ Fact.out hs)
      map_smul' := fun c h ↦ by
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c h))]
        exact integral_smul c _ }
    ((ν s).toReal ^ (1 - 1 / p.toReal)) fun h ↦
      (norm_integral_le_integral_norm _).trans (setIntegral_norm_le h hs)

/-- **Evaluation of a Bochner integral with values in `Lᵖ`.** Let `G` be an integrable function
on an s-finite measure space `(α, μ)` with values in `Lᵖ(ν; E)`, `1 ≤ p ≤ ∞`, `ν` σ-finite, `E`
a Banach space, and `g` a joint representative of `G`: a function on `α × β`, almost everywhere
strongly measurable for the product measure, whose section `g(t, ·)` represents `G t` for almost
every `t`. Then the Bochner integral `∫ G dμ`, an element of `Lᵖ(ν; E)`, is almost everywhere the
function `x ↦ ∫ g(t, x) dμ(t)`. Almost every one of these integrals converges absolutely
(`ae_integrable_section`). `PDE.Analysis.convolutionL2CLM_ae_eq` of the PDE library is the case
of the convolution of a real function in `L²` with an integrable kernel.

Why it matters: it is the general step of `fourier_levyIntegral`. An integral of `L²` functions
is evaluated at almost every point by integrating a joint representative.
Proof idea: the integral over a set of finite measure is a continuous linear map on `Lᵖ`, so it
commutes with the Bochner integral. On the product with such a set the representative is
integrable and Fubini exchanges the integrals. Two functions with the same integrals over the
sets of finite measure agree almost everywhere. -/
theorem coeFn_integral_ae_eq [CompleteSpace E] {G : α → Lp E p ν} (hG : Integrable G μ)
    {g : α × β → E} (hg : AEStronglyMeasurable g (μ.prod ν))
    (hsec : ∀ᵐ t ∂μ, (fun x ↦ g (t, x)) =ᵐ[ν] G t) :
    (∫ t, G t ∂μ : Lp E p ν) =ᵐ[ν] fun x ↦ ∫ t, g (t, x) ∂μ := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hs ↦ integrableOn_Lp_of_measure_ne_top _ Fact.out hs.ne)
    (fun s _ hs ↦ (integrable_prod_restrict hG hg hsec hs.ne).integral_prod_right)
    fun s _ hs ↦ ?_
  calc ∫ x in s, (∫ t, G t ∂μ : Lp E p ν) x ∂ν
      = ∫ t, ∫ x in s, G t x ∂ν ∂μ := ((setIntegralCLM hs.ne).integral_comp_comm hG).symm
    _ = ∫ t, ∫ x in s, g (t, x) ∂ν ∂μ :=
        integral_congr_ae (hsec.mono fun t ht ↦ integral_congr_ae (ae_restrict_of_ae ht.symm))
    _ = ∫ x in s, ∫ t, g (t, x) ∂μ ∂ν :=
        integral_integral_swap (integrable_prod_restrict hG hg hsec hs.ne)

end Evaluation

/-! ### The symbol of a Lévy kernel -/

/-- The symbol of the singular integral of a kernel `k` on `ℝ³`:
`m(ξ) = ∫ k(z) (1 - cos (2π z·ξ)) dz`. It is a Bochner integral, hence zero by convention at a
frequency at which the integrand is not integrable. For a kernel with integrable Lévy weight the
integrand is integrable at every frequency (`integrable_mul_one_sub_cos`). -/
def levySymbol (k : ℝ^3 → ℝ) (ξ : ℝ^3) : ℝ :=
  ∫ z, k z * (1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ))

/-- `1 - cos (2π z·ξ) ≤ (2 + 2π² |ξ|²) min(1, |z|²)` for all `z`, `ξ` in a real inner product
space. -/
theorem one_sub_cos_inner_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (ξ z : X) :
    1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ) ≤
      (2 + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * min 1 (‖z‖ ^ 2) := by
  have hc : 1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ) ≤ 2 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * ⟪z, ξ⟫_ℝ)]
  have hq : 1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ) ≤ 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖z‖ ^ 2 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ⟪z, ξ⟫_ℝ)
    have h2 : ⟪z, ξ⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 * ‖ξ‖ ^ 2 :=
      calc ⟪z, ξ⟫_ℝ ^ 2 = |⟪z, ξ⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖z‖ * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z ξ) 2
        _ = ‖z‖ ^ 2 * ‖ξ‖ ^ 2 := mul_pow _ _ _
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2)
    linarith
  have h0 : (0 : ℝ) ≤ 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
  rcases le_total 1 (‖z‖ ^ 2) with hz | hz
  · rw [min_eq_left hz, mul_one]
    linarith
  · rw [min_eq_right hz]
    linarith [sq_nonneg ‖z‖]

/-- `|k(z) (1 - cos (2π z·ξ))| ≤ (2 + 2π² |ξ|²) |w(z)|` with `w(z) = k(z) min(1, |z|²)` the Lévy
weight of the kernel `k`, for every kernel and all `z`, `ξ`. -/
theorem norm_mul_one_sub_cos_le (k : ℝ^3 → ℝ) (ξ z : ℝ^3) :
    ‖k z * (1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ))‖ ≤
      (2 + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖levyWeight k z‖ := by
  have h0 : 0 ≤ 1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ) := sub_nonneg.mpr (Real.cos_le_one _)
  calc ‖k z * (1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ))‖
      = ‖k z‖ * (1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ)) := by
        rw [norm_mul, Real.norm_of_nonneg h0]
    _ ≤ ‖k z‖ * ((2 + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * min 1 (‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (one_sub_cos_inner_le ξ z) (norm_nonneg _)
    _ = (2 + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖levyWeight k z‖ := by
        rw [levyWeight, norm_mul, Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg ‖z‖))]
        ring

/-- For a kernel with integrable Lévy weight the integral that defines the symbol converges
absolutely, at every frequency.

Why it matters: for a Lévy kernel the symbol is an absolutely convergent integral at every
frequency, so no value of it rests on the convention of the Bochner integral.
Proof idea: `|k(z) (1 - cos (2π z·ξ))| ≤ (2 + 2π² |ξ|²) |w(z)|` with `w` the Lévy weight
(`norm_mul_one_sub_cos_le`). -/
theorem integrable_mul_one_sub_cos {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k)) (ξ : ℝ^3) :
    Integrable fun z ↦ k z * (1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ)) := by
  have hc : Continuous fun z : ℝ^3 ↦ 1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ) := by fun_prop
  exact (hk.norm.const_mul (2 + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2)).mono'
    ((aestronglyMeasurable_of_levyWeight hk).mul hc.aestronglyMeasurable)
    (Eventually.of_forall (norm_mul_one_sub_cos_le k ξ))

/-- The symbol of a kernel with integrable Lévy weight `w` grows at most quadratically:
`|m(ξ)| ≤ (2 + 2π² |ξ|²) ∫ |w|`, at every frequency `ξ`.

Why it matters: the symbol of a Lévy kernel grows at most like the symbol of the Laplacian.
Proof idea: the pointwise bound `norm_mul_one_sub_cos_le`, integrated over the jumps. -/
theorem abs_levySymbol_le {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k)) (ξ : ℝ^3) :
    |levySymbol k ξ| ≤ (2 + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ∫ z, ‖levyWeight k z‖ := by
  have h := norm_integral_le_of_norm_le (hk.norm.const_mul (2 + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2))
    (Eventually.of_forall (norm_mul_one_sub_cos_le k ξ))
  rwa [integral_const_mul] at h

/-- The symbol of a kernel with integrable Lévy weight is continuous.

Why it matters: the multiplier of a Lévy kernel is a continuous function of the frequency, as
the symbol `|ξ|^{2s}` of the fractional Laplacian is.
Proof idea: dominated convergence. The bound `norm_mul_one_sub_cos_le` is uniform for the
frequencies in a ball. -/
theorem continuous_levySymbol {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k)) :
    Continuous (levySymbol k) := by
  refine continuous_iff_continuousAt.mpr fun ξ₀ ↦ ?_
  change ContinuousAt (fun ξ ↦ ∫ z, k z * (1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ))) ξ₀
  refine continuousAt_of_dominated
    (bound := fun z ↦ (2 + 2 * Real.pi ^ 2 * (‖ξ₀‖ + 1) ^ 2) * ‖levyWeight k z‖)
    (Eventually.of_forall fun ξ ↦ (integrable_mul_one_sub_cos hk ξ).aestronglyMeasurable) ?_
    (hk.norm.const_mul _) (Eventually.of_forall fun z ↦ Continuous.continuousAt (by fun_prop))
  filter_upwards [Metric.ball_mem_nhds ξ₀ one_pos] with ξ hξ
  refine Eventually.of_forall fun z ↦ (norm_mul_one_sub_cos_le k ξ z).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h1 : ‖ξ‖ ≤ ‖ξ₀‖ + 1 := by
    have h := norm_sub_norm_le ξ ξ₀
    rw [Metric.mem_ball, dist_eq_norm] at hξ
    linarith
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg ξ) h1 2)
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2)
  linarith

/-- The symbol vanishes at the zero frequency, for every kernel. -/
@[simp] theorem levySymbol_zero (k : ℝ^3 → ℝ) : levySymbol k 0 = 0 := by
  simp [levySymbol]

/-- The symbol is even, for every kernel. -/
theorem levySymbol_neg (k : ℝ^3 → ℝ) (ξ : ℝ^3) : levySymbol k (-ξ) = levySymbol k ξ := by
  simp only [levySymbol, inner_neg_right, mul_neg, Real.cos_neg]

/-- The symbol of a nonnegative kernel is nonnegative. -/
theorem levySymbol_nonneg {k : ℝ^3 → ℝ} (hk0 : ∀ z, 0 ≤ k z) (ξ : ℝ^3) : 0 ≤ levySymbol k ξ :=
  integral_nonneg fun z ↦ mul_nonneg (hk0 z) (sub_nonneg.mpr (Real.cos_le_one _))

/-- The symbol of the kernel `|z|^{-(3 + 2s)}` is `(J/2) |ξ|^{2s}` with `J = gagJ 3 s e`, for
`s > 0` and a unit vector `e` of `ℝ³`: `integral_fracKernel_mul_one_sub_cos`. For `0 < s < 1` the
kernel has integrable Lévy weight (`integrable_levyWeight_fracKernel`) and `J > 0`
(`gagJ_div_two_pos`). For `s ≥ 1` and `ξ ≠ 0` the integrand is not integrable on paper, and then
both sides are zero by the convention of the Bochner integral.

Why it matters: it gives the symbol of the fractional Laplacian of this folder,
`(J/2) |ξ|^{2s}`.
Proof idea: by the definition of `levySymbol` it is `integral_fracKernel_mul_one_sub_cos` of
`NavierStokes/Hypo/FourierSymbol.lean`. -/
theorem levySymbol_fracKernel {s : ℝ} (hs : 0 < s) {e : ℝ^3} (he : ‖e‖ = 1) (ξ : ℝ^3) :
    levySymbol (fracKernel s) ξ = gagJ 3 s e / 2 * ‖ξ‖ ^ (2 * s) :=
  integral_fracKernel_mul_one_sub_cos hs he ξ

/-! ### The Fourier transform of the singular integral -/

section Fourier

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `2 - e^{2πit} - e^{-2πit} = 2 (1 - cos (2πt))`. -/
private theorem two_sub_fourierChar (t : ℝ) :
    (2 : ℂ) - (𝐞 t : ℂ) - (𝐞 (-t) : ℂ) = ((2 * (1 - Real.cos (2 * Real.pi * t)) : ℝ) : ℂ) := by
  rw [Real.fourierChar_apply, Real.fourierChar_apply]
  push_cast
  rw [Complex.cos]
  ring_nf

/-- The Fourier transform on `L²` commutes with real scalars. -/
private theorem fourier_real_smul (c : ℝ) (w : L2Space F) :
    (𝓕 (c • w) : L2Space F) = c • (𝓕 w : L2Space F) :=
  map_real_smul (Lp.fourierTransformₗᵢ ℝ^3 F) (Lp.fourierTransformₗᵢ ℝ^3 F).continuous c w

/-- **The Fourier transform of the integrand of the singular integral.** For every kernel `k`,
every `u` in `L²(ℝ³; F)`, `F` a complex Hilbert space, and every jump `z`: the Fourier transform
of `½ k(z) (2u - u(· + z) - u(· - z))` is almost everywhere `ξ ↦ k(z) (1 - cos (2π z·ξ)) 𝓕u(ξ)`. -/
theorem fourier_levyIntegrand (k : ℝ^3 → ℝ) (u : L2Space F) (z : ℝ^3) :
    (𝓕 (levyIntegrand k u z) : L2Space F) =ᵐ[volume] fun ξ ↦
      ((k z * (1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ)) : ℝ) : ℂ) • (𝓕 u : L2Space F) ξ := by
  have h1 : (𝓕 (translation z u) : L2Space F) = charMulL2 z (𝓕 u) :=
    (congrArg _ (translation_eq_translateL2 z u)).trans (fourier_translateL2 z u)
  have h2 : (𝓕 (translation (-z) u) : L2Space F) = charMulL2 (-z) (𝓕 u) :=
    (congrArg _ (translation_eq_translateL2 (-z) u)).trans (fourier_translateL2 (-z) u)
  have hF : (𝓕 (levyIntegrand k u z) : L2Space F) =
      (k z / 2) • (((𝓕 u : L2Space F) - charMulL2 z (𝓕 u)) +
        ((𝓕 u : L2Space F) - charMulL2 (-z) (𝓕 u))) := by
    rw [levyIntegrand, fourier_real_smul, FourierTransform.fourier_add,
      FourierTransform.fourier_sub, FourierTransform.fourier_sub, h1, h2]
  rw [hF]
  filter_upwards [Lp.coeFn_smul (k z / 2) (((𝓕 u : L2Space F) - charMulL2 z (𝓕 u)) +
      ((𝓕 u : L2Space F) - charMulL2 (-z) (𝓕 u))),
    Lp.coeFn_add ((𝓕 u : L2Space F) - charMulL2 z (𝓕 u))
      ((𝓕 u : L2Space F) - charMulL2 (-z) (𝓕 u)),
    Lp.coeFn_sub (𝓕 u : L2Space F) (charMulL2 z (𝓕 u)),
    Lp.coeFn_sub (𝓕 u : L2Space F) (charMulL2 (-z) (𝓕 u)),
    coeFn_charMulL2 z (𝓕 u : L2Space F), coeFn_charMulL2 (-z) (𝓕 u : L2Space F)]
    with ξ h3 h4 h5 h6 h7 h8
  rw [h3, Pi.smul_apply, h4, Pi.add_apply, h5, h6, Pi.sub_apply, Pi.sub_apply, h7, h8,
    fourierCharFn_apply, fourierCharFn_apply, inner_neg_left]
  have hv : ((𝓕 u : L2Space F) ξ - (𝐞 ⟪z, ξ⟫_ℝ : ℂ) • (𝓕 u : L2Space F) ξ) +
      ((𝓕 u : L2Space F) ξ - (𝐞 (-⟪z, ξ⟫_ℝ) : ℂ) • (𝓕 u : L2Space F) ξ) =
      ((2 * (1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ)) : ℝ) : ℂ) • (𝓕 u : L2Space F) ξ := by
    rw [← two_sub_fourierChar, sub_smul, sub_smul, two_smul]
    abel
  rw [hv, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- For a jump `z ≠ 0`, almost every frequency `ξ` has `cos (2π z·ξ) ≠ 1`. -/
private theorem ae_cos_inner_ne_one {z : ℝ^3} (hz : z ≠ 0) :
    ∀ᵐ ξ : ℝ^3, Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ) ≠ 1 := by
  have hs : MeasurableSet {t : ℝ | Real.cos (2 * Real.pi * t) ≠ 1} :=
    (measurableSet_eq_fun (by fun_prop : Measurable fun t : ℝ ↦ Real.cos (2 * Real.pi * t))
      measurable_const).compl
  have hL : Function.Surjective (innerₛₗ ℝ z : ℝ^3 →ₗ[ℝ] ℝ) := fun t ↦
    ⟨(t / ‖z‖ ^ 2) • z, by
      rw [innerₛₗ_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))]⟩
  refine (ae_comp_linearMap_mem_iff (innerₛₗ ℝ z : ℝ^3 →ₗ[ℝ] ℝ) volume volume hL hs).mpr ?_
  rw [ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_)
    ((Set.countable_range (fun n : ℤ ↦ (n : ℝ))).measure_zero volume)
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (not_not.mp ht)
  exact ⟨n, mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by linarith)⟩

/-- The second difference `2u - u(· + z) - u(· - z)` of a nonzero `u` in `L²(ℝ³; F)`, `F` a
complex Hilbert space, at a jump `z ≠ 0` is not zero. It is written as the sum of the two first
differences, as in `levyIntegrand`. -/
theorem secondDifference_ne_zero {u : L2Space F} (hu : u ≠ 0) {z : ℝ^3} (hz : z ≠ 0) :
    (u - translation z u) + (u - translation (-z) u) ≠ 0 := by
  intro h
  have h0 : (𝓕 (levyIntegrand (fun _ ↦ 2) u z) : L2Space F) = 0 := by
    rw [levyIntegrand, h, smul_zero]
    exact map_zero (Lp.fourierTransformₗᵢ ℝ^3 F)
  have h1 := fourier_levyIntegrand (fun _ ↦ 2) u z
  rw [h0] at h1
  refine hu ((Lp.fourierTransformₗᵢ ℝ^3 F).map_eq_zero_iff.mp (Lp.eq_zero_iff_ae_eq_zero.mpr ?_))
  filter_upwards [h1, Lp.coeFn_zero F 2 (volume : Measure ℝ^3), ae_cos_inner_ne_one hz]
    with ξ h2 h3 h4
  rw [h3] at h2
  rcases smul_eq_zero.mp h2.symm with h5 | h5
  · exact absurd (by linarith [Complex.ofReal_eq_zero.mp h5]) h4
  · exact h5

/-- If the integrand of the singular integral of a kernel `k` at some `u ≠ 0` of `L²(ℝ³; F)`,
`F` a complex Hilbert space, is integrable, the kernel is almost everywhere strongly measurable.
(At `u = 0` the integrand is zero for every kernel.)

Why it matters: `fourier_levyIntegral` needs no hypothesis on the kernel. The hypothesis on `u`
gives the measurability that the evaluation of the Bochner integral uses.
Proof idea: for `z ≠ 0` the second difference `D` of `u` is not zero
(`secondDifference_ne_zero`), and `k(z) = 2 Re ⟨D, ℓ⟩ / ‖D‖²` with `ℓ` the integrand at `z`. Both
`D` and `ℓ` are measurable functions of `z`. -/
theorem aestronglyMeasurable_of_integrable_levyIntegrand {k : ℝ^3 → ℝ} {u : L2Space F}
    (hu0 : u ≠ 0) (hu : Integrable (levyIntegrand k u)) : AEStronglyMeasurable k volume := by
  have hD : Continuous fun z : ℝ^3 ↦ (u - translation z u) + (u - translation (-z) u) :=
    (continuous_const.sub (translation_continuous u)).add
      (continuous_const.sub ((translation_continuous u).comp continuous_neg))
  have hm : AEStronglyMeasurable (fun z : ℝ^3 ↦
      2 * RCLike.re ⟪(u - translation z u) + (u - translation (-z) u), levyIntegrand k u z⟫_ℂ /
        ‖(u - translation z u) + (u - translation (-z) u)‖ ^ 2) volume :=
    (((hD.aestronglyMeasurable.inner hu.aestronglyMeasurable).re.const_mul 2).aemeasurable.div
      (hD.norm.pow 2).aemeasurable).aestronglyMeasurable
  refine hm.congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ^3))] with z hz
  have hn : ‖(u - translation z u) + (u - translation (-z) u)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (secondDifference_ne_zero hu0 hz)
  have hi := map_real_smul (innerSL ℂ ((u - translation z u) + (u - translation (-z) u)))
    (innerSL ℂ ((u - translation z u) + (u - translation (-z) u))).continuous (k z / 2)
    ((u - translation z u) + (u - translation (-z) u))
  rw [innerSL_apply_apply, innerSL_apply_apply] at hi
  rw [levyIntegrand, hi, RCLike.smul_re, inner_self_eq_norm_sq]
  field_simp

/-- The Fourier transforms of the integrands are integrable in `L²` when the integrands are. -/
private theorem integrable_fourier_levyIntegrand {k : ℝ^3 → ℝ} {u : L2Space F}
    (hu : Integrable (levyIntegrand k u)) :
    Integrable fun z ↦ (𝓕 (levyIntegrand k u z) : L2Space F) :=
  (Lp.fourierTransformₗᵢ ℝ^3 F).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hu

omit [CompleteSpace F] in
/-- The function `(z, ξ) ↦ k(z) (1 - cos (2π z·ξ)) w(ξ)` is almost everywhere strongly
measurable on the product, for an almost everywhere strongly measurable kernel `k`. -/
private theorem aestronglyMeasurable_symbol_smul {k : ℝ^3 → ℝ}
    (hk : AEStronglyMeasurable k volume) (w : L2Space F) :
    AEStronglyMeasurable (fun p : ℝ^3 × ℝ^3 ↦
      ((k p.1 * (1 - Real.cos (2 * Real.pi * ⟪p.1, p.2⟫_ℝ)) : ℝ) : ℂ) • w p.2)
      ((volume : Measure ℝ^3).prod (volume : Measure ℝ^3)) := by
  have hc : Continuous fun p : ℝ^3 × ℝ^3 ↦ 1 - Real.cos (2 * Real.pi * ⟪p.1, p.2⟫_ℝ) := by
    fun_prop
  exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
    (hk.comp_fst.mul hc.aestronglyMeasurable)).smul (Lp.aestronglyMeasurable w).comp_snd

/-- **The singular integral of a Lévy kernel is a Fourier multiplier.** For every kernel `k` on
`ℝ³`, every complex Hilbert space `F` and every `u` in `L²(ℝ³; F)` such that the integrand of the
singular integral `𝓛u = ½ ∫ k(z) (2u - u(· + z) - u(· - z)) dz` is integrable in `L²`:

`𝓕(𝓛u)(ξ) = m(ξ) 𝓕u(ξ)` for almost every `ξ`,

with `m = levySymbol k`, that is `m(ξ) = ∫ k(z) (1 - cos (2π z·ξ)) dz`, and `𝓕` the Fourier
transform of Mathlib on `L²`. This is an identity for the operator. There is no separate hypothesis
on the kernel: for `u ≠ 0` the hypothesis on `u` makes it almost everywhere measurable
(`aestronglyMeasurable_of_integrable_levyIntegrand`) and, on paper, forces the Lévy condition
`∫ |k(z)| min(1, |z|²) dz < ∞`; for `u = 0` the identity reads `0 = 0`. The integral `m(ξ)`
converges absolutely at almost every `ξ` with `𝓕u(ξ) ≠ 0` (`ae_integrable_mul_one_sub_cos`), and
at every `ξ` when the Lévy weight of `k` is integrable (`integrable_mul_one_sub_cos`); at a
frequency where it does not, `m(ξ)` is zero by the convention of the Bochner integral. The
hypothesis on `u` holds for
the class of a smooth field all of whose derivatives are square integrable when the Lévy weight of
`k` is integrable (`levyIntegrand_integrable`). When it fails, `𝓛u` is zero by the convention of the
Bochner integral and the identity is not claimed.

Why it matters: it identifies the singular integral with a Fourier multiplier as an operator,
for every kernel at once. The fractional Laplacian of this folder and the other jump operators
are its cases.
Proof idea: the Fourier transform commutes with the Bochner integral. The Fourier transform of
the integrand at the jump `z` is `k(z) (1 - cos (2π z·ξ)) 𝓕u` (`fourier_levyIntegrand`), and
`coeFn_integral_ae_eq` evaluates the Bochner integral at almost every frequency. -/
@[answers unforced : lemma]
theorem fourier_levyIntegral (k : ℝ^3 → ℝ) {u : L2Space F}
    (hu : Integrable (levyIntegrand k u)) :
    (𝓕 (levyIntegral k u) : L2Space F) =ᵐ[volume]
      fun ξ ↦ (levySymbol k ξ : ℂ) • (𝓕 u : L2Space F) ξ := by
  -- the Fourier transform commutes with the Bochner integral
  have hI : (𝓕 (levyIntegral k u) : L2Space F) = ∫ z, (𝓕 (levyIntegrand k u z) : L2Space F) :=
    ((Lp.fourierTransformₗᵢ ℝ^3 F).toLinearIsometry.integral_comp_comm (levyIntegrand k u)).symm
  -- at `u = 0` both sides vanish; at `u ≠ 0` the kernel is measurable
  rcases eq_or_ne u 0 with rfl | hu0
  · have h0 (z : ℝ^3) : (𝓕 (levyIntegrand k (0 : L2Space F) z) : L2Space F) = 0 := by
      rw [levyIntegrand, map_zero, map_zero, sub_zero, add_zero, smul_zero]
      exact map_zero (Lp.fourierTransformₗᵢ ℝ^3 F)
    have hz : (𝓕 (0 : L2Space F) : L2Space F) = 0 := map_zero (Lp.fourierTransformₗᵢ ℝ^3 F)
    rw [hI, hz]
    simp only [h0, integral_zero]
    filter_upwards [Lp.coeFn_zero F 2 (volume : Measure ℝ^3)] with ξ hξ
    rw [hξ, Pi.zero_apply, smul_zero]
  · rw [hI]
    -- evaluate the Bochner integral at almost every frequency with the joint representative
    -- `(z, ξ) ↦ k(z) (1 - cos (2π z·ξ)) 𝓕u(ξ)`
    refine (coeFn_integral_ae_eq (integrable_fourier_levyIntegrand hu)
      (aestronglyMeasurable_symbol_smul (aestronglyMeasurable_of_integrable_levyIntegrand hu0 hu)
        (𝓕 u : L2Space F))
      (Eventually.of_forall fun z ↦ (fourier_levyIntegrand k u z).symm)).trans
      (Eventually.of_forall fun ξ ↦ ?_)
    -- the integral of the values is the symbol times `𝓕u(ξ)`
    change ∫ z, ((k z * (1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ)) : ℝ) : ℂ) • (𝓕 u : L2Space F) ξ =
      (levySymbol k ξ : ℂ) • (𝓕 u : L2Space F) ξ
    rw [levySymbol, integral_smul_const, integral_complex_ofReal]

-- For complex functions the scalar multiplication by the symbol is the product.
example (k : ℝ^3 → ℝ) {u : L2Space ℂ} (hu : Integrable (levyIntegrand k u)) :
    (𝓕 (levyIntegral k u) : L2Space ℂ) =ᵐ[volume]
      fun ξ ↦ (levySymbol k ξ : ℂ) * (𝓕 u : L2Space ℂ) ξ :=
  fourier_levyIntegral k hu

/-- For every kernel `k` and every `u` in `L²(ℝ³; F)`, `F` a complex Hilbert space, such that the
integrand of the singular integral at `u` is integrable: at almost every frequency `ξ` with
`𝓕u(ξ) ≠ 0` the integral `∫ k(z) (1 - cos (2π z·ξ)) dz` that defines the symbol converges
absolutely.

Why it matters: the identity of `fourier_levyIntegral` has content at the frequencies with
`𝓕u(ξ) ≠ 0`. At almost every one of them the symbol is an absolutely convergent integral, with
no hypothesis on the kernel.
Proof idea: `ae_integrable_section` for the Fourier transforms of the integrands. At such a
frequency the function `z ↦ k(z) (1 - cos (2π z·ξ)) 𝓕u(ξ)` is integrable exactly when its scalar
factor is. -/
theorem ae_integrable_mul_one_sub_cos (k : ℝ^3 → ℝ) {u : L2Space F}
    (hu : Integrable (levyIntegrand k u)) :
    ∀ᵐ ξ, (𝓕 u : L2Space F) ξ ≠ 0 →
      Integrable fun z ↦ k z * (1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ)) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · have hz : (𝓕 (0 : L2Space F) : L2Space F) = 0 := map_zero (Lp.fourierTransformₗᵢ ℝ^3 F)
    rw [hz]
    filter_upwards [Lp.coeFn_zero F 2 (volume : Measure ℝ^3)] with ξ hξ h
    exact absurd hξ h
  · filter_upwards [ae_integrable_section (integrable_fourier_levyIntegrand hu)
      (aestronglyMeasurable_symbol_smul (aestronglyMeasurable_of_integrable_levyIntegrand hu0 hu)
        (𝓕 u : L2Space F))
      (Eventually.of_forall fun z ↦ (fourier_levyIntegrand k u z).symm)] with ξ hξ h
    exact ((integrable_smul_const h).mp hξ).re.congr
      (Eventually.of_forall fun z ↦ Complex.ofReal_re _)

/-- **The sesquilinear form of the singular integral on the Fourier side.** For every kernel
`k`, every `u` in `L²(ℝ³; F)`, `F` a complex Hilbert space, such that the integrand of `𝓛u` is
integrable, and every `v` in `L²(ℝ³; F)`: `⟨v, 𝓛u⟩ = ∫ m(ξ) ⟨𝓕v(ξ), 𝓕u(ξ)⟩ dξ` with
`m = levySymbol k`. The integrand is integrable (`integrable_levySymbol_mul_inner`).

Why it matters: it is the sesquilinear form of the multiplier `m`, for every `v` in `L²`. The
bilinear and the quadratic form for fields with real values follow from it.
Proof idea: Plancherel (`Lp.inner_fourier_eq` of Mathlib) and `fourier_levyIntegral`. -/
theorem inner_levyIntegral_fourier (k : ℝ^3 → ℝ) {u : L2Space F}
    (hu : Integrable (levyIntegrand k u)) (v : L2Space F) :
    ⟪v, levyIntegral k u⟫_ℂ =
      ∫ ξ, (levySymbol k ξ : ℂ) * ⟪(𝓕 v : L2Space F) ξ, (𝓕 u : L2Space F) ξ⟫_ℂ := by
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourier_levyIntegral k hu] with ξ hξ
  rw [hξ, inner_smul_right]

/-- For every kernel `k`, every `u` in `L²(ℝ³; F)`, `F` a complex Hilbert space, such that the
integrand of the singular integral at `u` is integrable, and every `v` in `L²(ℝ³; F)`: the
function `ξ ↦ m(ξ) ⟨𝓕v(ξ), 𝓕u(ξ)⟩` is integrable, with `m = levySymbol k`. -/
theorem integrable_levySymbol_mul_inner (k : ℝ^3 → ℝ) {u : L2Space F}
    (hu : Integrable (levyIntegrand k u)) (v : L2Space F) :
    Integrable fun ξ ↦
      (levySymbol k ξ : ℂ) * ⟪(𝓕 v : L2Space F) ξ, (𝓕 u : L2Space F) ξ⟫_ℂ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (𝓕 v : L2Space F) (𝓕 (levyIntegral k u))).congr ?_
  filter_upwards [fourier_levyIntegral k hu] with ξ hξ
  rw [hξ, inner_smul_right]

end Fourier

/-! ### Continuous linear maps and components -/

section Components

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Postcomposition with a continuous linear map commutes with the integrand of the singular
integral, for every kernel, every `u` in `L²` and every jump. -/
theorem compLpL_levyIntegrand (L : V →L[ℝ] W) (k : ℝ^3 → ℝ) (u : L2Space V) (z : ℝ^3) :
    L.compLpL 2 volume (levyIntegrand k u z) = levyIntegrand k (L.compLpL 2 volume u) z := by
  rw [levyIntegrand, levyIntegrand, map_smul, map_add, map_sub, map_sub, compLpL_translation,
    compLpL_translation]

/-- If the integrand of the singular integral at `u` is integrable, so is the integrand at
`L ∘ u`, for every continuous linear map `L`. -/
theorem integrable_levyIntegrand_compLpL (L : V →L[ℝ] W) {k : ℝ^3 → ℝ} {u : L2Space V}
    (hu : Integrable (levyIntegrand k u)) :
    Integrable (levyIntegrand k (L.compLpL 2 volume u)) :=
  ((L.compLpL 2 volume).integrable_comp hu).congr
    (Eventually.of_forall (compLpL_levyIntegrand L k u))

/-- Postcomposition with a continuous linear map `L` between Banach spaces commutes with the
singular integral: `L ∘ 𝓛u = 𝓛(L ∘ u)` when the integrand of `𝓛u` is integrable. Without that
hypothesis the left side is zero by convention and the right side need not be. -/
theorem compLpL_levyIntegral [CompleteSpace V] [CompleteSpace W] (L : V →L[ℝ] W) {k : ℝ^3 → ℝ}
    {u : L2Space V} (hu : Integrable (levyIntegrand k u)) :
    L.compLpL 2 volume (levyIntegral k u) = levyIntegral k (L.compLpL 2 volume u) := by
  rw [levyIntegral, levyIntegral, ← (L.compLpL 2 volume).integral_comp_comm hu]
  simp only [compLpL_levyIntegrand]

/-- **The singular integral of a field with real values is a Fourier multiplier.** For every
kernel `k`, every `u` in `L²(ℝ³; V)`, `V` a real Banach space, such that the integrand of `𝓛u` is
integrable, and every continuous real-linear map `L` from `V` to a complex Hilbert space `F`:
`𝓕(L ∘ 𝓛u)(ξ) = m(ξ) 𝓕(L ∘ u)(ξ)` for almost every `ξ`, with `m = levySymbol k`.

Why it matters: the Fourier transform of Mathlib on `L²` needs complex values. This form
applies to fields with real values, observed through a real-linear map.
Proof idea: `compLpL_levyIntegral` moves the map inside the singular integral, and
`fourier_levyIntegral` applies to `L ∘ u`, whose integrand is integrable
(`integrable_levyIntegrand_compLpL`). -/
theorem fourier_compLpL_levyIntegral {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [CompleteSpace V] (L : V →L[ℝ] F) (k : ℝ^3 → ℝ) {u : L2Space V}
    (hu : Integrable (levyIntegrand k u)) :
    (𝓕 (L.compLpL 2 volume (levyIntegral k u)) : L2Space F) =ᵐ[volume]
      fun ξ ↦ (levySymbol k ξ : ℂ) • (𝓕 (L.compLpL 2 volume u) : L2Space F) ξ := by
  rw [compLpL_levyIntegral L hu]
  exact fourier_levyIntegral k (integrable_levyIntegrand_compLpL L hu)

variable {ι : Type*} [Fintype ι]

/-- If the integrand of the singular integral at a field `u` with values in a Euclidean space is
integrable, so is the integrand at each component of `u`. -/
theorem integrable_levyIntegrand_componentLp {k : ℝ^3 → ℝ} {u : L2Space (EuclideanSpace ℝ ι)}
    (hu : Integrable (levyIntegrand k u)) (j : ι) :
    Integrable (levyIntegrand k (componentLp j u)) :=
  integrable_levyIntegrand_compLpL _ hu

/-- The components commute with the singular integral: `(𝓛u)ⱼ = 𝓛(uⱼ)` when the integrand of
`𝓛u` is integrable. -/
theorem componentLp_levyIntegral {k : ℝ^3 → ℝ} {u : L2Space (EuclideanSpace ℝ ι)}
    (hu : Integrable (levyIntegrand k u)) (j : ι) :
    componentLp j (levyIntegral k u) = levyIntegral k (componentLp j u) :=
  compLpL_levyIntegral _ hu

/-- **The singular integral is a Fourier multiplier on each component.** For every kernel `k`
and every `u` in `L²(ℝ³; ℝᵐ)` such that the integrand of `𝓛u` is integrable:
`𝓕((𝓛u)ⱼ)(ξ) = m(ξ) 𝓕(uⱼ)(ξ)` for almost every `ξ` and every component `j`, with
`m = levySymbol k`. It is `fourier_compLpL_levyIntegral` for the map `v ↦ (vⱼ : ℂ)`.

Why it matters: it is the form for fields with values in `ℝᵐ`, such as the velocity fields of
this folder, component by component.
Proof idea: `fourier_compLpL_levyIntegral` for the component map, which is real-linear. -/
theorem fourier_componentLp_levyIntegral (k : ℝ^3 → ℝ) {u : L2Space (EuclideanSpace ℝ ι)}
    (hu : Integrable (levyIntegrand k u)) (j : ι) :
    (𝓕 (componentLp j (levyIntegral k u)) : L2Space ℂ) =ᵐ[volume]
      fun ξ ↦ (levySymbol k ξ : ℂ) * (𝓕 (componentLp j u) : L2Space ℂ) ξ :=
  fourier_compLpL_levyIntegral _ k hu

/-- The real inner product of two `L²` fields with values in a Euclidean space is the sum over
the components of the real parts of the complex inner products. -/
theorem inner_eq_sum_re_inner_componentLp (u v : L2Space (EuclideanSpace ℝ ι)) :
    ⟪u, v⟫_ℝ = ∑ j, (⟪componentLp j u, componentLp j v⟫_ℂ).re := by
  have h (j : ι) : (⟪componentLp j u, componentLp j v⟫_ℂ).re =
      (‖componentLp j (u + v)‖ ^ 2 - ‖componentLp j (u - v)‖ ^ 2) / 4 := by
    rw [map_add, map_sub, sq, sq]
    exact re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℂ) _ _
  have hr := re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℝ) u v
  rw [RCLike.re_to_real] at hr
  rw [hr, ← sq, ← sq, norm_sq_eq_sum_componentLp, norm_sq_eq_sum_componentLp,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ (h j).symm

/-- `Re (m ⟨a, b⟩) = m Re (conj a · b)` for a real `m` and complex `a`, `b`. -/
private theorem re_ofReal_mul_inner (m : ℝ) (a b : ℂ) :
    RCLike.re ((m : ℂ) * ⟪a, b⟫_ℂ) = m * (conj a * b).re := by
  simp only [RCLike.inner_apply', RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- `Re (conj a · a) = |a|²` for a complex `a`. -/
private theorem re_conj_mul_self (a : ℂ) : (conj a * a).re = ‖a‖ ^ 2 := by
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- For every kernel `k`, every `u` in `L²(ℝ³; ℝᵐ)` such that the integrand of the singular
integral at `u` is integrable, every `v` in `L²(ℝ³; ℝᵐ)` and every component `j`: the function
`ξ ↦ m(ξ) Re (conj (𝓕vⱼ(ξ)) 𝓕uⱼ(ξ))` is integrable, with `m = levySymbol k`. -/
theorem integrable_levySymbol_mul_re (k : ℝ^3 → ℝ) {u : L2Space (EuclideanSpace ℝ ι)}
    (hu : Integrable (levyIntegrand k u)) (v : L2Space (EuclideanSpace ℝ ι)) (j : ι) :
    Integrable fun ξ ↦ levySymbol k ξ * (conj ((𝓕 (componentLp j v) : L2Space ℂ) ξ) *
      (𝓕 (componentLp j u) : L2Space ℂ) ξ).re :=
  (integrable_levySymbol_mul_inner k (integrable_levyIntegrand_componentLp hu j)
    (componentLp j v)).re.congr (Eventually.of_forall fun _ ↦ re_ofReal_mul_inner _ _ _)

/-- For every kernel `k`, every `u` in `L²(ℝ³; ℝᵐ)` such that the integrand of the singular
integral at `u` is integrable, and every component `j`: the function `ξ ↦ m(ξ) |𝓕uⱼ(ξ)|²` is
integrable, with `m = levySymbol k`. -/
theorem integrable_levySymbol_mul_norm_sq (k : ℝ^3 → ℝ) {u : L2Space (EuclideanSpace ℝ ι)}
    (hu : Integrable (levyIntegrand k u)) (j : ι) :
    Integrable fun ξ ↦ levySymbol k ξ * ‖(𝓕 (componentLp j u) : L2Space ℂ) ξ‖ ^ 2 :=
  (integrable_levySymbol_mul_re k hu u j).congr
    (Eventually.of_forall fun _ ↦ congrArg _ (re_conj_mul_self _))

/-- **The bilinear form of the singular integral on the Fourier side.** For every kernel `k`,
every `u` in `L²(ℝ³; ℝᵐ)` such that the integrand of `𝓛u` is integrable, and every `v` in
`L²(ℝ³; ℝᵐ)`: `⟨v, 𝓛u⟩ = ∑ⱼ ∫ m(ξ) Re (conj (𝓕vⱼ(ξ)) 𝓕uⱼ(ξ)) dξ` with `m = levySymbol k`. Each
integrand is integrable (`integrable_levySymbol_mul_re`).

Why it matters: it is the bilinear form of the multiplier for fields with real values. Only
the integrand at `u` is assumed integrable, not the one at `v`.
Proof idea: the real inner product is the sum of the real parts of the complex inner products
of the components (`inner_eq_sum_re_inner_componentLp`), the components commute with the
singular integral (`componentLp_levyIntegral`), and `inner_levyIntegral_fourier` applies to
each component. -/
theorem inner_levyIntegral_eq_sum_integral (k : ℝ^3 → ℝ) {u : L2Space (EuclideanSpace ℝ ι)}
    (hu : Integrable (levyIntegrand k u)) (v : L2Space (EuclideanSpace ℝ ι)) :
    ⟪v, levyIntegral k u⟫_ℝ =
      ∑ j, ∫ ξ, levySymbol k ξ * (conj ((𝓕 (componentLp j v) : L2Space ℂ) ξ) *
        (𝓕 (componentLp j u) : L2Space ℂ) ξ).re := by
  rw [inner_eq_sum_re_inner_componentLp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := integrable_levyIntegrand_componentLp hu j
  rw [componentLp_levyIntegral hu, inner_levyIntegral_fourier k hj, ← RCLike.re_to_complex,
    ← integral_re (integrable_levySymbol_mul_inner k hj _)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ re_ofReal_mul_inner _ _ _)

/-- **The quadratic form of the singular integral on the Fourier side.** For every kernel `k`
and every `u` in `L²(ℝ³; ℝᵐ)` such that the integrand of `𝓛u` is integrable:
`⟨u, 𝓛u⟩ = ∑ⱼ ∫ m(ξ) |𝓕uⱼ(ξ)|² dξ` with `m = levySymbol k`. Each integrand is integrable
(`integrable_levySymbol_mul_norm_sq`). For the kernel `|z|^{-(3 + 2s)}`, `0 < s < 1`, it agrees
with `inner_levyIntegral_fracKernel` of `NavierStokes/Hypo/FourierSymbol.lean`, which is proved
there through the Gagliardo seminorm.

Why it matters: the energy that the singular integral removes is the quadratic form of its
symbol. This is the operator identity read at `v = u`.
Proof idea: `inner_levyIntegral_eq_sum_integral` at `v = u`, with `Re (conj a · a) = |a|²`. -/
theorem inner_levyIntegral_self_eq_sum_integral (k : ℝ^3 → ℝ)
    {u : L2Space (EuclideanSpace ℝ ι)} (hu : Integrable (levyIntegrand k u)) :
    ⟪u, levyIntegral k u⟫_ℝ =
      ∑ j, ∫ ξ, levySymbol k ξ * ‖(𝓕 (componentLp j u) : L2Space ℂ) ξ‖ ^ 2 := by
  rw [inner_levyIntegral_eq_sum_integral k hu u]
  exact Finset.sum_congr rfl fun j _ ↦ integral_congr_ae
    (Eventually.of_forall fun _ ↦ congrArg _ (re_conj_mul_self _))

/-- For `0 < s < 1`, every `u` in `L²(ℝ³; ℝᵐ)` such that the integrand of the singular integral
of the kernel `|z|^{-(3 + 2s)}` at `u` is integrable, every `v` in `L²(ℝ³; ℝᵐ)` and every
component `j`: the function `ξ ↦ |ξ|^{2s} Re (conj (𝓕vⱼ(ξ)) 𝓕uⱼ(ξ))` is integrable. -/
theorem integrable_rpow_mul_re {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {u : L2Space (EuclideanSpace ℝ ι)} (hu : Integrable (levyIntegrand (fracKernel s) u))
    (v : L2Space (EuclideanSpace ℝ ι)) (j : ι) :
    Integrable fun ξ ↦ ‖ξ‖ ^ (2 * s) * (conj ((𝓕 (componentLp j v) : L2Space ℂ) ξ) *
      (𝓕 (componentLp j u) : L2Space ℂ) ξ).re := by
  have he : ‖(EuclideanSpace.single 0 1 : ℝ^3)‖ = 1 := by simp
  refine ((integrable_levySymbol_mul_re (fracKernel s) hu v j).const_mul
    (gagJ 3 s (EuclideanSpace.single 0 1) / 2)⁻¹).congr (Eventually.of_forall fun ξ ↦ ?_)
  simp only [levySymbol_fracKernel hs he]
  rw [mul_assoc, inv_mul_cancel_left₀ (gagJ_div_two_pos hs hs1 he).ne']

/-- **The bilinear form of the singular integral of the kernel `|z|^{-(3 + 2s)}` on the Fourier
side.** For `s > 0`, a unit vector `e` of `ℝ³`, every `u` in `L²(ℝ³; ℝᵐ)` such that the integrand
of `𝓛ₛu` is integrable, and every `v` in `L²(ℝ³; ℝᵐ)`:
`⟨v, 𝓛ₛu⟩ = (J/2) ∑ⱼ ∫ |ξ|^{2s} Re (conj (𝓕vⱼ(ξ)) 𝓕uⱼ(ξ)) dξ` with `J = gagJ 3 s e`. For
`0 < s < 1` each integrand is integrable (`integrable_rpow_mul_re`). For `v = u` and
`0 < s < 1` it agrees with `inner_levyIntegral_fracKernel` of
`NavierStokes/Hypo/FourierSymbol.lean`. The statement allows every `s > 0`; for `s ≥ 1` the
hypothesis holds on paper only for `u = 0`.

Why it matters: for the kernel of the fractional Laplacian the bilinear form is that of the
multiplier `(J/2) |ξ|^{2s}`.
Proof idea: `inner_levyIntegral_eq_sum_integral` with the symbol `levySymbol_fracKernel`. -/
theorem inner_levyIntegral_fracKernel_eq_sum_integral {s : ℝ} (hs : 0 < s) {e : ℝ^3}
    (he : ‖e‖ = 1) {u : L2Space (EuclideanSpace ℝ ι)}
    (hu : Integrable (levyIntegrand (fracKernel s) u)) (v : L2Space (EuclideanSpace ℝ ι)) :
    ⟪v, levyIntegral (fracKernel s) u⟫_ℝ = gagJ 3 s e / 2 *
      ∑ j, ∫ ξ, ‖ξ‖ ^ (2 * s) * (conj ((𝓕 (componentLp j v) : L2Space ℂ) ξ) *
        (𝓕 (componentLp j u) : L2Space ℂ) ξ).re := by
  rw [inner_levyIntegral_eq_sum_integral (fracKernel s) hu v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [levySymbol_fracKernel hs he, mul_assoc]

end Components

/-! ### The dissipation operators -/

/-- **The jump operators are Fourier multipliers.** For every kernel `k ≥ 0` on `ℝ³` with
integrable Lévy weight, every smooth field `A` on `ℝ³` all of whose derivatives are square
integrable and every component `j`: `𝓕((𝓛A)ⱼ)(ξ) = m(ξ) 𝓕(Aⱼ)(ξ)` for almost every `ξ`. Here `𝓛`
is the operator `Dissipation.ofLevyKernel k`, `m = levySymbol k` is the symbol
`m(ξ) = ∫ k(z) (1 - cos (2π z·ξ)) dz`, an absolutely convergent integral at every frequency
(`integrable_mul_one_sub_cos`), and `Aⱼ = componentLp j A.toLp`.

Why it matters: every jump operator of `NavierStokes/Hypo/FracLaplacian.lean` is a Fourier
multiplier on the fields of the class, with the symbol `levySymbol k`.
Proof idea: the class of `𝓛A` is the singular integral of the class of `A` (`levyField_toLp`),
whose integrand is integrable (`levyIntegrand_integrable`). Then
`fourier_componentLp_levyIntegral` applies. -/
theorem Dissipation.fourier_ofLevyKernel (k : ℝ^3 → ℝ) (hk : Integrable (levyWeight k))
    (hk0 : ∀ z, 0 ≤ k z) (A : SmoothL2Field ℝ^3) (j : Fin 3) :
    (𝓕 (componentLp j ((Dissipation.ofLevyKernel k hk hk0).op A).toLp) : L2Space ℂ) =ᵐ[volume]
      fun ξ ↦ (levySymbol k ξ : ℂ) * (𝓕 (componentLp j A.toLp) : L2Space ℂ) ξ := by
  rw [show ((Dissipation.ofLevyKernel k hk hk0).op A).toLp = levyIntegral k A.toLp from
    levyField_toLp k hk A]
  exact fourier_componentLp_levyIntegral k (levyIntegrand_integrable hk A) j

/-- **The fractional Laplacian is the Fourier multiplier with the symbol `(J/2) |ξ|^{2s}`.** For
`0 < s < 1`, a unit vector `e` of `ℝ³`, every smooth field `A` on `ℝ³` all of whose derivatives
are square integrable and every component `j`:

`𝓕((𝓛ₛA)ⱼ)(ξ) = (J/2) |ξ|^{2s} 𝓕(Aⱼ)(ξ)` for almost every `ξ`.

Here `𝓛ₛ` is `Dissipation.fractional s`, the singular integral of the kernel `|z|^{-(3 + 2s)}`
without a normalizing constant; `J = gagJ 3 s e` is the kernel integral of the PDE library, which
is positive (`gagJ_div_two_pos`), the same for all unit vectors, and not evaluated in closed
form; `Aⱼ = componentLp j A.toLp`; and `𝓕` is the Fourier transform of Mathlib on `L²`. This is
an identity for the operator on every field of the class. In the standard normalization it
reads `𝓕((𝓛ₛA)ⱼ) = C_s (2π|ξ|)^{2s} 𝓕(Aⱼ)` with `C_s = fracConstant s > 0`
(`Dissipation.fourier_fractional_eq_fracConstant_mul` of
`NavierStokes/Hypo/Normalization.lean`). No operator `(-Δ)^s` on a domain is defined.

Why it matters: on the fields of the class the dissipation `𝓛ₛ` of this folder is a positive
constant times `(-Δ)^s`, with `(-Δ)^s` given by its symbol. So the source `-ν 𝓛ₛu` of a flow is
`-ν C_s (-Δ)^s u` in that sense, the term of the hypodissipative Navier–Stokes equations
(`Flow.IsDissipative.fourier_source_fractional` of `NavierStokes/Hypo/Normalization.lean`).
Proof idea: `Dissipation.fourier_ofLevyKernel` for the kernel `|z|^{-(3 + 2s)}`, whose Lévy
weight is integrable for `0 < s < 1`, and `levySymbol_fracKernel` for its symbol. -/
@[answers unforced : lemma]
theorem Dissipation.fourier_fractional {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {e : ℝ^3}
    (he : ‖e‖ = 1) (A : SmoothL2Field ℝ^3) (j : Fin 3) :
    (𝓕 (componentLp j ((Dissipation.fractional s hs hs1).op A).toLp) : L2Space ℂ) =ᵐ[volume]
      fun ξ ↦ ((gagJ 3 s e / 2 * ‖ξ‖ ^ (2 * s) : ℝ) : ℂ) *
        (𝓕 (componentLp j A.toLp) : L2Space ℂ) ξ :=
  (Dissipation.fourier_ofLevyKernel (fracKernel s) (integrable_levyWeight_fracKernel hs hs1)
    (fracKernel_nonneg s) A j).trans
      (Eventually.of_forall fun ξ ↦ by simp only [levySymbol_fracKernel hs he])

-- The premises of `Dissipation.fourier_fractional` hold for `s = 1/2` and a coordinate vector.
example (A : SmoothL2Field ℝ^3) (j : Fin 3) :
    (𝓕 (componentLp j ((Dissipation.fractional (1 / 2) (by norm_num) (by norm_num)).op A).toLp) :
      L2Space ℂ) =ᵐ[volume] fun ξ ↦
        ((gagJ 3 (1 / 2) (EuclideanSpace.single 0 1) / 2 * ‖ξ‖ ^ (2 * (1 / 2 : ℝ)) : ℝ) : ℂ) *
          (𝓕 (componentLp j A.toLp) : L2Space ℂ) ξ :=
  Dissipation.fourier_fractional (by norm_num) (by norm_num) (by simp) A j

/-- **The bilinear form of a jump operator on the Fourier side.** For every kernel `k ≥ 0` with
integrable Lévy weight and all smooth fields `A`, `B` on `ℝ³` all of whose derivatives are square
integrable: `⟨B, 𝓛A⟩ = ∑ⱼ ∫ m(ξ) Re (conj (𝓕Bⱼ(ξ)) 𝓕Aⱼ(ξ)) dξ`, with `𝓛` the operator
`Dissipation.ofLevyKernel k` and `m = levySymbol k`. Each integrand is integrable
(`integrable_levySymbol_mul_re` with `levyIntegrand_integrable`). -/
theorem Dissipation.inner_ofLevyKernel_eq_sum_integral (k : ℝ^3 → ℝ)
    (hk : Integrable (levyWeight k)) (hk0 : ∀ z, 0 ≤ k z) (A B : SmoothL2Field ℝ^3) :
    ⟪B.toLp, ((Dissipation.ofLevyKernel k hk hk0).op A).toLp⟫_ℝ =
      ∑ j, ∫ ξ, levySymbol k ξ * (conj ((𝓕 (componentLp j B.toLp) : L2Space ℂ) ξ) *
        (𝓕 (componentLp j A.toLp) : L2Space ℂ) ξ).re :=
  (congrArg (fun v ↦ ⟪B.toLp, v⟫_ℝ) (levyField_toLp k hk A)).trans
    (inner_levyIntegral_eq_sum_integral k (levyIntegrand_integrable hk A) B.toLp)

/-- **The quadratic form of a jump operator on the Fourier side.** For every kernel `k ≥ 0` with
integrable Lévy weight and every smooth field `A` on `ℝ³` all of whose derivatives are square
integrable: `⟨A, 𝓛A⟩ = ∑ⱼ ∫ m(ξ) |𝓕Aⱼ(ξ)|² dξ`, with `𝓛` the operator
`Dissipation.ofLevyKernel k` and `m = levySymbol k`. Each integrand is integrable
(`integrable_levySymbol_mul_norm_sq` with `levyIntegrand_integrable`). -/
theorem Dissipation.inner_ofLevyKernel_self_eq_sum_integral (k : ℝ^3 → ℝ)
    (hk : Integrable (levyWeight k)) (hk0 : ∀ z, 0 ≤ k z) (A : SmoothL2Field ℝ^3) :
    ⟪A.toLp, ((Dissipation.ofLevyKernel k hk hk0).op A).toLp⟫_ℝ =
      ∑ j, ∫ ξ, levySymbol k ξ * ‖(𝓕 (componentLp j A.toLp) : L2Space ℂ) ξ‖ ^ 2 :=
  (congrArg (fun v ↦ ⟪A.toLp, v⟫_ℝ) (levyField_toLp k hk A)).trans
    (inner_levyIntegral_self_eq_sum_integral k (levyIntegrand_integrable hk A))

/-- **The bilinear form of the fractional Laplacian on the Fourier side.** For `0 < s < 1`, a
unit vector `e` of `ℝ³` and all smooth fields `A`, `B` on `ℝ³` all of whose derivatives are
square integrable: `⟨B, 𝓛ₛA⟩ = (J/2) ∑ⱼ ∫ |ξ|^{2s} Re (conj (𝓕Bⱼ(ξ)) 𝓕Aⱼ(ξ)) dξ`, with `𝓛ₛ` the
operator `Dissipation.fractional s` and `J = gagJ 3 s e`. Each integrand is integrable
(`integrable_rpow_mul_re` with `levyIntegrand_integrable`). For `B = A` it agrees with
`Dissipation.inner_fractional_eq_integral` of `NavierStokes/Hypo/FourierSymbol.lean`.

Why it matters: it is the bilinear form of the fractional Laplacian of this folder on the
fields of the class, the form that an energy estimate for two fields uses.
Proof idea: `inner_levyIntegral_fracKernel_eq_sum_integral` at the classes of `A` and `B`, with
`levyField_toLp` and `levyIntegrand_integrable`. -/
theorem Dissipation.inner_fractional_eq_sum_integral {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {e : ℝ^3} (he : ‖e‖ = 1) (A B : SmoothL2Field ℝ^3) :
    ⟪B.toLp, ((Dissipation.fractional s hs hs1).op A).toLp⟫_ℝ = gagJ 3 s e / 2 *
      ∑ j, ∫ ξ, ‖ξ‖ ^ (2 * s) * (conj ((𝓕 (componentLp j B.toLp) : L2Space ℂ) ξ) *
        (𝓕 (componentLp j A.toLp) : L2Space ℂ) ξ).re :=
  (congrArg (fun v ↦ ⟪B.toLp, v⟫_ℝ)
    (levyField_toLp (fracKernel s) (integrable_levyWeight_fracKernel hs hs1) A)).trans
      (inner_levyIntegral_fracKernel_eq_sum_integral hs he
        (levyIntegrand_integrable (integrable_levyWeight_fracKernel hs hs1) A) B.toLp)

end NavierStokes.Hypo
