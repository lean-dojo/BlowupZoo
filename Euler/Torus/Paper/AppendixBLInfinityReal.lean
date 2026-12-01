/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperAppendixBLInfinityReal.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Paper.AppendixBLInfinity

/-!
# Lemma B.1: the bound of the cutoff on `L^∞` for real velocities and real Banach spaces

## Motivation

Lemma B.1 of the paper (Appendix B) bounds the frequency cutoff `S_Λ` on `L^∞` in terms of the
symbol `ψ` alone. The module `Euler.Torus.Paper.AppendixBLInfinity` proves this for fields with
values in a complex normed space. The fields of the paper are real: velocities with values in
`ℝ³`, and fields with values in a real normed space such as the continuous functions of time,
to which the paper also applies the estimates of the lemma. Does the same bound hold for
them, with the same constant? This module proves it for the cutoff of a real velocity and for
a cutoff defined on fields with values in any real Banach space, and it checks that the two
cutoffs agree on velocities and that the second one has the multiplier `ψ(k/Λ)`. Neither main
theorem uses this module.

## The idea

For a velocity the cutoff is the real part of the complex cutoff of the complexified field,
and neither complexifying nor taking real parts increases norms; so the complex bound
transfers. For a general real Banach space there is no complexification at hand. Instead
the cutoff is defined directly as the integral of the field against the real part of the
kernel `D_x(z) = Σ ψ(k/Λ) e^{2πi k·(x - z)}`. Its norm is bounded by `∫|Re D_x| ≤ ∫|D_x|`, and
the `L¹` bound for `D_x` gives the same constant `∫|K|`. That this integral is the cutoff is
checked by applying a real linear functional: for an even `ψ` the complex cutoff of a real
scalar function is real, so it equals the integral against `Re D_x`.

## Main results

Here `ψ` is smooth and zero outside the ball of radius two, `K` is its kernel, and `Λ > 0`.

* **definition** `TorusEuler.realVectorFourierCutoffOfFunction`: the cutoff of an arbitrary
  function on the torus with values in `ℝ³`.
* **lemma** `TorusEuler.paperLemmaB1_realCutoff_LInfinity`: for every velocity `g` in `L^∞` of
  the torus, `ess sup|S_Λ g| ≤ (∫|K|) ess sup|g|`.
* **definition** `TorusEuler.realBanachFourierCutoff`: the cutoff of a field `g` with values in
  a real Banach space, `∫ Re D_x(z) g(z) dz`.
* **lemma** `TorusEuler.realBanachFourierCutoff_vec_eq`: on integrable velocities this is the
  cutoff of the first definition.
* **lemma** `TorusEuler.realBanachFourierCutoff_scalarization`: for an even `ψ`, an integrable
  `g` and a continuous linear functional `l`, `l(S_Λ g) = S_Λ(l ∘ g)`, where the right side is
  the scalar cutoff with multiplier `ψ(k/Λ)`.
* **lemma** `TorusEuler.paperLemmaB1_realBanachCutoff_LInfinity`: for every `g` in `L^∞` of the
  torus with values in a real normed space, `ess sup|S_Λ g| ≤ (∫|K|) ess sup|g|`.

## Relations

The complex bound is `TorusEuler.paperLemmaB1_cutoff_aeBound`, the kernel is
`TorusEuler.appendixCutoffKernel` and its `L¹` bound is
`TorusEuler.norm_appendixCutoffKernel_integral_le` (`Euler.Torus.Paper.AppendixBLInfinity`).
The cutoff of a continuous velocity is `TorusEuler.realVectorFourierCutoff`
(`Euler.Torus.Fourier.PhysicalCutoffEstimates`); the first definition extends it. That the
complex cutoff of a real function is real for an even symbol is
`TorusEuler.conj_smoothFourierCutoff_of_real`. The construction applies the cutoff to smooth
velocities only and uses `TorusEuler.norm_iteratedFDeriv_realVectorFourierCutoff_le` for
them. No other module of the library imports this one.

## What stays open

The constant `∫|K|` is not evaluated. The identification with the multiplier `ψ(k/Λ)` for a
Banach space is through scalar functionals and asks for an even `ψ`. The other clauses of
Lemma B.1 are in `Euler.Torus.Paper.AppendixB` and
`Euler.Torus.Paper.AppendixBBernsteinReal`.
-/

@[expose] public section

open Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate ContDiff ENNReal SchwartzMap

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)

/-- The real vector Fourier cutoff acting on an arbitrary representative of
an essentially bounded torus velocity field: for any function `g` on the torus with values in
`ℝ³`, the real part of the complex cutoff `S_Λ` of the complexified function. On continuous
velocities it is `realVectorFourierCutoff`. -/
def realVectorFourierCutoffOfFunction (ψ : Vec3 → ℝ) (Λ : ℝ)
    (g : Labels → Vec3) (x : Labels) : Vec3 :=
  periodicRealPartVector (smoothFourierCutoff ψ Λ (periodicComplexifyVector ∘ g) x)

/-- On a continuous velocity the cutoff of an arbitrary function is the cutoff
`realVectorFourierCutoff` of continuous velocities; the two definitions unfold to the same
expression. -/
@[simp] theorem realVectorFourierCutoffOfFunction_continuous (ψ : Vec3 → ℝ) (Λ : ℝ)
    (g : C(Labels, Vec3)) :
    realVectorFourierCutoffOfFunction ψ Λ g = realVectorFourierCutoff ψ Λ g := rfl

/-- The exact kernel mass bounds the pointwise real cutoff on essentially
bounded, strongly measurable inputs: for `ψ` smooth and zero outside the ball of radius two,
with kernel `K`, for `Λ > 0` and an integrable velocity `g` on the torus with `|g| ≤ M` almost
everywhere, `|S_Λ g(x)| ≤ (∫|K|) M` at every point `x`. It follows from
`paperLemmaB1_cutoff_aeBound` for the complexified field, because complexifying preserves
norms and the real part does not increase them. -/
theorem paperLemmaB1_realCutoff_aeBound {ψ : Vec3 → ℝ}
    (hsupp : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hsmooth : ContDiff ℝ ∞ ψ) {Λ : ℝ}
    (hΛ : 0 < Λ) (g : Labels → Vec3) (hg : Integrable g unitTorusMeasure) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ᵐ z ∂unitTorusMeasure, ‖g z‖ ≤ M) (x : Labels) :
    ‖realVectorFourierCutoffOfFunction ψ Λ g x‖ ≤
      (∫ y, ‖(cutoffSchwartzKernel hsupp hsmooth : Vec3 → ℂ) y‖) * M := by
  have hComplexBound : ∀ᵐ z ∂unitTorusMeasure, ‖(periodicComplexifyVector ∘ g) z‖ ≤ M := by
    simpa only [Function.comp_apply, norm_periodicComplexifyVector] using hbound
  exact (norm_periodicRealPartVector_le _).trans (paperLemmaB1_cutoff_aeBound hsupp hsmooth hΛ
    (periodicComplexifyVector ∘ g) (periodicComplexifyVector.integrable_comp hg) hM hComplexBound x)

/-- Lemma B.1 on the entire real velocity essential-supremum space, with
the same scale-independent constant as for continuous fields: for `ψ` smooth and zero outside
the ball of radius two, with kernel `K`, for `Λ > 0` and every velocity `g` in `L^∞` of the
torus, `ess sup|S_Λ g| ≤ (∫|K|) ess sup|g|`. This is the bound of `S_Λ` on `L^∞` of Lemma B.1
for real velocities. It is `paperLemmaB1_realCutoff_aeBound` with `M` the essential supremum
of `g`. -/
theorem paperLemmaB1_realCutoff_LInfinity {ψ : Vec3 → ℝ}
    (hsupp : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hsmooth : ContDiff ℝ ∞ ψ) {Λ : ℝ}
    (hΛ : 0 < Λ) (g : Labels → Vec3) (hg : MemLp g ∞ unitTorusMeasure) :
    eLpNormEssSup (realVectorFourierCutoffOfFunction ψ Λ g) unitTorusMeasure ≤
      ENNReal.ofReal (∫ y, ‖(cutoffSchwartzKernel hsupp hsmooth : Vec3 → ℂ) y‖) *
        eLpNormEssSup g unitTorusMeasure := by
  have h := eLpNormEssSup_le_of_ae_bound (ae_of_all unitTorusMeasure
    (paperLemmaB1_realCutoff_aeBound hsupp hsmooth hΛ g (hg.integrable (by simp))
      (lpNorm_nonneg (f := g) (p := ∞) (μ := unitTorusMeasure)) (ae_le_lpNorm_exponent_top hg)))
  simpa only [ENNReal.ofReal_mul (integral_nonneg fun _ => norm_nonneg _),
    ofReal_lpNorm hg, eLpNorm_exponent_top hg.aestronglyMeasurable] using h

section RealBanach

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem integrable_continuous_smul {𝕜 G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {k : Labels → 𝕜} {f : Labels → G}
    (hk : Continuous k) (hf : Integrable f unitTorusMeasure) :
    Integrable (fun z => k z • f z) unitTorusMeasure := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  exact hf.bdd_smul M hk.aestronglyMeasurable (ae_of_all unitTorusMeasure fun z => hM z (Set.mem_univ _))

/-- The torus cutoff on a real Banach space, defined using the real part of
the spectral kernel. For an even symbol this has the prescribed Fourier
multiplier after testing by real continuous linear functionals. In formulas,
`realBanachFourierCutoff ψ Λ g x = ∫ Re D_x(z) g(z) dz`, with `D_x` the kernel
`appendixCutoffKernel ψ Λ x` and the integral over the torus. -/
def realBanachFourierCutoff (ψ : Vec3 → ℝ) (Λ : ℝ) (g : Labels → V) (x : Labels) : V :=
  ∫ z, (appendixCutoffKernel ψ Λ x z).re • g z ∂unitTorusMeasure

/-- The real convolution agrees with the existing real velocity construction: for an
integrable velocity `g` on the torus, `realBanachFourierCutoff ψ Λ g` equals
`realVectorFourierCutoffOfFunction ψ Λ g`. So the cutoff on real Banach spaces extends the
cutoff of velocities. The proof writes the complex cutoff as the integral against the kernel
and takes real parts under the integral. -/
theorem realBanachFourierCutoff_vec_eq (ψ : Vec3 → ℝ) (Λ : ℝ) (g : Labels → Vec3)
    (hg : Integrable g unitTorusMeasure) :
    realBanachFourierCutoff ψ Λ g = realVectorFourierCutoffOfFunction ψ Λ g := by
  funext x
  have hgi := periodicComplexifyVector.integrable_comp hg
  have hK := integrable_continuous_smul (continuous_appendixCutoffKernel ψ Λ x) hgi
  change (∫ z, (appendixCutoffKernel ψ Λ x z).re • g z ∂unitTorusMeasure) =
    periodicRealPartVector (smoothFourierCutoff ψ Λ (fun z => periodicComplexifyVector (g z)) x)
  rw [smoothFourierCutoff_eq_integral_appendixKernel ψ Λ _ hgi x,
    ← periodicRealPartVector.integral_comp_comm hK]
  congr 1
  funext z
  apply PiLp.ext
  intro i
  simp [Complex.mul_re, PiLp.smul_apply, smul_eq_mul]

/-- Testing the real operator by a bounded real linear functional gives the
corresponding scalar Fourier multiplier for every even symbol: for an even `ψ`, an integrable
field `g` on the torus with values in a real Banach space, a continuous linear functional `l`
and a point `x`, the number `l(S_Λ g(x))` equals the complex cutoff of the scalar function
`l ∘ g` at `x`. This identifies `realBanachFourierCutoff` with the operator `S_Λ` of the paper.
The proof takes `l` under the integral and uses that the cutoff of a real function is real
when `ψ` is even (`conj_smoothFourierCutoff_of_real`). -/
theorem realBanachFourierCutoff_scalarization {ψ : Vec3 → ℝ} (heven : Function.Even ψ)
    (Λ : ℝ) (g : Labels → V) (hg : Integrable g unitTorusMeasure) (l : V →L[ℝ] ℝ) (x : Labels) :
    (l (realBanachFourierCutoff ψ Λ g x) : ℂ) =
      smoothFourierCutoff ψ Λ (fun z => (l (g z) : ℂ)) x := by
  let K := appendixCutoffKernel ψ Λ x
  let f : Labels → ℂ := fun z => (l (g z) : ℂ)
  have hc := continuous_appendixCutoffKernel ψ Λ x
  have hf : Integrable f unitTorusMeasure := (Complex.ofRealCLM.comp l).integrable_comp hg
  have hReal : Integrable (fun z => (K z).re • g z) unitTorusMeasure :=
    integrable_continuous_smul (Complex.continuous_re.comp hc) hg
  have hComplex := integrable_continuous_smul hc hf
  change _ = smoothFourierCutoff ψ Λ f x
  calc
    _ = ((smoothFourierCutoff ψ Λ f x).re : ℂ) := by
      rw [smoothFourierCutoff_eq_integral_appendixKernel ψ Λ f hf x]
      apply congrArg Complex.ofReal
      change l (∫ z, (K z).re • g z ∂unitTorusMeasure) =
        Complex.reCLM (∫ z, K z • f z ∂unitTorusMeasure)
      rw [← l.integral_comp_comm hReal, ← Complex.reCLM.integral_comp_comm hComplex]
      congr 1
      funext z
      simp [K, f, smul_eq_mul, Complex.mul_re]
    _ = _ := Complex.conj_eq_iff_re.mp
      (conj_smoothFourierCutoff_of_real heven Λ (fun z => Complex.conj_ofReal (l (g z))) x)

omit [CompleteSpace V] in
/-- The real kernel obeys the same pointwise bound for every real Banach space: for `ψ` smooth
and zero outside the ball of radius two, with kernel `K`, for `Λ > 0` and a field `g` on the
torus with values in a real normed space and `|g| ≤ M` almost everywhere,
`|S_Λ g(x)| ≤ (∫|K|) M` at every point `x`. The proof bounds the integral against `Re D_x` by
`(∫|D_x|) M` and uses `norm_appendixCutoffKernel_integral_le`. -/
theorem paperLemmaB1_realBanachCutoff_aeBound {ψ : Vec3 → ℝ}
    (hsupp : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hsmooth : ContDiff ℝ ∞ ψ) {Λ : ℝ}
    (hΛ : 0 < Λ) (g : Labels → V) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ z ∂unitTorusMeasure, ‖g z‖ ≤ M) (x : Labels) :
    ‖realBanachFourierCutoff ψ Λ g x‖ ≤
      (∫ y, ‖(cutoffSchwartzKernel hsupp hsmooth : Vec3 → ℂ) y‖) * M := by
  let K := appendixCutoffKernel ψ Λ x
  have hKI : Integrable (fun z => ‖K z‖) unitTorusMeasure :=
    (continuous_appendixCutoffKernel ψ Λ x).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold realBanachFourierCutoff
  calc
    _ ≤ ∫ z, ‖(K z).re • g z‖ ∂unitTorusMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖K z‖ * M ∂unitTorusMeasure := by
      refine integral_mono_of_nonneg (ae_of_all unitTorusMeasure fun _ => norm_nonneg _)
        (hKI.mul_const M) ?_
      filter_upwards [hbound] with z hz
      rw [norm_smul]
      exact mul_le_mul (Complex.abs_re_le_norm _) hz (norm_nonneg _) (norm_nonneg _)
    _ = (∫ z, ‖K z‖ ∂unitTorusMeasure) * M := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (norm_appendixCutoffKernel_integral_le hsupp hsmooth hΛ x) hM

omit [CompleteSpace V] in
/-- The cutoff has a dimension-free bound on real Banach-valued L∞: for `ψ` smooth and zero
outside the ball of radius two, with kernel `K`, for `Λ > 0` and every `g` in `L^∞` of the
torus with values in a real normed space, `ess sup|S_Λ g| ≤ (∫|K|) ess sup|g|`. This is the
bound of `S_Λ` on `L^∞` of Lemma B.1 for fields with values in a normed space, with a constant
that depends on `ψ` alone. It is `paperLemmaB1_realBanachCutoff_aeBound` with `M` the essential
supremum of `g`. -/
theorem paperLemmaB1_realBanachCutoff_LInfinity {ψ : Vec3 → ℝ}
    (hsupp : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hsmooth : ContDiff ℝ ∞ ψ) {Λ : ℝ}
    (hΛ : 0 < Λ) (g : Labels → V) (hg : MemLp g ∞ unitTorusMeasure) :
    eLpNormEssSup (realBanachFourierCutoff ψ Λ g) unitTorusMeasure ≤
      ENNReal.ofReal (∫ y, ‖(cutoffSchwartzKernel hsupp hsmooth : Vec3 → ℂ) y‖) *
        eLpNormEssSup g unitTorusMeasure := by
  have h := eLpNormEssSup_le_of_ae_bound (ae_of_all unitTorusMeasure
    (paperLemmaB1_realBanachCutoff_aeBound hsupp hsmooth hΛ g
      (lpNorm_nonneg (f := g) (p := ∞) (μ := unitTorusMeasure)) (ae_le_lpNorm_exponent_top hg)))
  simpa only [ENNReal.ofReal_mul (integral_nonneg fun _ => norm_nonneg _),
    ofReal_lpNorm hg, eLpNorm_exponent_top hg.aestronglyMeasurable] using h

end RealBanach

end

end TorusEuler
