/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
public import PDE.Analysis.Complex.Definitions

/-!
# A symbol with zero velocity is zero

An element of `X` is determined by its velocity field: if the velocity of `x` vanishes almost
everywhere, then `x = 0`. The main result is `Breakdown.Freq.velocityInjective`, which proves
`VelocityInjective` from `VelocityExists`, `TestDense`, `TestSpanSpec`, `EmbedMem`,
`FieldOpRealized` and `GradCompatible`. The proof extends `⟨x, embedX φ⟩ = ∫ velocity x · (-Δφ)`
from symbols of test fields to all of `X` by density. `NavierStokes.Unforced.FreqTr.Realization`
closes it as `Breakdown.Freq.velocityInjective_holds`, which
`NavierStokes.Unforced.Uniqueness.Space` uses for `Breakdown.fieldReading_realization`.

## Motivation

The end of the proof on `ℝ³` reads elements of `X` as velocity fields: a global smooth
solution agrees with the velocity of the mild solution, which follows the orbit. For this the
proof asks that an element of `X` with zero velocity is zero (field `injective` of
`Breakdown.FieldReading`). The module proves it for the model on the Fourier side (step 3 of
the chain; question `unforced`). Every headline chain reaches it.

## The idea

For two test fields, `⟨embedX ψ, embedX φ⟩ = ∫ ∇ψ : ∇φ = ∫ ψ · (-Δφ)` by integration by parts.
For a fixed test field `φ` the right side is the pairing of `velocity (embedX ψ)`, in `L⁶`,
with `-Δφ`, in `L^(6/5)`, and it is continuous in the symbol. So the identity
`⟨x, embedX φ⟩ = ∫ velocity x · (-Δφ)` extends from test symbols to all `x` in `X` by density.
If the velocity of `x` vanishes, then `x` is orthogonal to all test symbols, hence `x = 0`.

## Main results

* **all** `Breakdown.Freq.velocityInjective`: for every `x` in `X`, if `velocity x = 0` almost
  everywhere, then `x = 0` (`VelocityInjective`). Hypotheses: `VelocityExists`, `TestDense`,
  `TestSpanSpec`, `EmbedMem`, `FieldOpRealized` and `GradCompatible`; `EmbedLinear` is not
  used.
* **all** `Breakdown.Freq.Internal.VelocityInjective.pairing_test`: for test fields `ψ`, `φ`,
  `⟨embedX ψ, embedX φ⟩ = ∫ ψ · (-Δφ)`.
* **all** `Breakdown.Freq.Internal.VelocityInjective.inner_ofGrad`: for a decay field `ψ` and
  a field `φ` with partial derivatives in `L²`, `⟨ofGrad ψ, ofGrad φ⟩ = ∑ₗ ∫ ∂ₗψ · ∂ₗφ`.
* **general lemma** `Breakdown.Freq.Internal.VelocityInjective.ibp_test`: for test fields,
  `∫ ∑ₗ ∂ₗψ · ∂ₗφ = ∫ ψ · (-Δφ)`.
* **general lemma** `Breakdown.Freq.Internal.VelocityInjective.complexify_inner`,
  `Breakdown.Freq.Internal.VelocityInjective.freqTrR_inner`: the complexification and the
  Fourier transform preserve the real inner product of `L²`.
* **general lemma** `Breakdown.Freq.Internal.VelocityInjective.negSsp_continuous`,
  `Breakdown.Freq.Internal.VelocityInjective.negSsp_hasCompactSupport`: for a test field `φ`,
  `-Δφ` is continuous with compact support.
* **general lemma** `Breakdown.Freq.Internal.VelocityInjective.toLp6_test`: the class in `L⁶` of a
  test field is the field, almost everywhere.

There are 18 further lemmas.

## Relations

The hypotheses are statements of `NavierStokes.Unforced.FreqTr.Statements`.
`NavierStokes.Unforced.FreqTr.Realization` closes the theorem as
`Breakdown.Freq.velocityInjective_holds`. `NavierStokes.Unforced.Uniqueness.Space` uses it for
`Breakdown.fieldReading_realization`; `NavierStokes.Unforced.Weak.OrbitOfParts`,
`NavierStokes.Unforced.CertTorus.RegularStatements` and two modules of `Frac` and `FracCert`
use it too. Lemmas are reused in `NavierStokes.Unforced.Weak.PairingVelocity` and in modules of
`FracCert` and `FracCell`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.VelocityInjective

scoped instance f65 : Fact ((1 : ℝ≥0∞) ≤ 6 / 5) := ⟨by
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num⟩

scoped instance hc65 : ENNReal.HolderConjugate (6 : ℝ≥0∞) (6 / 5) := by
  rw [ENNReal.holderConjugate_iff, ENNReal.inv_div (by simp) (by simp), ← one_div,
    ENNReal.div_add_div_same]
  norm_num
  exact ENNReal.div_self (by simp) (by simp)



theorem negSsp_eq (φ : Space → Space) :
    negSsp φ = (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Space) Space =>
      -∑ i : Fin 3, M ![unitVector i, unitVector i]) ∘ iteratedFDeriv ℝ 2 φ := by
  funext x; rfl

theorem negSsp_continuous (φ : Space → Space) (hφ : IsTestField φ) : Continuous (negSsp φ) := by
  rw [negSsp_eq]
  have h := (contDiff_infty.1 hφ.1 2).continuous_iteratedFDeriv (m := 2) le_rfl
  fun_prop

theorem negSsp_hasCompactSupport (φ : Space → Space) (hφ : IsTestField φ) :
    HasCompactSupport (negSsp φ) := by
  rw [negSsp_eq]
  exact (hφ.2.1.iteratedFDeriv 2).comp_left (by simp)

theorem partialField_hasCompactSupport (ψ : Space → Space) (hψ : IsTestField ψ) (l : Fin 3) :
    HasCompactSupport (partialField ψ l) := by
  have h : partialField ψ l = (fun M : Space →L[ℝ] Space => M (unitVector l)) ∘ fderiv ℝ ψ := by
    funext x; rfl
  rw [h]
  exact (hψ.2.1.fderiv (𝕜 := ℝ)).comp_left (by simp)

theorem hasCompactSupport_inner_left {f g : Space → Space} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => inner ℝ (f x) (g x)) :=
  hf.mono' (fun x hx => subset_tsupport f (by intro h; apply hx; simp [h]))

theorem second_partial_eq (φ : Space → Space) (hφ : IsTestField φ) (e : Space) (x : Space) :
    fderiv ℝ (fun y => fderiv ℝ φ y e) x e = iteratedFDeriv ℝ 2 φ x ![e, e] := by
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    ((contDiff_infty.1 hφ.1 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply (hd x) (differentiableAt_const e)]
  simp

theorem ibp_one (ψ φ : Space → Space) (hψ : IsTestField ψ) (hφ : IsTestField φ) (l : Fin 3) :
    ∫ x, inner ℝ (partialField ψ l x) (partialField φ l x) =
      -∫ x, inner ℝ (ψ x) (iteratedFDeriv ℝ 2 φ x ![unitVector l, unitVector l]) := by
  have hD : Continuous (fun x => iteratedFDeriv ℝ 2 φ x ![unitVector l, unitVector l]) := by
    have h := (contDiff_infty.1 hφ.1 2).continuous_iteratedFDeriv (m := 2) le_rfl
    fun_prop
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    ((contDiff_infty.1 hφ.1 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : ∀ x, fderiv ℝ (partialField φ l) x (unitVector l) =
      iteratedFDeriv ℝ 2 φ x ![unitVector l, unitVector l] := fun x => second_partial_eq φ hφ _ x
  have i1 : Integrable (fun x => inner ℝ (partialField ψ l x) (partialField φ l x)) volume :=
    ((continuous_partialField hψ l).inner (continuous_partialField hφ l)).integrable_of_hasCompactSupport
      (hasCompactSupport_inner_left (partialField_hasCompactSupport ψ hψ l))
  have i2 : Integrable (fun x => inner ℝ (ψ x) (fderiv ℝ (partialField φ l) x (unitVector l))) volume := by
    simp only [e]
    exact (hψ.1.continuous.inner hD).integrable_of_hasCompactSupport (hasCompactSupport_inner_left hψ.2.1)
  have i3 : Integrable (fun x => inner ℝ (ψ x) (partialField φ l x)) volume :=
    (hψ.1.continuous.inner (continuous_partialField hφ l)).integrable_of_hasCompactSupport
      (hasCompactSupport_inner_left hψ.2.1)
  have key := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (f := ψ) (g := partialField φ l) (v := unitVector l) (B := (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ))
    i1 i2 i3 (fun x _ => hψ.1.differentiable (by simp) x)
    (fun x _ => (hd x).clm_apply (differentiableAt_const _))
  simp only [e] at key
  have key2 : ∫ x, inner ℝ (ψ x) (iteratedFDeriv ℝ 2 φ x ![unitVector l, unitVector l]) =
      -∫ x, inner ℝ (partialField ψ l x) (partialField φ l x) := key
  rw [key2, neg_neg]

/-- For test fields, `∫ ∑ₗ ∂ₗψ · ∂ₗφ = ∫ ψ · (-Δφ)`. -/
theorem ibp_test (ψ φ : Space → Space) (hψ : IsTestField ψ) (hφ : IsTestField φ) :
    ∫ x, ∑ l : Fin 3, inner ℝ (partialField ψ l x) (partialField φ l x) =
      ∫ x, inner ℝ (ψ x) (negSsp φ x) := by
  have hD : ∀ l : Fin 3, Continuous (fun x => iteratedFDeriv ℝ 2 φ x ![unitVector l, unitVector l]) := by
    intro l
    have h := (contDiff_infty.1 hφ.1 2).continuous_iteratedFDeriv (m := 2) le_rfl
    fun_prop
  have i1 : ∀ l ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => inner ℝ (partialField ψ l x) (partialField φ l x)) volume := fun l _ =>
    ((continuous_partialField hψ l).inner (continuous_partialField hφ l)).integrable_of_hasCompactSupport
      (hasCompactSupport_inner_left (partialField_hasCompactSupport ψ hψ l))
  have i2 : ∀ l ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => inner ℝ (ψ x) (iteratedFDeriv ℝ 2 φ x ![unitVector l, unitVector l])) volume :=
    fun l _ => (hψ.1.continuous.inner (hD l)).integrable_of_hasCompactSupport
      (hasCompactSupport_inner_left hψ.2.1)
  rw [integral_finsetSum _ i1]
  simp only [ibp_one ψ φ hψ hφ]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ i2, ← integral_neg]
  congr 1
  funext x
  simp only [negSsp, sumSecondPartialsAt, inner_neg_right, inner_sum]




theorem gradSymbol_pair (ξ : Space) (k l : Fin 3) :
    starRingEnd ℂ (gradSymbol k ξ) * gradSymbol l ξ =
      ((ξ k : ℝ) : ℂ) * ((ξ l : ℝ) : ℂ) / ((‖ξ‖ : ℝ) : ℂ) ^ 2 := by
  simp only [gradSymbol, map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem inner_grad_sum (ξ : Space) (hξ : ξ ≠ 0) (G H : Fin 3 → Coef)
    (hG : ∀ j k : Fin 3, (ξ k : ℝ) • G j = (ξ j : ℝ) • G k) :
    inner ℂ (∑ k, gradSymbol k ξ • G k) (∑ l, gradSymbol l ξ • H l) = ∑ l, inner ℂ (G l) (H l) := by
  have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hξ
  have key : ∀ k l, starRingEnd ℂ (gradSymbol k ξ) * gradSymbol l ξ * inner ℂ (G k) (H l) =
      ((ξ k : ℝ) : ℂ) ^ 2 / ((‖ξ‖ : ℝ) : ℂ) ^ 2 * inner ℂ (G l) (H l) := by
    intro k l
    have e := congrArg (fun v => inner ℂ v (H l)) (hG k l)
    simp only [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal] at e
    rw [gradSymbol_pair]
    calc ((ξ k : ℝ) : ℂ) * ((ξ l : ℝ) : ℂ) / ((‖ξ‖ : ℝ) : ℂ) ^ 2 * inner ℂ (G k) (H l)
        = ((ξ k : ℝ) : ℂ) / ((‖ξ‖ : ℝ) : ℂ) ^ 2 * (((ξ l : ℝ) : ℂ) * inner ℂ (G k) (H l)) := by ring
      _ = ((ξ k : ℝ) : ℂ) / ((‖ξ‖ : ℝ) : ℂ) ^ 2 * (((ξ k : ℝ) : ℂ) * inner ℂ (G l) (H l)) := by
          rw [← e]
      _ = _ := by ring
  have hsum : ∑ k : Fin 3, ((ξ k : ℝ) : ℂ) ^ 2 = ((‖ξ‖ : ℝ) : ℂ) ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq ξ
    rw [← Complex.ofReal_pow, h]
    simp only [Real.norm_eq_abs, sq_abs]
    push_cast
    rfl
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have hk : ∀ k, gradSymbol l ξ * (starRingEnd ℂ (gradSymbol k ξ) * inner ℂ (G k) (H l)) =
      ((ξ k : ℝ) : ℂ) ^ 2 / ((‖ξ‖ : ℝ) : ℂ) ^ 2 * inner ℂ (G l) (H l) := fun k => by
    rw [← key k l]; ring
  rw [Finset.sum_congr rfl (fun k _ => hk k), ← Finset.sum_mul, ← Finset.sum_div, hsum, div_self (pow_ne_zero 2 hn), one_mul]

theorem complexifyVec_inner (u v : Space) :
    RCLike.re (inner ℂ (complexifyVec u) (complexifyVec v)) = inner ℝ u v := by
  simp [complexifyVec, PiLp.inner_apply]

theorem l2c_real_inner (f g : L2C) : inner ℝ f g = RCLike.re (inner ℂ f g) := by
  rw [L2.inner_def, L2.inner_def (𝕜 := ℂ), ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a => real_inner_eq_re_inner ℂ _ _)

theorem complexify_inner (a b : L2R) : inner ℝ (complexify a) (complexify b) = inner ℝ a b := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec a,
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec b] with x ha hb
  unfold complexify
  rw [ha, hb]
  exact (real_inner_eq_re_inner ℂ _ _).trans (complexifyVec_inner _ _)

theorem freqTrR_inner (f g : L2C) : inner ℝ (freqTrR f) (freqTrR g) = inner ℝ f g := by
  rw [l2c_real_inner, l2c_real_inner]
  exact congrArg _ (freqTrL2.inner_map_map f g)

/-- If `FieldOpRealized` and `GradCompatible` hold, `⟨ofGrad ψ, ofGrad φ⟩ = ∑ₗ ∫ ∂ₗψ · ∂ₗφ`. Here
`ψ` is a decay field and the partial derivatives of `ψ` and of `φ` are in `L²`. -/
theorem inner_ofGrad (h5 : FieldOpRealized) (h6 : GradCompatible) (ψ φ : Space → Space)
    (hψ : IsDecayField ψ) (hmψ : ∀ l, MemLp (partialField ψ l) 2 volume)
    (hmφ : ∀ l, MemLp (partialField φ l) 2 volume) :
    inner ℝ (ofGrad ψ) (ofGrad φ) = ∑ l : Fin 3, ∫ x, inner ℝ (partialField ψ l x) (partialField φ l x) := by
  rw [l2c_real_inner, L2.inner_def]
  have hne : ∀ᵐ ξ ∂(volume : Measure Space), ξ ∉ ({0} : Set Space) :=
    (Set.countable_singleton (0 : Space)).ae_notMem volume
  have hgc : ∀ᵐ ξ ∂(volume : Measure Space), ∀ j k : Fin 3,
      (ξ k : ℝ) • (gradHat ψ j : Space → Coef) ξ = (ξ j : ℝ) • (gradHat ψ k : Space → Coef) ξ := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k; exact h6 ψ hψ j k
  have hpt : (fun ξ => inner ℂ ((ofGrad ψ : Space → Coef) ξ) ((ofGrad φ : Space → Coef) ξ)) =ᵐ[volume]
      fun ξ => ∑ l : Fin 3, inner ℂ ((gradHat ψ l : Space → Coef) ξ) ((gradHat φ l : Space → Coef) ξ) := by
    filter_upwards [ofGrad_ae h5 ψ, ofGrad_ae h5 φ, hne, hgc] with ξ e1 e2 e3 e4
    rw [e1, e2]
    exact inner_grad_sum ξ (by simpa using e3) _ _ (fun j k => e4 j k)
  rw [integral_congr_ae hpt, integral_finsetSum _ (fun l _ => L2.integrable_inner _ _), map_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← L2.inner_def, ← l2c_real_inner]
  unfold gradHat
  rw [freqTrR_inner, complexify_inner, L2.inner_def]
  apply integral_congr_ae
  have e1 : ((toLpOrZero 2 (partialField ψ l) : L2R) : Space → Space) =ᵐ[volume] partialField ψ l := by
    unfold toLpOrZero; rw [dite_eq_left (hmψ l)]; exact (hmψ l).coeFn_toLp
  have e2 : ((toLpOrZero 2 (partialField φ l) : L2R) : Space → Space) =ᵐ[volume] partialField φ l := by
    unfold toLpOrZero; rw [dite_eq_left (hmφ l)]; exact (hmφ l).coeFn_toLp
  filter_upwards [e1, e2] with x a b
  rw [a, b]

/-- For test fields `ψ`, `φ`, the inner product of their symbols is `∫ ψ · (-Δφ)`. That is `inner ℝ
(embedX ψ) (embedX φ) = ∫ x, inner ℝ (ψ x) (negSsp φ x)`, under `EmbedMem`, `FieldOpRealized` and
`GradCompatible`. The proof replaces the embeddings by the symbols `ofGrad` with `EmbedMem`, turns
their inner product into `∑ₗ ∫ ∂ₗψ · ∂ₗφ` with `inner_ofGrad`, and integrates by parts with
`ibp_test`. -/
theorem pairing_test (h4 : EmbedMem) (h5 : FieldOpRealized) (h6 : GradCompatible)
    (ψ φ : Space → Space) (hψ : IsTestField ψ) (hφ : IsTestField φ) :
    inner ℝ (embedX ψ) (embedX φ) = ∫ x, inner ℝ (ψ x) (negSsp φ x) := by
  have dψ := isDecayField_of_isTestField hψ
  have dφ := isDecayField_of_isTestField hφ
  have mψ : ∀ l, MemLp (partialField ψ l) 2 volume := fun l =>
    (continuous_partialField hψ l).memLp_of_hasCompactSupport (partialField_hasCompactSupport ψ hψ l)
  have mφ : ∀ l, MemLp (partialField φ l) 2 volume := fun l =>
    (continuous_partialField hφ l).memLp_of_hasCompactSupport (partialField_hasCompactSupport φ hφ l)
  have iψφ : ∀ l, Integrable (fun x => inner ℝ (partialField ψ l x) (partialField φ l x)) volume := fun l =>
    ((continuous_partialField hψ l).inner (continuous_partialField hφ l)).integrable_of_hasCompactSupport
      ((partialField_hasCompactSupport ψ hψ l).mono (by
        intro x hx; simp only [Function.mem_support] at hx ⊢; intro h; apply hx; rw [h, inner_zero_left]))
  have e : inner ℝ (embedX ψ) (embedX φ) = inner ℝ (ofGrad ψ) (ofGrad φ) := by
    unfold embedX
    rw [dite_eq_left (h4 ψ dψ), dite_eq_left (h4 φ dφ)]
    rfl
  rw [e, inner_ofGrad h5 h6 ψ φ dψ mψ mφ, ← integral_finsetSum _ (fun l _ => iψφ l), ibp_test ψ φ hψ hφ]

/-- The class in `L⁶` of a test field is the field, almost everywhere. -/
theorem toLp6_test (ψ : Space → Space) (hψ : IsTestField ψ) :
    ((toLpOrZero 6 ψ : L6R) : Space → Space) =ᵐ[volume] ψ := by
  have hm : MemLp ψ 6 volume := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  unfold toLpOrZero; rw [dite_eq_left hm]; exact hm.coeFn_toLp

end Internal.VelocityInjective

open Internal.VelocityInjective in
/-- Six propositions imply `VelocityInjective`: for every `x` in `X`, if `velocity x = 0` almost
everywhere, then `x = 0`. The six are `VelocityExists`, `TestDense`, `TestSpanSpec`, `EmbedMem`,
`FieldOpRealized` and `GradCompatible`. A seventh hypothesis, `EmbedLinear`, is not used in the
proof. -/
theorem velocityInjective (h1 : VelocityExists) (h2 : TestDense) (h3 : TestSpanSpec) (h4 : EmbedMem)
    (h5 : FieldOpRealized) (h6 : GradCompatible) (_h7 : EmbedLinear) :
    VelocityInjective := by
  intro x hx
  have hspec : VelocitySpec velocity := by
    unfold velocity VelocityExists at *; rw [dite_eq_left h1]; exact h1.choose_spec
  have key : ∀ φ, IsTestField φ → inner ℝ x (embedX φ) = 0 := by
    intro φ hφ
    have hG : MemLp (negSsp φ) (6 / 5) volume :=
      (negSsp_continuous φ hφ).memLp_of_hasCompactSupport (negSsp_hasCompactSupport φ hφ)
    let P := (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).lpPairing (volume : Measure Space) 6 (6 / 5)
    have heq : (fun y : X => inner ℝ y (embedX φ)) = fun y => P (velocity y) (hG.toLp _) := by
      apply Continuous.ext_on h2 (by fun_prop) ((P.flip (hG.toLp _)).continuous.comp velocity.continuous)
      intro y hy
      obtain ⟨ψ, hψ, rfl⟩ := h3 y hy
      show inner ℝ (embedX ψ) (embedX φ) = P (velocity (embedX ψ)) (hG.toLp _)
      rw [pairing_test h4 h5 h6 ψ φ hψ hφ]
      simp only [P]
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      apply integral_congr_ae
      filter_upwards [(hspec ψ hψ) ▸ toLp6_test ψ hψ, hG.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2]; rfl
    have e : inner ℝ x (embedX φ) = P (velocity x) (hG.toLp _) := congrFun heq x
    have h0 : velocity x = 0 := Lp.eq_zero_iff_ae_eq_zero.2 hx
    rw [e, h0]; simp
  have hall : (fun y : X => inner ℝ x y) = fun _ => (0 : ℝ) := by
    apply Continuous.ext_on h2 (by fun_prop) continuous_const
    intro y hy
    obtain ⟨φ, hφ, rfl⟩ := h3 y hy
    exact key φ hφ
  have := congrFun hall x
  simpa using this

end Breakdown.Freq
