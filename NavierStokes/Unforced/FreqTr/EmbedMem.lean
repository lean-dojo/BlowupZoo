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
# The symbol of a divergence-free field with decay lies in the space `X`

The embedding `embedX f` is the symbol `ofGrad f = ∑ₖ (-i ξₖ/|ξ|) F(∂ₖf)` only when that symbol is
in `Sig`, and for a smooth divergence-free field with decay it is: the symbol has the reality
symmetry and no component along `ξ`. This is `Breakdown.Freq.embedMem`: if `FieldOpRealized`,
`GradCompatible` and `FreqTrConjSym` hold, then `ofGrad f ∈ Sig` for every decay field `f`.
`NavierStokes.Unforced.FreqTr.Realization` closes it as `Breakdown.Freq.embedMem_holds` and feeds it
to the other statements on the embedding.

## Motivation

The embedding `embedX f` is defined as the symbol `ofGrad f` if that symbol lies in the subspace
`Sig`, and as zero otherwise. Does the symbol of a decay field lie in `Sig`? All later statements
on the embedding need this. The module serves the realization of the equations on the Fourier
side (step 1 of the chain; question `unforced`). Every headline chain reaches it.

## The idea

The symbol is `ofGrad f = ∑ₖ (-i ξₖ/|ξ|) F(∂ₖf)`. Membership in `Sig` has two parts. Reality:
the transform of a real field `g` satisfies `ĝ(-ξ) = conj ĝ(ξ)`, and the factor `-i ξₖ/|ξ|` has
the same symmetry, so each summand is fixed by the reflection with conjugation. Divergence free:
the transforms `Gₖ = F(∂ₖf)` satisfy `∑ᵢ (Gᵢ)ᵢ = 0`, because `div f = 0`, and
`ξₖ Gⱼ = ξⱼ Gₖ` (the statement `GradCompatible`, which says that the `Gₖ` behave like the
transform of a gradient). Together these give `ξ · ofGrad f (ξ) = 0`, so the component of the
symbol along `ξ` vanishes.

## Main results

* **all** `Breakdown.Freq.embedMem`: for every decay field `f`, `ofGrad f` lies in `Sig`.
  Hypotheses: `FieldOpRealized`, `GradCompatible` and `FreqTrConjSym`.
* **all** `Breakdown.Freq.Internal.EmbedMem.long_ofGrad`: the component of `ofGrad f` along
  `ξ` is zero, for a decay field `f`.
* **all** `Breakdown.Freq.Internal.EmbedMem.div_ae`: almost everywhere, `∑ᵢ (F(∂ᵢf))ᵢ = 0`.
* **all** `Breakdown.Freq.Internal.EmbedMem.conjSym_grad`: the multiplier with symbol
  `gradSymbol k` keeps the set of symbols fixed by `reflConj`.
* **general lemma** `Breakdown.Freq.Internal.EmbedMem.freqTrL2_compLpL`: the Fourier transform on
  `L²` commutes with a constant complex linear map of the values.
* **general lemma** `Breakdown.Freq.Internal.EmbedMem.complexify_compLpL`: the complexification
  commutes with a constant linear map of the values and its complex extension.

There are 17 further lemmas and definitions.

## Relations

`NavierStokes.Unforced.FreqTr.GradCompat` proves `Breakdown.Freq.GradCompatible` and
`NavierStokes.Unforced.FreqTr.FreqTrConjSym` proves `Breakdown.Freq.FreqTrConjSym`.
`NavierStokes.Unforced.FreqTr.Realization` closes the theorem as `Breakdown.Freq.embedMem_holds`
and feeds it to the other statements on the embedding.
`NavierStokes.Unforced.Cert.SliceFieldsSymbol`, `NavierStokes.Unforced.Cert.SliceFieldsDivergence`,
`NavierStokes.Unforced.Weak.GradientFreqTr` and `NavierStokes.Unforced.FracCell.SecondIdentity`
reuse the lemmas.

The module uses the shared lemmas `Breakdown.Freq.Internal.ofGrad_ae`, `Breakdown.Freq.reflConj_ae`
and `Breakdown.Freq.longitudinal_ae` of `NavierStokes.Unforced.FreqTr.Statements`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses. The
theorem is for decay fields; no other class of fields is treated here.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace Breakdown.Freq

namespace Internal.EmbedMem

theorem star_gradSymbol_neg (k : Fin 3) (ξ : Space) : star (gradSymbol k (-ξ)) = gradSymbol k ξ := by
  simp [gradSymbol, Complex.conj_ofReal, Complex.conj_I]

end Internal.EmbedMem

namespace Internal.EmbedMem

open SchwartzMap

theorem compLpL_toLp (A : Coef →L[ℂ] Coef) (ψ : 𝓢(Space, Coef)) :
    ContinuousLinearMap.compLpL 2 volume A (ψ.toLp 2) = (postcompCLM (𝕜 := ℂ) A ψ).toLp 2 := by
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) A (ψ.toLp 2),
    ψ.coeFn_toLp (p := 2) two_ne_zero volume, (postcompCLM (𝕜 := ℂ) A ψ).coeFn_toLp (p := 2) two_ne_zero volume] with x hx1 hx2 hx3
  rw [hx1, hx3, hx2, postcompCLM_apply]

theorem freqTr_postcomp (A : Coef →L[ℂ] Coef) (ψ : 𝓢(Space, Coef)) :
    𝓕 (postcompCLM (𝕜 := ℂ) A ψ) = postcompCLM (𝕜 := ℂ) A (𝓕 ψ) := by
  ext ξ : 1
  rw [postcompCLM_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq,
    Real.fourier_eq]
  have hi : Integrable (fun v : Space => 𝐞 (-inner ℝ v ξ) • ψ v) volume :=
    (Real.fourierIntegral_convergent_iff ξ).2 ψ.integrable
  rw [← A.integral_comp_comm hi]
  congr 1
  funext v
  rw [postcompCLM_apply, Circle.smul_def, Circle.smul_def, A.map_smul]

/-- The Fourier transform on `L²` commutes with a constant complex linear map of the values. -/
theorem freqTrL2_compLpL (A : Coef →L[ℂ] Coef) (u : L2C) :
    freqTrL2 (ContinuousLinearMap.compLpL 2 volume A u) =
      ContinuousLinearMap.compLpL 2 volume A (freqTrL2 u) := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := Space) (F := Coef) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top
  have heq := hd.equalizer (g := fun u => freqTrL2 (ContinuousLinearMap.compLpL 2 volume A u))
    (h := fun u => ContinuousLinearMap.compLpL 2 volume A (freqTrL2 u))
    (freqTrL2.continuous.comp (ContinuousLinearMap.compLpL 2 volume A).continuous)
    ((ContinuousLinearMap.compLpL 2 volume A).continuous.comp freqTrL2.continuous)
    (funext fun ψ => by
      show freqTrL2 (ContinuousLinearMap.compLpL 2 volume A (ψ.toLp 2)) =
        ContinuousLinearMap.compLpL 2 volume A (freqTrL2 (ψ.toLp 2))
      have h2 : freqTrL2 (ψ.toLp 2) = (𝓕 ψ).toLp 2 := SchwartzMap.toLp_fourier_eq ψ
      have h3 : freqTrL2 ((postcompCLM (𝕜 := ℂ) A ψ).toLp 2) =
          (𝓕 (postcompCLM (𝕜 := ℂ) A ψ)).toLp 2 := SchwartzMap.toLp_fourier_eq _
      rw [compLpL_toLp, h3, h2, compLpL_toLp, freqTr_postcomp])
  exact congrFun heq u

/-- The complexification commutes with a constant linear map of the values and its complex
extension. -/
theorem complexify_compLpL (B : Space →L[ℝ] Space) (A : Coef →L[ℂ] Coef)
    (hAB : ∀ z, complexifyVec (B z) = A (complexifyVec z)) (g : L2R) :
    complexify (ContinuousLinearMap.compLpL 2 volume B g) =
      ContinuousLinearMap.compLpL 2 volume A (complexify g) := by
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec
      (ContinuousLinearMap.compLpL 2 volume B g),
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) B g,
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) A
      (ContinuousLinearMap.compLpL 2 volume complexifyVec g),
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec g] with x h1 h2 h3 h4
  rw [complexify, h1, h2, h3, h4, hAB]

def coordReal (i : Fin 3) : Space →L[ℝ] Space :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)

def coordCplx (i : Fin 3) : Coef →L[ℂ] Coef :=
  (EuclideanSpace.proj i : Coef →L[ℂ] ℂ).smulRight (EuclideanSpace.single 0 1)

theorem coordReal_apply (i : Fin 3) (z : Space) : coordReal i z = z i • EuclideanSpace.single 0 1 := rfl

theorem coordCplx_apply (i : Fin 3) (z : Coef) : coordCplx i z = z i • EuclideanSpace.single 0 1 := rfl

theorem complexifyVec_coord (i : Fin 3) (z : Space) :
    complexifyVec (coordReal i z) = coordCplx i (complexifyVec z) := by
  ext j
  simp [coordReal_apply, coordCplx_apply, complexifyVec]
  split_ifs <;> simp

/-- For a decay field `f`, `∑ᵢ (F(∂ᵢf))ᵢ = 0` almost everywhere, where `F(∂ᵢf)` is the transform
`gradHat f i` of the derivative `∂ᵢf`. -/
theorem div_ae {f : Space → Space} (hf : IsDecayField f) :
    ∀ᵐ ξ ∂volume, ∑ i : Fin 3, (gradHat f i : Space → Coef) ξ i = 0 := by
  have hm := memLp_partialField hf
  have hz : ∑ i : Fin 3, ContinuousLinearMap.compLpL 2 volume (coordReal i)
      (toLpOrZero 2 (partialField f i)) = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have hc : ∀ i : Fin 3, toLpOrZero 2 (partialField f i) = (hm i).toLp _ := fun i => by
      simp [toLpOrZero, hm i]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 => ContinuousLinearMap.compLpL 2
        volume (coordReal i) (toLpOrZero 2 (partialField f i))),
      ae_all_iff.2 fun i : Fin 3 => ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume)
        (coordReal i) (toLpOrZero 2 (partialField f i)),
      ae_all_iff.2 fun i : Fin 3 => (hm i).coeFn_toLp] with x hs hi ht
    rw [hs, Finset.sum_apply]
    simp only [hi]
    simp only [hc, ht, coordReal_apply]
    rw [← Finset.sum_smul]
    have hd : ∑ i : Fin 3, partialField f i x i = 0 := hf.2.1 x
    rw [hd, zero_smul]
    rfl
  have hF : ∑ i : Fin 3, ContinuousLinearMap.compLpL 2 volume (coordCplx i) (gradHat f i) = 0 := by
    have := congrArg (fun g => freqTrR (complexify g)) hz
    simp only [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [complexify_compLpL _ (coordCplx i) (complexifyVec_coord i)]
    exact (freqTrL2_compLpL (coordCplx i) _).symm
  have hae : (((∑ i : Fin 3, ContinuousLinearMap.compLpL 2 volume (coordCplx i) (gradHat f i) :
      L2C)) : Space → Coef) =ᵐ[volume] 0 := by
    rw [hF]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [hae, Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 =>
      ContinuousLinearMap.compLpL 2 volume (coordCplx i) (gradHat f i)),
    ae_all_iff.2 fun i : Fin 3 => ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume)
      (coordCplx i) (gradHat f i)] with ξ h0 hs hi
  rw [hs, Finset.sum_apply] at h0
  simp only [hi, coordCplx_apply] at h0
  have := congrArg (fun w : Coef => w 0) h0
  simpa [← Finset.sum_smul] using this

end Internal.EmbedMem

namespace Internal.EmbedMem

/-- If `FieldOpRealized` holds, the multiplier with symbol `gradSymbol k` keeps the set of symbols
fixed by `reflConj`. That is, if `reflConj g = g` for `g` in `L²`, then `reflConj` fixes
`fieldOp id (fun ξ => cmul (gradSymbol k ξ)) g`. -/
theorem conjSym_grad (h1 : FieldOpRealized) (k : Fin 3) (g : L2C) (hg : reflConj g = g) :
    reflConj (fieldOp id (fun ξ => cmul (gradSymbol k ξ)) g) =
      fieldOp id (fun ξ => cmul (gradSymbol k ξ)) g := by
  have hG : (g : Space → Coef) =ᵐ[volume] fun ξ => conjVec (g (-ξ)) := by
    have := reflConj_ae h1 g
    rw [hg] at this
    exact this
  apply Lp.ext
  filter_upwards [reflConj_ae h1 (fieldOp id (fun ξ => cmul (gradSymbol k ξ)) g),
    ae_comp_neg (gradOp_ae h1 k g), gradOp_ae h1 k g, hG] with ξ ha hb hc hd
  rw [ha, hb, hc, hd]
  ext i
  simp [conjVec, ← star_gradSymbol_neg k ξ]

/-- If `FieldOpRealized` and `GradCompatible` hold, the component of `ofGrad f` along `ξ` is zero
for every decay field `f`. In symbols, `fieldOp id longitudinal (ofGrad f) = 0`. -/
theorem long_ofGrad (h1 : FieldOpRealized) (h2 : GradCompatible) {f : Space → Space}
    (hf : IsDecayField f) : fieldOp id longitudinal (ofGrad f) = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hc : ∀ᵐ ξ ∂volume, ∀ j k : Fin 3,
      (ξ k : ℝ) • (gradHat f j : Space → Coef) ξ = (ξ j : ℝ) • (gradHat f k : Space → Coef) ξ :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun k => h2 f hf j k
  filter_upwards [longitudinal_ae h1 (ofGrad f), ofGrad_ae h1 f, hc, div_ae hf] with ξ hl ho hcξ hd
  rw [hl, ho, Pi.zero_apply]
  have hcomp : ∀ k : Fin 3, ∑ i : Fin 3, ((ξ i : ℝ) : ℂ) * (gradHat f k : Space → Coef) ξ i = 0 := by
    intro k
    have hik : ∀ i : Fin 3, ((ξ i : ℝ) : ℂ) * (gradHat f k : Space → Coef) ξ i =
        ((ξ k : ℝ) : ℂ) * (gradHat f i : Space → Coef) ξ i := by
      intro i
      have := congrArg (fun w : Coef => w i) (hcξ i k)
      simpa [Complex.real_smul] using this.symm
    rw [Finset.sum_congr rfl fun i _ => hik i, ← Finset.mul_sum, hd, mul_zero]
  have hinner : inner ℂ (freqVec ξ) (∑ k : Fin 3, gradSymbol k ξ • (gradHat f k : Space → Coef) ξ)
      = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [inner_smul_right, inner_freqVec, hcomp k, mul_zero]
  show ((‖ξ‖ ^ 2)⁻¹ : ℝ) • (inner ℂ (freqVec ξ)
    (∑ k : Fin 3, gradSymbol k ξ • (gradHat f k : Space → Coef) ξ) • freqVec ξ) = 0
  rw [hinner, zero_smul, smul_zero]

end Internal.EmbedMem

/-- If `FieldOpRealized`, `GradCompatible` and `FreqTrConjSym` hold, then `EmbedMem` holds: for
every decay field `f`, `ofGrad f` lies in `Sig`. -/
theorem embedMem (h1 : FieldOpRealized) (h2 : GradCompatible) (h3 : FreqTrConjSym) :
    EmbedMem := by
  intro f hf
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [LinearMap.mem_ker]
    show reflConj (ofGrad f) - ofGrad f = 0
    rw [sub_eq_zero, ofGrad, map_sum]
    exact Finset.sum_congr rfl fun k _ => Internal.EmbedMem.conjSym_grad h1 k _ (h3 _)
  · rw [LinearMap.mem_ker]
    exact Internal.EmbedMem.long_ofGrad h1 h2 hf

end Breakdown.Freq
