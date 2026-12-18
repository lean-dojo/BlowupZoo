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
# The Fourier transform of a real field is conjugate symmetric

The Fourier transform `ĝ` of a real field `g` in `L²` satisfies `ĝ(-ξ) = conj ĝ(ξ)`, one of the two
conditions for a symbol to be in `X`. The main result is `Breakdown.Freq.freqTrConjSym`: if
`FieldOpRealized` holds, then `reflConj (freqTrR (complexify g)) = freqTrR (complexify g)` for every
`g` in `L²(ℝ³; ℝ³)`. `NavierStokes.Unforced.FreqTr.Realization` passes it to
`Breakdown.Freq.embedMem` and `Breakdown.Freq.h1Consistency`.

## Motivation

A symbol belongs to the space `X` only if `g(-ξ) = conj g(ξ)`, the condition that makes its
field real. Does the Fourier transform of every real field in `L²` satisfy it? The module
proves this; the membership of embedded fields in `X` needs it. It serves the realization of
the equations on the Fourier side (step 1 of the chain; question `unforced`). Every headline
chain reaches it.

## The idea

For an integrable real field `f` the integral formula gives `conj f̂(-ξ) = f̂(ξ)`, because
conjugation turns `e^{2πi x·ξ}` into `e^{-2πi x·ξ}` and leaves `f(x)` fixed. So the identity
holds for Schwartz fields. Both sides of `reflConj (F g) = F g` are continuous in `g`, and
Schwartz fields are dense in `L²`, so the identity holds for every `g` in `L²`.

## Main results

* **all** `Breakdown.Freq.freqTrConjSym`: if `FieldOpRealized` holds, then for every real field
  `g` in `L²`, `reflConj (freqTrR (complexify g)) = freqTrR (complexify g)`.
* **general lemma** `Breakdown.Freq.Internal.FreqTrConjSym.conjVec_freqTr_neg`: for an integrable
  real field `f`, `conj f̂(-ξ) = f̂(ξ)` at every `ξ`.
* **all** `Breakdown.Freq.Internal.FreqTrConjSym.reflConj_freqTr_rapid`: the identity for a
  real Schwartz field.
* **general lemma** `Breakdown.Freq.Internal.FreqTrConjSym.complexify_toLp`,
  `Breakdown.Freq.freqTrR_toLp` (in `NavierStokes.Unforced.FreqTr.Basic`): for a Schwartz field, the
  complexification and the Fourier transform of its class in `L²` are the classes of the
  complexified function and of its Fourier transform.

## Relations

The hypothesis is the statement `Breakdown.Freq.FieldOpRealized`, proved in
`NavierStokes.Unforced.FreqTr.FieldOp`. `NavierStokes.Unforced.FreqTr.Realization` uses the
theorem for `Breakdown.Freq.embedMem` and `Breakdown.Freq.h1Consistency`. It is used in ten
modules, among them `NavierStokes.Unforced.Cert.ProjectionSpec`,
`NavierStokes.Unforced.Cert.SliceFieldsIsometry`, `NavierStokes.Unforced.Cert.TestDense` and
`NavierStokes.Unforced.Torus.Main`.

The module uses the shared lemma `Breakdown.Freq.reflConj_ae` of
`NavierStokes.Unforced.FreqTr.Statements`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.FieldOp` proves the hypothesis.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform RealInnerProductSpace

noncomputable section

namespace Breakdown.Freq

namespace Internal.FreqTrConjSym

/-- For an integrable real field `f`, `conj f̂(-ξ) = f̂(ξ)` at every `ξ`. -/
theorem conjVec_freqTr_neg (f : Space → Space) (hf : Integrable f) (ξ : Space) :
    conjVec (𝓕 (fun x => complexifyVec (f x)) (-ξ)) = 𝓕 (fun x => complexifyVec (f x)) ξ := by
  have hi : Integrable (fun v : Space => 𝐞 (-⟪v, -ξ⟫) • complexifyVec (f v)) := by
    rw [Real.fourierIntegral_convergent_iff]
    exact complexifyVec.integrable_comp hf
  rw [Real.fourier_eq, Real.fourier_eq, ← conjVec.integral_comp_comm hi]
  congr 1
  ext v i
  simp [conjVec, complexifyVec, Circle.smul_def, Real.fourierChar_apply]
  left
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  exact Or.inl (map_ofNat _ 2)

theorem complexify_toLp (φ : SchwartzMap Space Space) :
    complexify (φ.toLp 2) = (SchwartzMap.postcompCLM (𝕜 := ℝ) complexifyVec φ).toLp 2 := by
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec (φ.toLp 2),
    φ.coeFn_toLp (p := 2) two_ne_zero volume, (SchwartzMap.postcompCLM (𝕜 := ℝ) complexifyVec φ).coeFn_toLp (p := 2) two_ne_zero volume]
    with x hx1 hx2 hx3
  rw [complexify, hx1, hx3, hx2, SchwartzMap.postcompCLM_apply]

/-- If `FieldOpRealized` holds, then for every real Schwartz field `φ`, `reflConj (freqTrR
(complexify (φ.toLp 2))) = freqTrR (complexify (φ.toLp 2))`. -/
theorem reflConj_freqTr_rapid (h1 : FieldOpRealized) (φ : SchwartzMap Space Space) :
    reflConj (freqTrR (complexify (φ.toLp 2))) = freqTrR (complexify (φ.toLp 2)) := by
  rw [complexify_toLp, freqTrR_toLp]
  set ψ := SchwartzMap.postcompCLM (𝕜 := ℝ) complexifyVec φ
  apply Lp.ext
  have hneg : (((𝓕 ψ).toLp 2 : L2C) : Space → Coef) ∘ (fun ξ => -ξ) =ᵐ[volume]
      ((𝓕 ψ : SchwartzMap Space Coef) : Space → Coef) ∘ (fun ξ => -ξ) :=
    ((𝓕 ψ).coeFn_toLp (p := 2) two_ne_zero volume).comp_tendsto
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.tendsto_ae
  filter_upwards [reflConj_ae h1 ((𝓕 ψ).toLp 2), hneg, (𝓕 ψ).coeFn_toLp (p := 2) two_ne_zero volume] with ξ ha hb hc
  rw [ha, hc]
  simp only [Function.comp] at hb
  rw [hb, SchwartzMap.fourier_coe]
  have hψ : (ψ : Space → Coef) = fun x => complexifyVec (φ x) :=
    funext fun x => SchwartzMap.postcompCLM_apply _ _ _
  rw [hψ]
  exact conjVec_freqTr_neg φ (φ.integrable) ξ

end Internal.FreqTrConjSym

/-- If `FieldOpRealized` holds, then for every real field `g` in `L²`,
`reflConj (freqTrR (complexify g)) = freqTrR (complexify g)`. -/
theorem freqTrConjSym (h1 : FieldOpRealized) :
    FreqTrConjSym := by
  intro g
  have hd := SchwartzMap.denseRange_toLpCLM (E := Space) (F := Space) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top
  have heq := hd.equalizer (g := fun g => reflConj (freqTrR (complexify g)))
    (h := fun g => freqTrR (complexify g)) (reflConj.comp (freqTrR.comp complexify)).continuous
    (freqTrR.comp complexify).continuous
    (funext fun φ => Internal.FreqTrConjSym.reflConj_freqTr_rapid h1 φ)
  exact congrFun heq g

end Breakdown.Freq
