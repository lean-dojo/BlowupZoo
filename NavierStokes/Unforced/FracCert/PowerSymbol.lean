/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.PowerSymbolSplit
public import NavierStokes.Unforced.FreqTr.FreqTrConjSym
public import NavierStokes.Unforced.FreqTr.FieldOp
public import NavierStokes.Unforced.FreqTr.VelocityInjective
public import NavierStokes.Unforced.FreqTr.NiceApprox
public import NavierStokes.Unforced.Frac.NNiceField
public import NavierStokes.Unforced.Frac.OpExports
public import NavierStokes.Unforced.FracCert.DefsLemmas
import PDE.Analysis.Integration.CompactPairing
public import PDE.Analysis.Complex.Definitions

/-!
# The Fourier symbol of the weak fractional power of a field of second order

## Motivation

A certificate knows the fractional power `(-Δ)^α v` of a perturbation only as a weak object: a
field `P` in `L²` with `∫ ⟨P, φ⟩ = ∫ ⟨v, (-Δ)^α φ⟩` for test fields `φ`. The energy estimates
are made on the Fourier side, where they need `P̂ = (2π|ξ|)^{2α-2}` times the symbol of `-Δv`.
This module proves this identity. It serves the linear estimates of the steady certificate in
the analogue with fractional dissipation (question `unforced`); a module of the folder
`FracCell` uses it too.

## The idea

Two locally integrable symbols with the symmetry of real fields are equal almost everywhere
if they have the same pairing with every band symbol, a smooth symbol with compact support
away from zero and the symmetry of a real field. The field of a band symbol `m` is a Schwartz
field. For it, the formula of Parseval gives `∫ ⟨P, field m⟩ = ∫ ⟨P̂, m⟩`; the weak power
identity, extended to Schwartz fields, gives `∫ ⟨P, field m⟩ = ∫ ⟨v, (-Δ)^α field m⟩`; the
fractional power of the field of `m` is `-Δ` of the field of `(2π|ξ|)^{2α-2} m`; and the weak
second derivative of `v` moves `-Δ` to `v`. Together the two symbols have the same pairing
with `m`.

## Main results

* **all** `Breakdown.SteadyCert.weakPowerSymbol_of_band`: assume `BandWeakPowerStatement` and
  `BandSecondPairStatement` (a third hypothesis is not used). Then for `1 < α < 3/2`, a field
  of second order `(v, G, H)` and a weak fractional power `P` of `v`, the symbol of `P` equals
  `(2π|ξ|)^{2α-2}` times the symbol of minus the trace of `H`, almost everywhere
  (`WeakPowerSymbolStatement`).
* **all** `Breakdown.SteadyCert.PowerSymbolInternal.bandWeakPower_of`,
  `Breakdown.SteadyCert.PowerSymbolInternal.bandSecondPair_of`: the two hypotheses follow from
  the same identities for Schwartz fields (`RapidWeakPowerStatement`,
  `RapidSecondPairStatement`).
* **general lemma** `Breakdown.SteadyCert.PowerSymbolInternal.bandUnique`: the uniqueness statement
  above (`BandUniqueStatement`).
* **general lemma** `Breakdown.SteadyCert.PowerSymbolInternal.bandPair`: for `F` in `L²` and a band
  symbol `m`, `∫ ⟨F, niceField m⟩ = ∫ ⟨F̂, m⟩` (`BandPairStatement`).
* **general lemma** `Breakdown.SteadyCert.PowerSymbolInternal.symbolConjSym`: the symbol of a real
  field satisfies `F̂(-ξ) = conj F̂(ξ)` almost everywhere (`SymbolConjSymStatement`).
* **general lemma** `Breakdown.SteadyCert.PowerSymbolInternal.band_field`: the field of a band
  symbol `m` is a Schwartz field whose Fourier transform is `m`.
* **general lemma** `Breakdown.SteadyCert.PowerSymbolInternal.band_power`: for `1 < α < 3/2`, the
  fractional power of the field of a band symbol `m` is the field of `(2π|ξ|)^{2α} m`.
* **general lemma** `Breakdown.SteadyCert.PowerSymbolInternal.bandScale`,
  `Breakdown.SteadyCert.PowerSymbolInternal.bandPowerTrace`: a band symbol times `(2π|ξ|)^s`,
  `s > 0`, is a band symbol; the fractional power of the field of `m` is `-Δ` of the field of
  `(2π|ξ|)^{2α-2} m`.

There are 8 further lemmas.

## Relations

The propositions are defined in `NavierStokes.Unforced.FracCert.PowerSymbolSplit` and
`NavierStokes.Unforced.FracCert.StFree`. The identities for Schwartz fields are proved in
`NavierStokes.Unforced.FracCert.PowerSymbolRapid` and
`NavierStokes.Unforced.FracCert.SecondPairRapid`. The module uses the fractional power of a
nice field from `NavierStokes.Unforced.Frac.OpExports`. `NavierStokes.Unforced.FracCert.Main`,
`NavierStokes.Unforced.FracCert.HeldStateLimitBBound` and
`NavierStokes.Unforced.FracCell.ReductionAdjointPowerPairing` use the three theorems.

## What stays open

Nothing beyond the two hypotheses, which the modules named above prove.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal SchwartzMap FourierTransform
open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace SteadyCert

namespace PowerSymbolInternal

theorem inner_conjVec (a b : Coef) :
    inner ℝ (Freq.conjVec a) (Freq.conjVec b) = inner ℝ a b := by
  refine (real_inner_eq_re_inner ℂ _ _).trans (Eq.trans ?_ (real_inner_eq_re_inner ℂ _ _).symm)
  simp only [PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Freq.conjVec]

theorem band_of_scalar {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ {0}ᶜ) (w : Coef) :
    IsBandSymbol (fun ξ => g ξ • w + g (-ξ) • Freq.conjVec w) := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  have h0 : (0 : Space) ∉ tsupport g := fun h => hgU h rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport g).isOpen_compl 0 h0
  have zero_of : ∀ ξ, ξ ∉ tsupport g → g ξ = 0 := fun ξ h => image_eq_zero_of_notMem_tsupport h
  refine ⟨?_, ?_, ⟨ε, hε, fun ξ hξ => ?_⟩, fun ξ => ?_⟩
  · exact (hg.smul contDiff_const).add ((hg.comp contDiff_neg).smul contDiff_const)
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) fun ξ hξ => ?_
    have h1 : ξ ∉ tsupport g := fun h => hξ (hR h)
    have h2 : -ξ ∉ tsupport g := fun h => hξ (by simpa [Metric.mem_closedBall] using hR h)
    simp [zero_of ξ h1, zero_of (-ξ) h2]
  · have h1 : ξ ∉ tsupport g := fun h => hball (by simpa [Metric.mem_ball] using hξ) h
    have h2 : -ξ ∉ tsupport g := fun h => hball (by simpa [Metric.mem_ball] using hξ) h
    simp [zero_of ξ h1, zero_of (-ξ) h2]
  · simp only [neg_neg, map_add, map_smul, Freq.conjVec_conjVec]
    abel

theorem integral_band_scalar {f : Space → Coef} (hf : LocallyIntegrable f volume)
    (ef : ∀ᵐ ξ ∂volume, f (-ξ) = Freq.conjVec (f ξ)) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (w : Coef) :
    ∫ ξ, inner ℝ (f ξ) (g ξ • w + g (-ξ) • Freq.conjVec w) = 2 * ∫ ξ, inner ℝ (g ξ • f ξ) w := by
  have hI1 : Integrable (fun ξ => inner ℝ (g ξ • f ξ) w) :=
    (hf.integrable_smul_left_of_hasCompactSupport hg.continuous hgc).inner_const w
  have hneg : Integrable (fun ξ => inner ℝ (g (-ξ) • f ξ) (Freq.conjVec w)) := by
    have h2 : Integrable (fun ξ => inner ℝ (g ξ • f (-ξ)) (Freq.conjVec w)) := by
      refine hI1.congr ?_
      have ef' : ∀ᵐ ξ ∂volume, f (-ξ) = Freq.conjVec (f ξ) := ef
      filter_upwards [ef'] with ξ hξ
      rw [hξ, real_inner_smul_left, real_inner_smul_left, inner_conjVec]
    have := h2.comp_neg
    simpa using this
  have hsplit : ∀ ξ, inner ℝ (f ξ) (g ξ • w + g (-ξ) • Freq.conjVec w) =
      inner ℝ (g ξ • f ξ) w + inner ℝ (g (-ξ) • f ξ) (Freq.conjVec w) := fun ξ => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_left]
  simp_rw [hsplit]
  rw [integral_add hI1 hneg, two_mul]
  congr 1
  rw [← integral_neg_eq_self]
  refine integral_congr_ae ?_
  filter_upwards [ef] with ξ hξ
  rw [neg_neg, hξ, real_inner_smul_left, real_inner_smul_left, inner_conjVec]

end PowerSymbolInternal

open PowerSymbolInternal in
theorem PowerSymbolInternal.bandUnique : BandUniqueStatement := by
  intro g₁ g₂ h₁ h₂ e₁ e₂ hI
  set f : Space → Coef := fun ξ => g₁ ξ - g₂ ξ with hfdef
  have hf : LocallyIntegrable f volume := h₁.sub h₂
  have ef : ∀ᵐ ξ ∂volume, f (-ξ) = Freq.conjVec (f ξ) := by
    filter_upwards [e₁, e₂] with ξ a b
    simp only [hfdef, a, b, map_sub]
  have key : ∀ m, IsBandSymbol m → ∫ ξ, inner ℝ (f ξ) (m ξ) = 0 := by
    intro m hm
    have hmc : Continuous m := hm.1.continuous
    have i1 := MeasureTheory.LocallyIntegrable.integrable_inner_right_of_hasCompactSupport h₁ hmc hm.2.1
    have i2 := MeasureTheory.LocallyIntegrable.integrable_inner_right_of_hasCompactSupport h₂ hmc hm.2.1
    simp only [hfdef, inner_sub_left]
    rw [integral_sub i1 i2, hI m hm, sub_self]
  have hz : ∀ᵐ ξ ∂volume, ξ ∈ ({0}ᶜ : Set Space) → f ξ = 0 := by
    refine isOpen_compl_singleton.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrableOn _) fun g hg hgc hgU => ?_
    have hint : Integrable (fun ξ => g ξ • f ξ) :=
      hf.integrable_smul_left_of_hasCompactSupport hg.continuous hgc
    have hw : ∀ w : Coef, inner ℝ (∫ ξ, g ξ • f ξ) w = 0 := by
      intro w
      have h0 := key _ (band_of_scalar hg hgc hgU w)
      rw [integral_band_scalar hf ef hg hgc w] at h0
      have hc : ∫ ξ, inner ℝ w (g ξ • f ξ) = ∫ ξ, inner ℝ (g ξ • f ξ) w :=
        integral_congr_ae (ae_of_all _ fun ξ => real_inner_comm _ _)
      rw [real_inner_comm, ← integral_inner hint w, hc]
      linarith
    exact inner_self_eq_zero.mp (hw _)
  have h0 : ∀ᵐ ξ ∂(volume : Measure Space), ξ ≠ 0 := by
    have : (volume : Measure Space) {0} = 0 := measure_singleton 0
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with ξ hξ
    simpa using hξ
  filter_upwards [hz, h0] with ξ a b
  exact sub_eq_zero.mp (a b)


theorem PowerSymbolInternal.symbolConjSym : SymbolConjSymStatement := by
  intro F
  have hH : Freq.reflConj (fieldSymbol F) = fieldSymbol F :=
    Freq.freqTrConjSym Freq.fieldOpRealized (Freq.toLpOrZero 2 F)
  have hae : (Freq.reflConj (fieldSymbol F) : Space → Coef) =ᵐ[volume]
      fun ξ => Freq.conjVec ((fieldSymbol F : Space → Coef) (-ξ)) :=
    Freq.fieldOpRealized (ContinuousLinearEquiv.neg ℝ) (fun _ => Freq.conjVec) ‖Freq.conjVec‖
      aestronglyMeasurable_const (fun _ => le_rfl) (fieldSymbol F)
  rw [hH] at hae
  have h2 := (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae hae
  filter_upwards [h2] with ξ hξ
  simpa using hξ

theorem PowerSymbolInternal.bandScale : BandScaleStatement := by
  intro s hs m hm
  obtain ⟨hsm, hcs, ⟨r, hr, hz⟩, hh⟩ := hm
  refine ⟨?_, ?_, ⟨r, hr, fun ξ hξ => by simp [hz ξ hξ]⟩, fun ξ => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ‖ξ‖ < r
    · have hev : (fun η => freqPow s η • m η) =ᶠ[nhds ξ] fun _ => (0 : Coef) := by
        have hopen : IsOpen {η : Space | ‖η‖ < r} := isOpen_lt continuous_norm continuous_const
        filter_upwards [hopen.mem_nhds hξ] with η hη
        simp [hz η hη]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have h0 : ξ ≠ 0 := by
        intro h
        apply hξ
        simpa [h] using hr
      have hn : ContDiffAt ℝ ∞ (fun η : Space => 2 * π * ‖η‖) ξ :=
        contDiffAt_const.mul (contDiffAt_norm ℝ h0)
      have hne : 2 * π * ‖ξ‖ ≠ 0 := by
        have := norm_pos_iff.mpr h0
        positivity
      have hp : ContDiffAt ℝ ∞ (fun η : Space => freqPow s η) ξ := by
        unfold freqPow
        exact hn.rpow_const_of_ne hne
      exact hp.smul (hsm.contDiffAt)
  · refine hcs.mono fun ξ hξ => ?_
    rw [Function.mem_support] at hξ ⊢
    intro h0
    exact hξ (by simp [h0])
  · simp only [freqPow, norm_neg, hh, map_smul]

theorem PowerSymbolInternal.bandPair : BandPairStatement := by
  intro F hF m hm
  set Mc : 𝓢(Space, Coef) := hm.2.1.toSchwartzMap hm.1 with hMc
  have hMf : ⇑Mc = m := rfl
  have conjSym : ∀ ξ, Mc (-ξ) = Freq.conjVec (Mc ξ) := fun ξ => hm.2.2.2 ξ
  set φ : 𝓢(Space, Space) := SchwartzMap.postcompCLM Freq.realVec (𝓕⁻ Mc) with hφ
  have hφf : ⇑φ = Freq.niceField m := by
    funext x
    rw [hφ, SchwartzMap.postcompCLM_apply, SchwartzMap.fourierInv_coe, hMf]
    rfl
  have hψ : SchwartzMap.postcompCLM (𝕜 := ℝ) Freq.complexifyVec φ = 𝓕⁻ Mc := by
    ext x : 1
    rw [SchwartzMap.postcompCLM_apply, hφ, SchwartzMap.postcompCLM_apply]
    exact Freq.complexifyVec_realVec
      (Freq.Internal.NiceApprox.freqTrInv_conj Mc conjSym x)
  have hT : Freq.freqTrR (Freq.complexify (φ.toLp 2)) = Mc.toLp 2 := by
    rw [Freq.Internal.FreqTrConjSym.complexify_toLp, Freq.freqTrR_toLp, hψ,
      FourierTransform.fourier_fourierInv_eq]
  have hFl : Freq.toLpOrZero 2 F = hF.toLp F := by
    simp [Freq.toLpOrZero, hF]
  have hiso : ∀ a b : Freq.L2C, inner ℝ (Freq.freqTrR a) (Freq.freqTrR b) = inner ℝ a b := by
    intro a b
    rw [Freq.Internal.VelocityInjective.l2c_real_inner, Freq.Internal.VelocityInjective.l2c_real_inner]
    exact congrArg _ (Freq.freqTrL2.inner_map_map a b)
  have key : inner ℝ (hF.toLp F) (φ.toLp 2) = inner ℝ (fieldSymbol F) (Mc.toLp 2) := by
    rw [← Freq.Internal.VelocityInjective.complexify_inner, ← hiso, hT, fieldSymbol, hFl]
  rw [L2.inner_def, L2.inner_def] at key
  have e1 : ∫ y, inner ℝ (F y) (Freq.niceField m y) = ∫ y, inner ℝ ((hF.toLp F) y) ((φ.toLp 2) y) := by
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, φ.coeFn_toLp (p := 2) two_ne_zero volume] with y h1 h2
    rw [h1, h2, hφf]
  have e2 : ∫ ξ, inner ℝ ((fieldSymbol F : Space → Coef) ξ) ((Mc.toLp 2) ξ) =
      ∫ ξ, inner ℝ ((fieldSymbol F : Space → Coef) ξ) (m ξ) := by
    refine integral_congr_ae ?_
    filter_upwards [Mc.coeFn_toLp (p := 2) two_ne_zero volume] with ξ h
    rw [h, hMf]
  rw [e1, key, e2]

namespace PowerSymbolInternal

open Freq Freq.Internal.NiceApprox Freq.FracInternal.NiceEmbed

theorem band_field {m : Space → Coef} (hm : IsBandSymbol m) :
    ∃ G : 𝓢(Space, Space), ⇑G = niceField m ∧ 𝓕 (fun x => complexifyVec (G x)) = m := by
  set a : 𝓢(Space, Coef) := hm.2.1.toSchwartzMap hm.1 with ha
  have haf : ⇑a = m := rfl
  refine ⟨SchwartzMap.postcompCLM realVec (𝓕⁻ a), ?_, ?_⟩
  · funext x
    rw [SchwartzMap.postcompCLM_apply, SchwartzMap.fourierInv_coe, haf]
    rfl
  · have e : (fun x => complexifyVec (SchwartzMap.postcompCLM realVec (𝓕⁻ a) x)) = ⇑(𝓕⁻ a : 𝓢(Space, Coef)) := by
      funext x
      rw [SchwartzMap.postcompCLM_apply]
      exact Freq.complexifyVec_realVec (freqTrInv_conj a (fun ξ => hm.2.2.2 ξ) x)
    rw [e, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    exact haf

theorem band_eq_of_transform {f : Space → Space} (hc : Continuous f) (hi : Integrable f)
    {n : Space → Coef} (hn : IsBandSymbol n) (hF : 𝓕 (fun x => complexifyVec (f x)) = n) :
    f = niceField n := by
  have hint : Integrable (𝓕 (fun x => complexifyVec (f x))) := by
    rw [hF]
    exact (hn.2.1.toSchwartzMap hn.1).integrable
  have h : 𝓕⁻ (𝓕 (fun x => complexifyVec (f x))) = fun x => complexifyVec (f x) :=
    Continuous.fourierInv_fourier_eq (complexifyVec.continuous.comp hc)
      (complexifyVec.integrable_comp hi) hint
  funext x
  have hx := congrFun h x
  rw [hF] at hx
  rw [niceField, hx]
  exact (Freq.realVec_complexifyVec (f x)).symm

theorem band_negSecondTrace {m : Space → Coef} (hm : IsBandSymbol m)
    (hm' : IsBandSymbol (fun ξ => sspFactor ξ • m ξ)) :
    negSsp (niceField m) = niceField (fun ξ => sspFactor ξ • m ξ) := by
  obtain ⟨G, hG, hT⟩ := band_field hm
  rw [← hG, ← negSspS_apply]
  refine band_eq_of_transform (negSspS G).continuous (negSspS G).integrable hm' ?_
  funext ξ
  rw [negSspS_apply, freqTr_negSsp, hT]

theorem band_power {α : ℝ} (hα : 1 < α) (hα2 : α < 3 / 2) {m : Space → Coef} (hm : IsBandSymbol m)
    (hm' : IsBandSymbol (fun ξ => freqPow (2 * α) ξ • m ξ)) :
    fractionalPowerAt α (niceField m) = niceField (fun ξ => freqPow (2 * α) ξ • m ξ) := by
  obtain ⟨G, hG, hT⟩ := band_field hm
  rw [← hG]
  refine band_eq_of_transform (FracInternal.NiceField.continuous_fracPower α hα hα2 G)
    (FracInternal.NiceField.integrable_fracPower α hα hα2 G) hm' ?_
  funext ξ
  rw [symbol α hα hα2 G ξ, hT, Complex.coe_smul]
  rfl

end PowerSymbolInternal

open PowerSymbolInternal in
theorem PowerSymbolInternal.bandPowerTrace (hS : BandScaleStatement) : BandPowerTraceStatement := by
  intro α hα hα2 m hm
  have hs : (0 : ℝ) < 2 * α - 2 := by linarith
  have h1 := hS (2 * α - 2) hs m hm
  have h2 := hS (2 * α) (by linarith) m hm
  have he : (fun ξ => Freq.sspFactor ξ • (fun ξ => freqPow (2 * α - 2) ξ • m ξ) ξ) =
      fun ξ => freqPow (2 * α) ξ • m ξ := by
    funext ξ
    by_cases h0 : ξ = 0
    · obtain ⟨r, hr, hz⟩ := hm.2.2.1
      simp [hz ξ (by simpa [h0] using hr)]
    · have hp : 0 < 2 * π * ‖ξ‖ := by
        have := norm_pos_iff.mpr h0
        positivity
      rw [smul_smul]
      congr 1
      simp only [Freq.sspFactor, freqPow]
      have key : (2 * π * ‖ξ‖) ^ (2 * α) = (2 * π * ‖ξ‖) ^ (2 : ℝ) * (2 * π * ‖ξ‖) ^ (2 * α - 2) := by
        rw [← Real.rpow_add hp]
        ring_nf
      rw [key, Real.rpow_two]
      ring
  rw [band_power hα hα2 hm h2, ← he, band_negSecondTrace h1 (he ▸ h2)]

theorem weakPowerSymbol_of_band (_h1 : SecondSymbolEnergyStatement) (hA : BandWeakPowerStatement)
    (hB : BandSecondPairStatement) :
    WeakPowerSymbolStatement := by
  intro α hα hα2 k v G H P hv hP
  have hs : (0 : ℝ) < 2 * α - 2 := by linarith
  have hcont : Continuous (fun ξ : Space => freqPow (2 * α - 2) ξ) := by
    unfold freqPow
    exact (continuous_const.mul continuous_norm).rpow_const (fun _ => Or.inr hs.le)
  have hsec : secondSymbol H = fieldSymbol (negSecondTrace H) := rfl
  refine PowerSymbolInternal.bandUnique _ _ ?_ ?_ ?_ ?_ ?_
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact ((Lp.memLp _).locallyIntegrable (by norm_num)).continuous_smul hcont
  · exact PowerSymbolInternal.symbolConjSym P
  · filter_upwards [PowerSymbolInternal.symbolConjSym (negSecondTrace H)] with ξ hξ
    rw [hsec, hξ, map_smul]
    simp [freqPow, norm_neg]
  · intro m hm
    have hm' := PowerSymbolInternal.bandScale (2 * α - 2) hs m hm
    rw [← PowerSymbolInternal.bandPair P hP.1 m hm, hA α hα hα2 v P hv.measurable_velocity hv.velocity_six hP m hm,
      PowerSymbolInternal.bandPowerTrace PowerSymbolInternal.bandScale α hα hα2 m hm, hB k v G H hv _ hm']
    congr 1
    ext ξ
    rw [real_inner_smul_left, real_inner_smul_right]

open PowerSymbolInternal in
theorem PowerSymbolInternal.bandWeakPower_of (h : RapidWeakPowerStatement) : BandWeakPowerStatement := by
  intro α hα hα2 v P hv hv6 hP m hm
  obtain ⟨G, hG, -⟩ := band_field hm
  rw [← hG]
  exact h α hα hα2 v P hv hv6 hP G

open PowerSymbolInternal in
theorem PowerSymbolInternal.bandSecondPair_of (h : RapidSecondPairStatement) : BandSecondPairStatement := by
  intro k v G H hv m hm
  obtain ⟨φ, hφ, -⟩ := band_field hm
  rw [← hφ, h k v G H hv φ, hφ, PowerSymbolInternal.bandPair _ (memLp_negSecondTrace hv) m hm]
  rfl

end SteadyCert

end Breakdown
