/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StNiceEmbed
public import NavierStokes.Unforced.FreqTr.NiceApprox
public import PDE.Analysis.Complex.Definitions

/-!
# Multipliers act on nice symbols; the embedding of `-Δφ` and of `(-Δ)^α φ` for a nice field

## Motivation

The weak form of the fractional equations pairs the solution with `(-Δ)^α φ` and with `-Δφ`
for a nice field `φ`. In the space `Freq.X` these must be read as multipliers applied to the
embedding of `φ`. This module proves that reading. It serves the step "a weak solution is a
mild solution" of the analogue with fractional dissipation (question `unforced`). The cell
layer of the unforced equations also reaches it.

## The idea

A nice symbol `m` is smooth with compact support, vanishes near the origin, is conjugate
symmetric and orthogonal to `ξ`. A real function `c` that is smooth away from the origin and
even keeps all five properties when it multiplies `m`. This applies to `4π²|ξ|²`, the symbol of
`-Δ`, and to `(2π|ξ|)^{2α}`. The field `-Δ(niceField m)` is the nice field of `4π²|ξ|² m`:
the nice field is a Schwartz field, the transform of its Laplacian is `4π²|ξ|² m`, and
Fourier inversion applies. With the symbol of the embedding of a nice field, `2π|ξ| m`
(`NiceEmbedSymbol`), the embeddings of `φ`, `-Δφ` and `(-Δ)^α φ` are related by the two
multipliers almost everywhere.

## Main results

* **all** `Breakdown.Freq.fracNiceEmbedPower`: let `1 < α < 3/2`. Assume `NiceEmbedSymbol` and
  the symbol formula `fractionalPowerAt α (niceField m) = niceField ((2π|ξ|)^{2α} m)` for every
  nice symbol `m`. Then `FracNiceEmbedPower α` holds: for a nice field `φ`,
  `IsSspOf (embedX φ) (embedX (negSsp φ))` and
  `IsFracOf α (embedX φ) (embedX (fractionalPowerAt α φ))`.
* **general lemma** `Breakdown.Freq.FracInternal.NiceEmbed.isNiceSymbol_smul`: if `m` is a nice
  symbol and `c` is real, smooth at every `ξ ≠ 0` and even, then `c m` is a nice symbol.
* **general lemma** `Breakdown.Freq.FracInternal.NiceEmbed.isNiceSymbol_frac`,
  `Breakdown.Freq.FracInternal.NiceEmbed.isNiceSymbol_traceSecondDeriv`: `(2π|ξ|)^{2α} m` and
  `sspFactor ξ • m ξ`, that is `4π²|ξ|² m`, are nice symbols when `m` is.
* **general lemma** `Breakdown.Freq.FracInternal.NiceEmbed.negTraceSecondDeriv_niceField`: for a
  nice symbol `m`, `negSsp (niceField m) = niceField (4π²|ξ|² m)`.

## Relations

`Breakdown.Freq.FracNiceEmbedPower` is defined in `NavierStokes.Unforced.Frac.StNiceEmbed`; the
module uses `NavierStokes.Unforced.FreqTr.NiceApprox`. The end theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, `NavierStokes.Unforced.Frac.TorusBlowupExports` and
`NavierStokes.Unforced.FracCert.MildProfileOrbit`. The lemmas on symbols are used by
`NavierStokes.Unforced.Frac.NNiceField` and by modules of the folder `FracCert`.

The module uses the shared lemma `Breakdown.Freq.realVec_complexifyVec` of
`NavierStokes.Unforced.FreqTr.Basic`.

## What stays open

Nothing beyond the two hypotheses of the end theorem, which `Breakdown.Freq.niceEmbedSymbol`
and `Breakdown.Freq.fracPower_niceField` supply.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff SchwartzMap FourierTransform

noncomputable section

namespace Breakdown.Freq

namespace FracInternal.NiceEmbed

open Internal.NiceApprox

theorem isNiceSymbol_smul {m : Space → Coef} (hm : IsNiceSymbol m) (c : Space → ℝ)
    (hc : ∀ ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ c ξ) (hsym : ∀ ξ, c (-ξ) = c ξ) :
    IsNiceSymbol (fun ξ => c ξ • m ξ) := by
  obtain ⟨hs, hcs, ⟨r, hr, hz⟩, hconj, hdiv⟩ := hm
  refine ⟨?_, hcs.mono (fun ξ hξ h0 => hξ (by simp [h0])),
    ⟨r, hr, fun ξ hξ => by simp [hz ξ hξ]⟩, fun ξ => ?_, fun ξ => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro ξ
    rcases lt_or_ge ‖ξ‖ r with h | h
    · have hev : (fun ξ => c ξ • m ξ) =ᶠ[nhds ξ] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
        simp [hz y hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : ξ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at h
        linarith
      exact (hc ξ hne).smul hs.contDiffAt
  · show c (-ξ) • m (-ξ) = conjVec (c ξ • m ξ)
    rw [hsym, hconj, map_smul]
  · have h := hdiv ξ
    have e : ∑ i : Fin 3, ((ξ i : ℝ) : ℂ) * (c ξ • m ξ) i =
        (c ξ : ℂ) * ∑ i : Fin 3, ((ξ i : ℝ) : ℂ) * m ξ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [PiLp.smul_apply, Complex.real_smul]
      ring
    rw [e, h, mul_zero]

theorem isNiceSymbol_traceSecondDeriv {m : Space → Coef} (hm : IsNiceSymbol m) :
    IsNiceSymbol (fun ξ => sspFactor ξ • m ξ) :=
  isNiceSymbol_smul hm sspFactor
    (fun ξ hξ => contDiffAt_const.mul ((contDiffAt_norm ℝ hξ).pow 2))
    (fun ξ => by simp [sspFactor])

theorem isNiceSymbol_frac (α : ℝ) {m : Space → Coef} (hm : IsNiceSymbol m) :
    IsNiceSymbol (fun ξ => ((2 * π * ‖ξ‖) ^ (2 * α) : ℝ) • m ξ) :=
  isNiceSymbol_smul hm (fun ξ => (2 * π * ‖ξ‖) ^ (2 * α))
    (fun ξ hξ => by
      have hp : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      exact (contDiffAt_const.mul (contDiffAt_norm ℝ hξ)).rpow_const_of_ne (by positivity))
    (fun ξ => by simp)

theorem negTraceSecondDeriv_niceField {m : Space → Coef} (hm : IsNiceSymbol m) :
    negSsp (niceField m) = niceField (fun ξ => sspFactor ξ • m ξ) := by
  set a : 𝓢(Space, Coef) := hm.2.1.toSchwartzMap hm.1 with ha
  have haf : ⇑a = m := rfl
  set Ac : 𝓢(Space, Coef) := 𝓕⁻ a with hAc
  set G : 𝓢(Space, Space) := SchwartzMap.postcompCLM realVec Ac with hG
  have hcG : ∀ x, complexifyVec (G x) = Ac x := by
    intro x
    rw [hG, SchwartzMap.postcompCLM_apply]
    exact complexifyVec_realVec
      (freqTrInv_conj a (fun ξ => by rw [haf]; exact hm.2.2.2.1 ξ) x)
  have hφ : niceField m = ⇑G := by
    funext x
    rw [hG, SchwartzMap.postcompCLM_apply, hAc, SchwartzMap.fourierInv_coe, haf]
    rfl
  set H : 𝓢(Space, Coef) := SchwartzMap.postcompCLM complexifyVec (negSspS G) with hH
  have hHf : ⇑H = fun x => complexifyVec (negSsp G x) := by
    funext x
    rw [hH, SchwartzMap.postcompCLM_apply, negSspS_apply]
  have hcGf : (fun x => complexifyVec (G x)) = ⇑Ac := funext hcG
  set FH : 𝓢(Space, Coef) := 𝓕 H with hFHdef
  have hFH : ⇑FH = fun ξ => sspFactor ξ • m ξ := by
    funext ξ
    rw [hFHdef, SchwartzMap.fourier_coe, hHf, freqTr_negSsp, hcGf, hAc, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_fourierInv_eq, haf]
  set IH : 𝓢(Space, Coef) := 𝓕⁻ FH with hIH
  have hx : ∀ x, IH x = H x := fun x => by
    rw [hIH, hFHdef, FourierTransform.fourierInv_fourier_eq]
  rw [hφ]
  funext x
  have e : niceField (fun ξ => sspFactor ξ • m ξ) x = realVec (IH x) := by
    rw [hIH, SchwartzMap.fourierInv_coe, hFH]
    rfl
  rw [e, hx, hHf, realVec_complexifyVec]

end FracInternal.NiceEmbed

open FracInternal.NiceEmbed in
theorem fracNiceEmbedPower (α : ℝ) (_hα : 1 < α) (_hα2 : α < 3 / 2) (h2 : NiceEmbedSymbol)
    (h3 : ∀ m, IsNiceSymbol m → fractionalPowerAt α (niceField m) =
      niceField (fun ξ => ((2 * π * ‖ξ‖) ^ (2 * α) : ℝ) • m ξ)) : FracNiceEmbedPower α := by
  rintro φ ⟨m, hm, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [negTraceSecondDeriv_niceField hm]
    filter_upwards [h2 m hm, h2 _ (isNiceSymbol_traceSecondDeriv hm)] with ξ h0 h1
    rw [h1, h0]
    exact smul_comm _ _ _
  · rw [h3 m hm]
    filter_upwards [h2 m hm, h2 _ (isNiceSymbol_frac α hm)] with ξ h0 h1
    rw [h1, h0]
    exact smul_comm _ _ _

end Breakdown.Freq
