/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StMildProfile
public import NavierStokes.Unforced.Frac.NNiceField
public import NavierStokes.Unforced.Frac.NNicePairing
public import NavierStokes.Unforced.Frac.RHeat
public import NavierStokes.Unforced.Weak.PairingVelocity
public import NavierStokes.Unforced.FreqTr.PairingEmbed
public import NavierStokes.Unforced.FreqTr.VelocityInjective
public import PDE.Analysis.Complex.Definitions

/-!
# The fractional heat flow on nice fields and its pairing with the space `X`

## Motivation

The mild form of a weak rotating profile is tested with nice fields that are moved by the
fractional heat flow. This module shows that the heat flow keeps the class of nice fields and
is symmetric for the pairing with elements of `X`. It serves the step "a weak rotating profile
is a profile" of the analogue with fractional dissipation (question `unforced`).

## The idea

A nice field is the inverse Fourier transform of a nice symbol: smooth, with compact support,
zero near the origin, with the symmetry of a real field, and orthogonal to `ξ`. Multiplication
by the heat factor `exp(-τ (2π|ξ|)^{2α})`, which is smooth away from zero, or by
`1/(4π²|ξ|²)`, keeps these properties. So `heatField α τ φ` is the nice field of the multiplied
symbol. For a nice field `ψ` and `x` in `X`, `⟨x, embed ψ⟩ = ∫ ⟨velocity x, -Δψ⟩`. The heat
flow on `X` is self-adjoint and commutes with the embedding of nice fields, which gives the
symmetry.

## Main results

* **all** `Breakdown.FracCert.niceHeat`: for `α > 1`, `τ ≥ 0` and a nice field `φ`, the field
  `heatField α τ φ` is nice, and for every `x` in `X`,
  `∫ ⟨velocity (fracHeatX α τ x), φ⟩ = ∫ ⟨velocity x, heatField α τ φ⟩` (`NiceHeatStatement`).
* **definition** `Breakdown.FracCert.MildNiceHeatInternal.heatSym`,
  `Breakdown.FracCert.MildNiceHeatInternal.traceInv`: the factors `exp(-τ (2π|ξ|)^{2α})` and
  the inverse of `4π²|ξ|²`.
* **all** `Breakdown.FracCert.MildNiceHeatInternal.isNiceSymbol_heat`,
  `Breakdown.FracCert.MildNiceHeatInternal.isNiceSymbol_traceInv`: a nice symbol times one of
  these factors is a nice symbol.
* **all** `Breakdown.FracCert.MildNiceHeatInternal.heatField_niceField`: the heat field of the
  nice field of `m` is the nice field of `heatSym α τ · m`.
* **all** `Breakdown.FracCert.MildNiceHeatInternal.negTrace_traceInv`: `-Δ` of the nice field
  of `traceInv · m` is the nice field of `m`.
* **all** `Breakdown.FracCert.MildNiceHeatInternal.pairing_nice`: for a nice `ψ` and `x` in
  `X`, `⟨x, embedX ψ⟩ = ∫ ⟨velocity x, negSsp ψ⟩`.
* **all** `Breakdown.FracCert.MildNiceHeatInternal.heat_embed`: for `τ ≥ 0`, the heat flow on
  `X` sends the embedding of the nice field of `n` to that of `heatSym α τ · n`.

## Relations

The proposition is defined in `NavierStokes.Unforced.FracCert.StMildProfile`. The proof uses
`NavierStokes.Unforced.Frac.NNiceField`, `NavierStokes.Unforced.Frac.NNicePairing` and the heat
semigroup of `NavierStokes.Unforced.Frac.RHeat`. The theorem and the lemmas are used by
`NavierStokes.Unforced.FracCert.ProfileMildForm`, `NavierStokes.Unforced.FracCert.FarFieldPairing`
and `NavierStokes.Unforced.FracCert.Main`.

## What stays open

Nothing: the statements are proved for all nice fields.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq

namespace MildNiceHeatInternal

def heatSym (α τ : ℝ) (ξ : Space) : ℝ := Real.exp (-(τ * (2 * π * ‖ξ‖) ^ (2 * α)))

def traceInv (ξ : Space) : ℝ := (sspFactor ξ)⁻¹

theorem isNiceSymbol_heat (α τ : ℝ) {m : Space → Coef} (hm : IsNiceSymbol m) :
    IsNiceSymbol (fun ξ => heatSym α τ ξ • m ξ) :=
  Freq.FracInternal.NiceEmbed.isNiceSymbol_smul hm (heatSym α τ)
    (fun ξ hξ => by
      have hp : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      have hne : 2 * π * ‖ξ‖ ≠ 0 := by positivity
      exact (contDiffAt_const.mul
        ((contDiffAt_const.mul (contDiffAt_norm ℝ hξ)).rpow_const_of_ne hne)).neg.exp)
    (fun ξ => by simp [heatSym])

theorem isNiceSymbol_traceInv {m : Space → Coef} (hm : IsNiceSymbol m) :
    IsNiceSymbol (fun ξ => traceInv ξ • m ξ) :=
  Freq.FracInternal.NiceEmbed.isNiceSymbol_smul hm traceInv
    (fun ξ hξ => by
      have hp : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      have hne : 4 * π ^ 2 * ‖ξ‖ ^ 2 ≠ 0 := by positivity
      exact (contDiffAt_const.mul ((contDiffAt_norm ℝ hξ).pow 2)).inv hne)
    (fun ξ => by simp [traceInv, sspFactor])

theorem negTrace_traceInv {m : Space → Coef} (hm : IsNiceSymbol m) :
    negSsp (niceField (fun ξ => traceInv ξ • m ξ)) = niceField m := by
  rw [Freq.FracInternal.NiceEmbed.negTraceSecondDeriv_niceField (isNiceSymbol_traceInv hm)]
  congr 1
  funext ξ
  by_cases h : ξ = 0
  · obtain ⟨r, hr, hz⟩ := hm.2.2.1
    have h0 : m ξ = 0 := hz ξ (by rw [h, norm_zero]; exact hr)
    simp [h0]
  · have hp : 0 < ‖ξ‖ := norm_pos_iff.2 h
    have hne : sspFactor ξ ≠ 0 := by unfold sspFactor; positivity
    rw [smul_smul, traceInv, mul_inv_cancel₀ hne, one_smul]

theorem heatField_niceField (α τ : ℝ) {m : Space → Coef} (hm : IsNiceSymbol m) :
    heatField α τ (niceField m) = niceField (fun ξ => heatSym α τ ξ • m ξ) := by
  funext y
  rw [← Breakdown.FracInternal.NiceField.fieldS_coe hm]
  unfold heatField
  rw [Breakdown.FracInternal.NiceField.transform_fieldS hm]
  rfl

open Freq.Internal.VelocityInjective in
theorem pairing_nice {ψ : Space → Space} (hψ : IsNiceField ψ) (x : X) :
    inner ℝ x (embedX ψ) = ∫ y, inner ℝ ((velocity x : Space → Space) y) (negSsp ψ y) := by
  have hN := Freq.niceFieldProps (5 / 4) (by norm_num) (by norm_num)
  obtain ⟨-, hψd, hψn, -, -⟩ := hN ψ hψ
  obtain ⟨⟨S, hS⟩, -, -, -, -⟩ := hN _ hψn
  have hG : MemLp (negSsp ψ) (6 / 5) volume := by rw [← hS]; exact S.memLp _ (by norm_num) _
  have hE : PairingEmbed := pairingEmbed embedNormLinear_holds.1 embedNormLinear_holds.2
  let P := (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).lpPairing (volume : Measure Space) 6 (6 / 5)
  have heq : (fun y : X => inner ℝ y (embedX ψ)) = fun y => P (velocity y) (hG.toLp _) := by
    apply Continuous.ext_on testDense_holds.2 (by fun_prop)
      ((P.flip (hG.toLp _)).continuous.comp velocity.continuous)
    intro y hy
    obtain ⟨f, hf, rfl⟩ := testSpan_holds y hy
    show inner ℝ (embedX f) (embedX ψ) = P (velocity (embedX f)) (hG.toLp _)
    have hfd := isDecayField_of_isTestField hf
    rw [hE f ψ hfd hψd, nicePairingByParts f ψ hfd hψ,
      ← WeakProfile.Internal.PairingVelocity.pairing_eq_lp ψ hG]
    unfold fieldPairing
    apply integral_congr_ae
    filter_upwards [velocityDecay_holds f hfd] with z hz
    rw [hz]
  rw [congrFun heq x, WeakProfile.Internal.PairingVelocity.pairing_eq_lp ψ hG]

theorem heat_embed (α : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {n : Space → Coef} (hn : IsNiceSymbol n) :
    fracHeatX α τ (embedX (niceField n)) = embedX (niceField (fun ξ => heatSym α τ ξ • n ξ)) := by
  apply Subtype.ext
  show (fracHeatX α τ (embedX (niceField n)) : L2C) = (embedX (niceField _) : L2C)
  rw [Breakdown.FracInternal.RHeat.opX_coe]
  apply Lp.ext
  filter_upwards [Breakdown.FracInternal.RHeat.op_ae α τ (embedX (niceField n) : L2C),
    niceEmbedSymbol n hn, niceEmbedSymbol _ (isNiceSymbol_heat α τ hn)] with ξ h1 h2 h3
  rw [h1, h2, h3, fracHeatFactor, max_eq_left hτ, heatSym, smul_comm]

end MildNiceHeatInternal

open MildNiceHeatInternal in
theorem niceHeat : NiceHeatStatement := by
  intro α τ _ hτ φ hφ
  obtain ⟨m, hm, rfl⟩ := hφ
  have hem := isNiceSymbol_heat α τ hm
  refine ⟨⟨_, hem, heatField_niceField α τ hm⟩, fun x => ?_⟩
  rw [heatField_niceField α τ hm, ← negTrace_traceInv hm, ← negTrace_traceInv hem,
    ← pairing_nice ⟨_, isNiceSymbol_traceInv hm, rfl⟩,
    ← pairing_nice ⟨_, isNiceSymbol_traceInv hem, rfl⟩, (fracHeatSemigroup α).2.2.2.2.1,
    heat_embed α hτ (isNiceSymbol_traceInv hm)]
  congr 3
  funext ξ
  exact smul_comm _ _ _

end Breakdown.FracCert
