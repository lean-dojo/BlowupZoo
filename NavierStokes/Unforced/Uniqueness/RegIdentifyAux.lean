/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxHeat
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxCont
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxBilin
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxSwap
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxTime
public import NavierStokes.Unforced.Uniqueness.RegIdentifyAuxVecIntegral
public import PDE.Analysis.Complex.Definitions

/-!
# The time integral of the bilinear term along a solution on the Fourier side

The mild equation contains the time integral of the bilinear term, an integral with values in the
Hilbert space `X`, and we compute which function of the frequency it is.
`Breakdown.SmoothFlow.coe_integral_bilinX_physField` says: along a solution `F` on the Fourier side
it equals `∫₀ᵗ φ(t - s, ξ) N(F(s))(ξ) ds` for almost every `ξ`, with
`φ(τ, ξ) = 2π |ξ| e^{-4π² τ |ξ|²}`. It assumes `HeatSemigroup`, `FieldOpRealized` and
`BilinH1Formula`, and `Breakdown.SmoothFlow.isMildX_embedX_physField` uses it.

## Motivation

The mild equation contains the integral in time of the bilinear term, an integral with values in
the Hilbert space `X`. Which function of the frequency is it? This module computes it. It serves
the identification of the Fourier solution with the mild solution, in the regularity step of the
chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

At each time `s` the bilinear term at the embedded physical field of `F(s)` is, for almost
every `ξ`, the function `φ(t - s, ξ) N(F(s))(ξ)` with `φ(τ, ξ) = 2π |ξ| e^{-4π² τ |ξ|²}`. The
integrand is continuous on `[0, t)` with values in `X` and its norm is at most
`C (t - s)^{-1/2}`, so it is integrable. An integral with values in `X` can be evaluated at
almost every `ξ` when the integrand is jointly measurable, which gives the formula. The factor
`2π |ξ|` does not depend on `s` and comes out of the integral.

## Main results

* **general lemma** `Breakdown.SmoothFlow.integral_phiFactor_smul`: for every `t`, `ξ` and every
  function `v` of time with values in `ℂ³`,
  `∫₀ᵗ φ(t - s, ξ) v(s) ds = 2π |ξ| ∫₀ᵗ e^{-4π²(t-s)|ξ|²} v(s) ds`.
* **all** `Breakdown.SmoothFlow.intervalIntegrable_bilinX_physField`: assume `FieldOpRealized`
  and `BilinH1Formula`. For `T > 0`, a curve `F` continuous in every `Hᵐ` on `[0, T]` and
  solenoidal, and `t` in `[0, T]`, the bilinear term at time lag `t - s` of the embedded
  physical field of `F(s)` is integrable in `s` on `[0, t]`.
* **all** `Breakdown.SmoothFlow.coe_integral_bilinX_physField`: assume also `HeatSemigroup` and
  the Duhamel formula for `F`. Then the integral of that term over `[0, t]` equals, for almost
  every `ξ`, `∫₀ᵗ φ(t - s, ξ) N(F(s))(ξ) ds`.

## Relations

Uses `Breakdown.SmoothFlow.coe_bilinX_physField`,
`Breakdown.SmoothFlow.continuousOn_bilinX_physField`,
`Breakdown.SmoothFlow.norm_bilinX_physField_le`, `Breakdown.SmoothFlow.coe_intervalIntegral_ae`,
`Breakdown.SmoothFlow.continuousOn_nonlinSymbol_apply` and
`Breakdown.SmoothFlow.aestronglyMeasurable_uncurry_nonlinSymbol` of the modules
`RegIdentifyAux*`. Used by `Breakdown.SmoothFlow.isMildX_embedX_physField` in
`NavierStokes.Unforced.Uniqueness.RegIdentify`.

## What stays open

The propositions on the Fourier realization are hypotheses here; the folder `FreqTr` proves
them.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- For every `t`, `ξ` and every function `v` of time with values in `ℂ³`, `∫₀ᵗ φ(t - s, ξ) v(s) ds
= 2π |ξ| ∫₀ᵗ e^(-4π²(t-s)|ξ|²) v(s) ds`. Here `φ(τ, ξ) = 2π |ξ| e^(-4π² τ |ξ|²)` is `phiFactor τ ξ`.
-/
theorem integral_phiFactor_smul (t : ℝ) (ξ : Space) (v : ℝ → Coef) :
    ∫ s in (0 : ℝ)..t, ((phiFactor (t - s) ξ : ℝ) : ℂ) • v s =
      (((2 * π * ‖ξ‖ : ℝ)) : ℂ) • ∫ s in (0 : ℝ)..t, ((heatSymbol (t - s) ξ : ℝ) : ℂ) • v s := by
  have hfac : ∀ s, ((phiFactor (t - s) ξ : ℝ) : ℂ) • v s =
      (((2 * π * ‖ξ‖ : ℝ)) : ℂ) • (((heatSymbol (t - s) ξ : ℝ) : ℂ) • v s) := by
    intro s
    rw [smul_smul]
    congr 1
    simp only [phiFactor, heatSymbol]
    push_cast
    ring
  simp_rw [hfac]
  rw [intervalIntegral.integral_smul]

/-- The bilinear term along a solution on the Fourier side is integrable in time on `[0, t]`. If
`FieldOpRealized` and `BilinH1Formula` hold, `T > 0`, `F` is continuous in every `Hᵐ` on `[0, T]`
and solenoidal at each time, and `t` is in `[0, T]`, then `s ↦ bilinX (t - s) (embedX (physField (F
s))) (embedX (physField (F s)))` is integrable on `[0, t]`. The proof dominates the norm by
`C (t - s)^{-1/2}` with `Breakdown.SmoothFlow.norm_bilinX_physField_le`, and the continuity on
`[0, t)` of `Breakdown.SmoothFlow.continuousOn_bilinX_physField` gives the measurability. -/
theorem intervalIntegrable_bilinX_physField (hR : FieldOpRealized) (hB : BilinH1Formula)
    {T : ℝ} (hT : 0 < T) {F : ℝ → Space → Coef} (hF : ∀ m, IsHsCurve m F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable
      (fun s => bilinX (t - s) (embedX (physField (F s))) (embedX (physField (F s)))) volume 0 t := by
  obtain ⟨C, hC⟩ := norm_bilinX_physField_le hR hB hT hF hs
  have hcont := continuousOn_bilinX_physField hR hB hT hF hs ht
  have hpow : IntervalIntegrable (fun s => C * (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
    have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := t) (b := 0)
      (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left t
    simp only [sub_self, sub_zero] at h1
    exact h1.const_mul C
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1] at hpow ⊢
  refine Integrable.mono' hpow
    ((hcont.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs' => ?_)
  exact hC s ⟨hs'.1.le, hs'.2.le.trans ht.2⟩ (t - s) (sub_pos.2 hs'.2)

/-- The time integral of the bilinear term is, for almost every `ξ`,
`∫₀ᵗ φ(t - s, ξ) N(F(s))(ξ) ds`. Here `φ` is `phiFactor` and `N` is `nonlinSymbol`, the hypotheses
are `HeatSemigroup`, `FieldOpRealized` and `BilinH1Formula`, and `F` is continuous in every `Hᵐ` on
`[0, T]`, satisfies the Duhamel formula and is solenoidal at each time. The proof evaluates the
integral with values in `X` at almost every `ξ` with `Breakdown.SmoothFlow.coe_intervalIntegral_ae`,
from the formula at each time `Breakdown.SmoothFlow.coe_bilinX_physField` and the joint
measurability of the nonlinear term, and the Duhamel formula shows that the right side is square
integrable. -/
theorem coe_integral_bilinX_physField (hH : HeatSemigroup) (hR : FieldOpRealized)
    (hB : BilinH1Formula) {T : ℝ} (hT : 0 < T) {F : ℝ → Space → Coef}
    (hF : ∀ m, IsHsCurve m F 0 T) (hd : IsVarConstSymbol F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (((∫ s in (0 : ℝ)..t,
        bilinX (t - s) (embedX (physField (F s))) (embedX (physField (F s)))) : X) :
          Space → Coef) =ᵐ[volume]
      fun ξ => ∫ s in (0 : ℝ)..t, ((phiFactor (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ := by
  have hm : ∀ s ∈ Icc 0 T, AEStronglyMeasurable (F s) volume := fun s hs' => ((hF 0).1 s hs').1
  have hfin : ∀ s ∈ Icc 0 T, ∀ m, hsNormSq m (F s) < ⊤ := fun s hs' m => ((hF m).1 s hs').2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hphi : Continuous fun p : ℝ × Space => ((phiFactor (t - p.1) p.2 : ℝ) : ℂ) := by
    unfold phiFactor
    fun_prop
  apply coe_intervalIntegral_ae ht.1
  · intro s hs'
    have hsT := hsub (Ioo_subset_Icc_self hs')
    exact coe_bilinX_physField hR hB (hm s hsT) (hs s hsT) (hfin s hsT) (sub_pos.2 hs'.2)
  · exact intervalIntegrable_bilinX_physField hR hB hT hF hs ht
  · have hN := aestronglyMeasurable_uncurry_nonlinSymbol hF hs
    have e1 : (volume.restrict (Ioc 0 t)).prod (volume : Measure Space) =
        ((volume : Measure ℝ).prod (volume : Measure Space)).restrict (Ioc 0 t ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have e2 : (volume.restrict (Icc 0 T)).prod (volume : Measure Space) =
        ((volume : Measure ℝ).prod (volume : Measure Space)).restrict (Icc 0 T ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [e2] at hN
    rw [e1]
    have hN' := hN.mono_set (prod_mono (Ioc_subset_Icc_self.trans hsub) subset_rfl)
    exact hphi.aestronglyMeasurable.smul hN'
  · intro ξ
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    have h1 : Continuous fun s : ℝ => ((phiFactor (t - s) ξ : ℝ) : ℂ) := by
      unfold phiFactor
      fun_prop
    exact h1.continuousOn.smul ((continuousOn_nonlinSymbol_apply hF hs ξ).mono hsub)
  · have e0 := coe_embedX_physField hR (hm 0 h0) (hs 0 h0) (hfin 0 h0)
    have et := coe_embedX_physField hR (hm t ht) (hs t ht) (hfin t ht)
    have eh := coe_heatX_ae hH hR t (embedX (physField (F 0)))
    have esub := Lp.coeFn_sub ((embedX (physField (F t)) : X) : L2C)
      ((heatX t (embedX (physField (F 0))) : X) : L2C)
    refine (Lp.memLp (((embedX (physField (F t)) : X) : L2C) -
      ((heatX t (embedX (physField (F 0))) : X) : L2C))).ae_eq ?_
    filter_upwards [e0, et, eh, esub] with ξ h0' ht' hh' hs'
    rw [hs', Pi.sub_apply, ht', hh', h0', integral_phiFactor_smul]
    have hheat : heatFactor t ξ = heatSymbol (t - 0) ξ := by
      simp only [heatFactor, heatSymbol, sub_zero, max_eq_left ht.1]
    rw [hheat, smul_comm ((heatSymbol (t - 0) ξ : ℝ) : ℂ) (((2 * π * ‖ξ‖ : ℝ)) : ℂ), ← smul_sub,
      hd t ht ξ, add_sub_cancel_left]

end Breakdown.SmoothFlow
