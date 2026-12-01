/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpaceReg
public import NavierStokes.Unforced.Uniqueness.RegAprioriAuxEnergyPart1
public import PDE.Analysis.Complex.Definitions

/-!
# The Duhamel formula at one frequency is an ordinary differential equation

## Motivation

The energy inequality and the smoothness in time of the solution on the Fourier side need
the time derivative of the symbol at a fixed frequency. This module derives it from the
Duhamel formula, and with it the joint measurability of the symbol in time and frequency. It
serves the regularity of mild solutions on `ℝ³`, in the analogue with fractional dissipation
(question `unforced`).

## The idea

Fix `ξ` and put `c = (2π|ξ|)^{2α}`. The Duhamel formula reads
`F(τ) = e^{-cτ} (F(0) + ∫₀^τ e^{cs} N(F(s)) ds)`. If `s ↦ N(F(s))(ξ)` is continuous on
`[0, T]`, the integral is differentiable by the fundamental theorem of calculus, and the
product rule gives `F'(t) = -c F(t) + N(F(t))`. In particular `t ↦ F(t, ξ)` is continuous
for every `ξ`. A function that is continuous in `t` for each `ξ` and measurable in `ξ` for
each `t` is jointly almost everywhere measurable; the proof builds a measurable version
from the values at rational times.

## Main results

* **all** `Breakdown.SmoothFlow.powerPointwiseDeriv`: `PowerPointwiseDerivStatement α` (the
  hypothesis `α > 1` is not used): for `T > 0`, a family `F` with the Duhamel formula on
  `[0, T]` and a frequency `ξ` at which `s ↦ nonlinSymbol (F s) ξ` is continuous on `[0, T]`,
  the function `τ ↦ F τ ξ` has within `[0, T]` the derivative
  `powerTimeDerivSymbol α (F t) ξ` at every `t` of `[0, T]`.
* **all** `Breakdown.SmoothFlow.powerAEMeas_of`: `PowerPointwiseDerivStatement α` implies
  `PowerAEMeasStatement α`: for a curve `F` in the Sobolev class of order one on `[0, T]` with
  the Duhamel formula, `(t, ξ) ↦ ‖F t ξ‖` is almost everywhere measurable on `[0, T] × ℝ³`.

The 2 private declarations are the derivative at one frequency and the joint measurability
of a function that is continuous in time.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpaceReg`; the module uses
`NavierStokes.Unforced.Uniqueness.RegAprioriAuxEnergyPart1`. Both theorems are used in
`NavierStokes.Unforced.Frac.SpaceExports`, as hypotheses of
`Breakdown.SmoothFlow.powerEnergyInequality_of`, `Breakdown.SmoothFlow.powerDissipation_of`
and `Breakdown.SmoothFlow.powerWeightCurve_of`.

## What stays open

Nothing: the first statement is proved for every `α`, and the second follows from it.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private theorem power_hasDerivWithinAt_apply {T : ℝ} (hT : 0 < T) {α : ℝ} {F : ℝ → Space → Coef}
    (hd : IsPowerMildSymbol α F 0 T) {ξ : Space}
    (hc : ContinuousOn (fun s => nonlinSymbol (F s) ξ) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ => F τ ξ) (powerTimeDerivSymbol α (F t) ξ) (Icc 0 T) t := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (2 * π * ‖ξ‖) ^ (2 * α) := ⟨_, rfl⟩
  have hps : powerTimeDerivSymbol α (F t) ξ = -(((c : ℝ) : ℂ) • F t ξ) + nonlinSymbol (F t) ξ := by
    simp only [powerTimeDerivSymbol, powerSymbol, hcdef]
  rw [hps]
  have hheat : ∀ u : ℝ, powerHeatSymbol α u ξ = Real.exp (-(u * c)) := by
    intro u
    simp only [powerHeatSymbol, hcdef]
  let g : ℝ → Coef := fun s => ((Real.exp (c * s) : ℝ) : ℂ) • nonlinSymbol (F s) ξ
  have hg : ContinuousOn g (Icc 0 T) := by
    have h0 : ContinuousOn (fun s : ℝ => ((Real.exp (c * s) : ℝ) : ℂ)) (Icc 0 T) :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    exact h0.smul hc
  let p : ℝ → ℝ := fun s => (projIcc 0 T hT.le s : ℝ)
  have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
  let g' : ℝ → Coef := fun s => g (p s)
  have hg' : Continuous g' := hg.comp_continuous hp (fun s => (projIcc 0 T hT.le s).2)
  let e : ℝ → ℂ := fun τ => ((Real.exp (-c * τ) : ℝ) : ℂ)
  let G : ℝ → Coef := fun τ => F 0 ξ + ∫ s in (0 : ℝ)..τ, g' s
  have hpeq : ∀ τ ∈ Icc 0 T, p τ = τ := fun τ hτ => by simp [p, projIcc_of_mem _ hτ]
  have hrep : ∀ τ ∈ Icc 0 T, F τ ξ = e τ • G τ := by
    intro τ hτ
    rw [hd τ hτ ξ]
    have h1 : ∫ s in (0 : ℝ)..τ, ((powerHeatSymbol α (τ - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ =
        ∫ s in (0 : ℝ)..τ, e τ • g' s := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [uIcc_of_le hτ.1] at hs
      have hps' : p s = s := hpeq s ⟨hs.1, hs.2.trans hτ.2⟩
      simp only [g', g, hps', e, hheat, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 4
      ring
    rw [h1, intervalIntegral.integral_smul, smul_add]
    congr 3
    rw [hheat]
    ring_nf
  have he : HasDerivAt e ((Real.exp (-c * t) * (-c) : ℝ) : ℂ) t := by
    have : HasDerivAt (fun τ => Real.exp (-c * τ)) (Real.exp (-c * t) * (-c)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-c)).exp
    exact this.ofReal_comp
  have hG : HasDerivAt G (g' t) t :=
    ((hg'.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add (F 0 ξ)
  have hder := (he.smul hG).hasDerivWithinAt (s := Icc 0 T)
  refine (hder.congr_of_mem hrep ht).congr_deriv ?_
  have h1 : e t • g' t = nonlinSymbol (F t) ξ := by
    simp only [g', g, hpeq t ht, e, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    rw [show -c * t + c * t = 0 by ring]
    simp
  have h2 : ((Real.exp (-c * t) * (-c) : ℝ) : ℂ) • G t = -(((c : ℝ) : ℂ) • (e t • G t)) := by
    rw [smul_smul, ← neg_smul]
    congr 1
    simp only [e]
    push_cast
    ring
  rw [h1, h2, ← hrep t ht, add_comm]

theorem powerPointwiseDeriv (α : ℝ) (_hα : 1 < α) : PowerPointwiseDerivStatement α :=
  fun _ hT _ hd _ hc _ ht => power_hasDerivWithinAt_apply hT hd hc ht

theorem powerAEMeas_of (α : ℝ) (_hα : 1 < α) (h1 : PowerPointwiseDerivStatement α) :
    PowerAEMeasStatement α := by
  intro T hT F hF hd
  have hN := continuousOn_nonlinSymbol_of_hsCurve hF
  have hc : ∀ ξ, ContinuousOn (fun t => F t ξ) (Icc 0 T) := fun ξ t ht =>
    (h1 T hT F hd ξ (hN ξ) t ht).continuousWithinAt
  have hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (F t) volume := fun t ht => (hF.1 t ht).1
  exact (Freq.power_aesm_uncurry_of_continuousOn hT.le hc hm).eNorm

end Breakdown.SmoothFlow
