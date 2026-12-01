/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import PDE.Analysis.Complex.Definitions

/-!
# Evaluating at a frequency an integral in time with values in the Hilbert space

## Motivation

The mild equation contains an integral in time of elements of the Hilbert space `X`, a space of
classes of functions of the frequency. Can the integral be computed frequency by frequency? This
module says yes, under measurability and integrability conditions. It serves the identification of
the Fourier solution with the mild solution, in the regularity step of the chain from a profile to
the breakdown on `ℝ³` (question `unforced`).

## The idea

Two elements of `L²` are equal when they have the same inner product with every `ψ` in `L²`.
The inner product of the integral with `ψ` is the integral in time of the inner products. Each
of these is an integral over the frequencies, and the theorem of Fubini exchanges the two
integrals. The exchange is justified by the Cauchy–Schwarz inequality in `L²`, which bounds the
double integral by the integral of the norms.

## Main results

* **general lemma** `Breakdown.SmoothFlow.coe_intervalIntegral_ae`: let `t ≥ 0`, let `G(s)` be
  elements of `X` and `g(s, ξ)` functions with `G(s) = g(s, ·)` almost everywhere for `s` in
  `(0, t)`. If `G` is integrable on `[0, t]`, `g` is jointly measurable up to a null set,
  `s ↦ g(s, ξ)` is integrable on `[0, t]` for every `ξ`, and `ξ ↦ ∫₀ᵗ g(s, ξ) ds` is square
  integrable, then `∫₀ᵗ G(s) ds` equals `∫₀ᵗ g(s, ξ) ds` for almost every `ξ`.

## Relations

Uses the space `Breakdown.Freq.X` of `NavierStokes.Unforced.FreqTr.Basic` through
`NavierStokes.Unforced.Uniqueness.RegToolkit`. Used by
`NavierStokes.Unforced.Uniqueness.RegIdentifyAux` and by
`NavierStokes.Unforced.Frac.RegPowerBilinIntegral`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology InnerProductSpace
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private lemma integral_norm_inner_le_mul (ψ φ : L2C) :
    ∫ ξ, ‖inner ℂ (ψ ξ) (φ ξ)‖ ≤ ‖ψ‖ * ‖φ‖ := by
  have hψ : AEStronglyMeasurable (ψ : Space → Coef) volume := Lp.aestronglyMeasurable ψ
  have hφ : AEStronglyMeasurable (φ : Space → Coef) volume := Lp.aestronglyMeasurable φ
  have hH : eLpNorm (fun ξ => inner ℂ (ψ ξ) (φ ξ)) 1 volume ≤
      1 * eLpNorm ψ 2 volume * eLpNorm φ 2 volume :=
    eLpNorm_le_eLpNorm_mul_eLpNorm (fun a b => inner ℂ a b) 1 continuous_inner hψ hφ
      (Eventually.of_forall fun ξ => by
        simpa [one_mul] using nnNorm_inner_le_nnNorm (𝕜 := ℂ) (ψ ξ) (φ ξ))
  rw [one_mul] at hH
  have hm : AEStronglyMeasurable (fun ξ => inner ℂ (ψ ξ) (φ ξ)) volume := hψ.inner hφ
  rw [integral_norm_eq_lintegral_eNorm hm, ← eLpNorm_one_eq_lintegral_eNorm hm, Lp.norm_def,
    Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top ψ) (Lp.eLpNorm_ne_top φ)) hH

/-- The integral over `[0, t]` of a curve `G` in `X` is, for almost every `ξ`, the integral of its
pointwise representatives `g s ξ`. Precisely, let `t ≥ 0`, let `G s = g s` almost everywhere for `s`
in `(0, t)`, let `G` be interval integrable and `g` jointly measurable up to a null set, and let
`s ↦ g s ξ` be interval integrable for every `ξ`. If `ξ ↦ ∫ s in 0..t, g s ξ` is square integrable,
then `∫ s in 0..t, G s` equals `∫ s in 0..t, g s ξ` for almost every `ξ`. -/
theorem coe_intervalIntegral_ae {t : ℝ} (ht : 0 ≤ t) {G : ℝ → X} {g : ℝ → Space → Coef}
    (hG : ∀ s ∈ Ioo 0 t, ((G s : X) : Space → Coef) =ᵐ[volume] g s)
    (hGi : IntervalIntegrable G volume 0 t)
    (hg : AEStronglyMeasurable (Function.uncurry g) ((volume.restrict (Ioc 0 t)).prod volume))
    (hgi : ∀ ξ, IntervalIntegrable (fun s => g s ξ) volume 0 t)
    (hk : MemLp (fun ξ => ∫ s in (0 : ℝ)..t, g s ξ) 2 volume) :
    ((∫ s in (0 : ℝ)..t, G s : X) : Space → Coef) =ᵐ[volume]
      fun ξ => ∫ s in (0 : ℝ)..t, g s ξ := by
  set k : L2C := hk.toLp _ with hkdef
  have hkae : (k : Space → Coef) =ᵐ[volume] fun ξ => ∫ s in (0 : ℝ)..t, g s ξ := hk.coeFn_toLp
  refine Filter.EventuallyEq.trans ?_ hkae
  have hcoe : ((∫ s in (0 : ℝ)..t, G s : X) : L2C) = ∫ s in (0 : ℝ)..t, (G s : L2C) :=
    ((Sig.subtypeL).intervalIntegral_comp_comm hGi).symm
  suffices h : ((∫ s in (0 : ℝ)..t, G s : X) : L2C) = k by rw [h]
  rw [hcoe, intervalIntegral.integral_of_le ht]
  have hHi : Integrable (fun s => (G s : L2C)) (volume.restrict (Ioc 0 t)) :=
    (Sig.subtypeL).integrable_comp hGi.1
  have hres : volume.restrict (Ioc (0 : ℝ) t) = volume.restrict (Ioo 0 t) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hae : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) t)), s ∈ Ioo 0 t := by
    rw [hres]; exact ae_restrict_mem measurableSet_Ioo
  refine ext_inner_left ℂ (fun ψ => ?_)
  rw [← integral_inner hHi ψ, L2.inner_def ψ k]
  have hL : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) t)),
      inner ℂ ψ (G s : L2C) = ∫ ξ, inner ℂ (ψ ξ) (g s ξ) := by
    filter_upwards [hae] with s hs
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG s hs] with ξ hξ
    rw [hξ]
  rw [integral_congr_ae hL]
  have hR : ∫ ξ, inner ℂ (ψ ξ) (k ξ) = ∫ ξ, ∫ s in Ioc 0 t, inner ℂ (ψ ξ) (g s ξ) := by
    refine integral_congr_ae ?_
    filter_upwards [hkae] with ξ hξ
    rw [hξ, intervalIntegral.integral_of_le ht, integral_inner (hgi ξ).1]
  rw [hR]
  have hF : AEStronglyMeasurable (Function.uncurry fun s ξ => inner ℂ (ψ ξ) (g s ξ))
      ((volume.restrict (Ioc 0 t)).prod volume) :=
    (Lp.aestronglyMeasurable ψ).comp_snd.inner hg
  refine integral_integral_swap ((integrable_prod_iff hF).2 ⟨?_, ?_⟩)
  · filter_upwards [hae] with s hs
    refine (L2.integrable_inner ψ (G s : L2C)).congr ?_
    filter_upwards [hG s hs] with ξ hξ
    simp only [Function.uncurry_apply_pair]
    rw [hξ]
  · refine Integrable.mono' (hHi.norm.const_mul ‖ψ‖) hF.norm.integral_prod_right' ?_
    filter_upwards [hae] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ ξ, ‖Function.uncurry (fun s ξ => inner ℂ (ψ ξ) (g s ξ)) (s, ξ)‖
        = ∫ ξ, ‖inner ℂ (ψ ξ) ((G s : L2C) ξ)‖ := by
          refine integral_congr_ae ?_
          filter_upwards [hG s hs] with ξ hξ
          simp only [Function.uncurry_apply_pair]
          rw [hξ]
      _ ≤ ‖ψ‖ * ‖(G s : L2C)‖ := integral_norm_inner_le_mul ψ (G s : L2C)

end Breakdown.SmoothFlow
