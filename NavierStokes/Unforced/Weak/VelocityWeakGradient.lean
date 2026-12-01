/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Weak.StatementsSlice
public import NavierStokes.Unforced.FreqTr.WeakInX
public import NavierStokes.Unforced.FreqTr.MildOfWeak
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# The partial derivatives of an element of the energy space are weak derivatives of its velocity

An element `x` of the Hilbert space `X` has a velocity in `L⁶` and partial derivatives in `L²`, both
defined through operators, and we check that the latter are the weak derivatives of the former.
`Breakdown.WeakProfile.velocityWeakGradient_holds` proves `∫ φ ∂ⱼx = -∫ ∂ⱼφ v` for every scalar test
function `φ` and every `j`, where `v` is the velocity of `x` and `∂ⱼx` is `partialX j x`. Eleven
modules use it, among them `NavierStokes.Unforced.Weak.Main` and
`NavierStokes.Unforced.Cert.SliceFields`.

## Motivation

An element of the Hilbert space `X` of the Fourier realization has a velocity in `L⁶` and
partial derivatives in `L²`, both defined through operators. Are the latter the weak
derivatives of the former? This module proves it. It serves the step from a weak profile to an
orbit, for the breakdown on `ℝ³` from a weak profile (question `unforced`); the certificate and
fractional chains use it as well.

## The idea

For an embedded test field `ψ` the velocity is `ψ` and the partial derivative is `∂ⱼψ`, and
integration by parts against a scalar test function `φ` gives
`∫ φ ∂ⱼψ = -∫ ∂ⱼφ ψ`. Both sides are continuous on `X`: the left side pairs `φ` in `L²` with the
partial derivative in `L²`, the right side pairs `∂ⱼφ` in `L^{6/5}` with the velocity in `L⁶`.
The embedded test fields span a dense subspace, so the identity holds on all of `X`.

## Main results

* **all** `Breakdown.WeakProfile.velocityWeakGradient_holds`: for every `x` in `X`, every scalar
  test function `φ` and every `j`, `∫ φ ∂ⱼx dy = -∫ ∂ⱼφ v dy`, where `v` is the velocity of `x`
  and `∂ⱼx` its `j`-th partial derivative. This is the proposition `VelocityWeakGradient`.

The other 5 declarations of the module are private.

## Relations

Uses the proposition `Breakdown.WeakProfile.VelocityWeakGradient` of
`NavierStokes.Unforced.Weak.StatementsSlice` and the density of test fields in the Fourier
realization (`Breakdown.Freq.testDense_holds`). Used by eleven modules, among them
`NavierStokes.Unforced.Weak.Main`, `NavierStokes.Unforced.Cert.SliceFields`,
`NavierStokes.Unforced.Cert.Convection`, `NavierStokes.Unforced.Cert.HeldWeakEquation` and
`NavierStokes.Unforced.FracCert.EmbedWeak`.

## What stays open

Nothing: the identity is proved for every element of `X`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.WeakProfile

open Freq

private theorem integrable_weight_smul {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderTriple q p 1]
    {w : Space → ℝ} (hw : MemLp w q volume) (g : Lp Space p volume) :
    Integrable (fun y => w y • (g : Space → Space) y) volume :=
  memLp_one_iff_integrable.1 (hw.smul (Lp.memLp g))

private theorem norm_integral_weight_smul_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderTriple q p 1]
    {w : Space → ℝ} (hw : MemLp w q volume) (g : Lp Space p volume) :
    ‖∫ y, w y • (g : Space → Space) y‖ ≤ (eLpNorm w q volume).toReal * ‖g‖ := by
  calc ‖∫ y, w y • (g : Space → Space) y‖
      ≤ (∫⁻ y, ENNReal.ofReal ‖w y • (g : Space → Space) y‖).toReal :=
        norm_integral_le_lintegral_norm _
    _ = (eLpNorm (w • (g : Space → Space)) 1 volume).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm (f := w • (g : Space → Space))
          (hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g))]
        congr 1
        apply lintegral_congr
        intro y
        simp
    _ ≤ (eLpNorm w q volume * eLpNorm g p volume).toReal := by
        apply ENNReal.toReal_mono (ENNReal.mul_ne_top hw.eLpNorm_ne_top (Lp.eLpNorm_ne_top g))
        exact eLpNorm_smul_le_mul_eLpNorm hw.aestronglyMeasurable (Lp.aestronglyMeasurable g)
    _ = (eLpNorm w q volume).toReal * ‖g‖ := by rw [ENNReal.toReal_mul, Lp.norm_def]

private theorem continuous_integral_weight_smul {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderTriple q p 1] {w : Space → ℝ} (hw : MemLp w q volume) :
    Continuous (fun g : Lp Space p volume => ∫ y, w y • (g : Space → Space) y) := by
  have hsub : ∀ g h : Lp Space p volume,
      (∫ y, w y • (g : Space → Space) y) - ∫ y, w y • (h : Space → Space) y =
        ∫ y, w y • ((g - h : Lp Space p volume) : Space → Space) y := by
    intro g h
    rw [← integral_sub (integrable_weight_smul hw g) (integrable_weight_smul hw h)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub g h] with y hy
    rw [hy, Pi.sub_apply, smul_sub]
  apply LipschitzWith.continuous (K := (eLpNorm w q volume).toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro g h
  rw [dist_eq_norm, dist_eq_norm, hsub]
  exact norm_integral_weight_smul_le hw (g - h)

private theorem byParts_test {φ : Space → ℝ} (hφ : IsTestFunction φ) {ψ : Space → Space}
    (hψ : IsTestField ψ) (j : Fin 3) :
    ∫ y, φ y • fderiv ℝ ψ y (unitVector j) = -∫ y, fderiv ℝ φ y (unitVector j) • ψ y := by
  have h1 := hφ.1
  have h2 := hψ.1
  have cφ : Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have cψ : Continuous (fun y => fderiv ℝ ψ y (unitVector j)) :=
    (h2.continuous_fderiv (by simp)).clm_apply continuous_const
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
  · exact (cφ.smul h2.continuous).integrable_of_hasCompactSupport hψ.2.1.smul_left
  · exact (h1.continuous.smul cψ).integrable_of_hasCompactSupport hφ.2.smul_right
  · exact (h1.continuous.smul h2.continuous).integrable_of_hasCompactSupport hφ.2.smul_right
  · intro y _
    exact (h1.differentiable (by simp)).differentiableAt
  · intro y _
    exact (h2.differentiable (by simp)).differentiableAt

/-- For every `x` in `X`, every scalar test function `φ` and every `j`, `∫ φ ∂ⱼx dy = -∫ ∂ⱼφ v dy`.
Here `v` is `velocity x` and `∂ⱼx` is `partialX j x`. This is the proposition
`VelocityWeakGradient`. -/
theorem velocityWeakGradient_holds : VelocityWeakGradient := by
  intro x φ hφ j
  have hw2 : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have hw6 : MemLp (fun y => fderiv ℝ φ y (unitVector j)) (ENNReal.ofReal (6 / 5)) volume :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφ.2.fderiv_apply (𝕜 := ℝ) (unitVector j))
  have := holderTriple_ofReal_six_fifths_six_one
  have hL : Continuous (fun z : X => ∫ y, φ y • (partialX j z : Space → Space) y) :=
    (continuous_integral_weight_smul (p := 2) hw2).comp (partialX j).continuous
  have hR : Continuous (fun z : X =>
      -∫ y, fderiv ℝ φ y (unitVector j) • (velocity z : Space → Space) y) :=
    ((continuous_integral_weight_smul (p := 6) hw6).comp velocity.continuous).neg
  have hsub : (testSpan : Set X) ⊆ {z : X | (∫ y, φ y • (partialX j z : Space → Space) y) =
      -∫ y, fderiv ℝ φ y (unitVector j) • (velocity z : Space → Space) y} := by
    intro z hz
    obtain ⟨ψ, hψ, rfl⟩ := testSpan_holds z hz
    have hd := isDecayField_of_isTestField hψ
    have hp := partial_holds.1 ψ hd j
    have hv := velocityDecay_holds ψ hd
    have e1 : (fun y => φ y • (partialX j (embedX ψ) : Space → Space) y) =ᵐ[volume]
        fun y => φ y • fderiv ℝ ψ y (unitVector j) := by
      filter_upwards [hp] with y hy
      rw [hy]
      rfl
    have e2 : (fun y => fderiv ℝ φ y (unitVector j) • (velocity (embedX ψ) : Space → Space) y)
        =ᵐ[volume] fun y => fderiv ℝ φ y (unitVector j) • ψ y := by
      filter_upwards [hv] with y hy
      rw [hy]
    show _ = _
    rw [integral_congr_ae e1, integral_congr_ae e2]
    exact byParts_test hφ hψ j
  have hcl := closure_minimal hsub (isClosed_eq hL hR)
  rw [testDense_holds.2.closure_eq] at hcl
  exact hcl (mem_univ x)

end Breakdown.WeakProfile
