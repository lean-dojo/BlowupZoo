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
# On integrable functions the Fourier transform of `L²` is given by the integral formula

The Fourier transform of this folder is the isometry of `L²` defined by extension, and on `L¹ ∩ L²`
it agrees almost everywhere with the integral `∫ e^{-2πi x·ξ} g(x) dx`. This is
`Breakdown.Freq.freqTrL1L2`, with no hypothesis: for `g : ℝ³ → ℂ³` in `L¹` and in `L²`, `freqTrL2`
of its class is the Fourier integral of `g` almost everywhere, and likewise for the inverse
transform. `NavierStokes.Unforced.FreqTr.Realization` passes the first part to
`Breakdown.Freq.bilinCompact`.

## Motivation

The folder uses the Fourier transform as an isometry of `L²`, which is defined by extension.
For explicit computations one needs the integral `∫ e^{-2πi x·ξ} g(x) dx`. Do the two agree for
functions in `L¹ ∩ L²`? The module proves it, for the transform and for its inverse. It serves
the realization of the equations on the Fourier side (step 1 of the chain;
question `unforced`). Every headline chain reaches it.

## The idea

Pair both sides with a Schwartz function `θ`. The transform on `L²` agrees with the transform
of tempered distributions, so `∫ θ · F(g) = ∫ F(θ) · g`. For integrable `g` the integral formula
satisfies the same exchange identity, by the theorem of Fubini. So the two functions have the
same integral against every smooth function with compact support. Both are locally integrable,
hence they agree almost everywhere.

## Main results

* **all** `Breakdown.Freq.freqTrL1L2`: for every `g : ℝ³ → ℂ³` in `L¹` and in `L²`, the
  transform `freqTrL2` of its class equals the Fourier integral of `g` almost everywhere
  (`FreqTrL1L2`), and the inverse transform equals the inverse Fourier integral
  (`FreqTrInvL1L2`). No hypothesis.

The other four declarations are private.

## Relations

The module uses the Fourier transform of tempered distributions of Mathlib.
`NavierStokes.Unforced.FreqTr.Realization` passes the first part to
`Breakdown.Freq.bilinCompact`. The theorem is used in ten modules, among them
`NavierStokes.Unforced.Uniqueness.RegBounds`, `NavierStokes.Unforced.CertTorus.VelocityOfSymbol`,
`NavierStokes.Unforced.Cert.CoerciveTestDensityProof` and `NavierStokes.Unforced.Torus.Main`.

## What stays open

Nothing: the theorem is proved as stated, for all functions in `L¹ ∩ L²`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

open FourierTransform SchwartzMap

private theorem integral_smul_freqTrL2_eq (g : Space → Coef) (h1 : MemLp g 1 volume) (h2 : MemLp g 2 volume)
    (θ : 𝓢(Space, ℂ)) :
    ∫ x, θ x • (freqTrL2 (toLpOrZero 2 g) : Space → Coef) x = ∫ x, θ x • 𝓕 g x := by
  have e1 : (toLpOrZero 2 g) = h2.toLp g := by simp [toLpOrZero, h2]
  have key := congrArg (fun T : 𝓢'(Space, Coef) => T θ)
    (Lp.fourier_toTemperedDistribution_eq (toLpOrZero 2 g))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at key
  change _ = ∫ x, θ x • ((freqTrL2 (toLpOrZero 2 g) : L2C) : Space → Coef) x at key
  rw [← key, e1]
  have hae := h2.coeFn_toLp
  refine (integral_congr_ae (g := fun x => (𝓕 θ) x • g x) (hae.mono fun x hx => by simp only [hx])).trans ?_
  rw [fourier_coe]
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Space) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner θ.integrable (memLp_one_iff_integrable.mp h1)
  simp only [flip_innerₗ] at this
  exact this

private theorem integral_smul_freqTrL2_symm_eq (g : Space → Coef) (h1 : MemLp g 1 volume) (h2 : MemLp g 2 volume)
    (θ : 𝓢(Space, ℂ)) :
    ∫ x, θ x • (freqTrL2.symm (toLpOrZero 2 g) : Space → Coef) x = ∫ x, θ x • 𝓕⁻ g x := by
  have e1 : (toLpOrZero 2 g) = h2.toLp g := by simp [toLpOrZero, h2]
  have key := congrArg (fun T : 𝓢'(Space, Coef) => T θ)
    (Lp.fourierInv_toTemperedDistribution_eq (toLpOrZero 2 g))
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at key
  change _ = ∫ x, θ x • ((freqTrL2.symm (toLpOrZero 2 g) : L2C) : Space → Coef) x at key
  rw [← key, e1]
  have hae := h2.coeFn_toLp
  refine (integral_congr_ae (g := fun x => (𝓕⁻ θ) x • g x) (hae.mono fun x hx => by simp only [hx])).trans ?_
  rw [fourierInv_coe]
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ Space) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner.neg θ.integrable (memLp_one_iff_integrable.mp h1)
  have hfl : (-innerₗ Space : Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ).flip = -innerₗ Space := by
    ext x y
    simp [real_inner_comm]
  rw [hfl] at this
  exact this

private theorem freqTrL2_ae_eq (g : Space → Coef) (h1 : MemLp g 1 volume) (h2 : MemLp g 2 volume) :
    (freqTrL2 (toLpOrZero 2 g) : Space → Coef) =ᵐ[volume] 𝓕 g := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (VectorFourier.fourierIntegral_continuous (L := innerₗ Space) (μ := volume)
      Real.continuous_fourierChar continuous_inner (memLp_one_iff_integrable.mp h1)).locallyIntegrable
  · intro φ hφ hφc
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφc.comp_left rfl
    have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
    have := integral_smul_freqTrL2_eq g h1 h2 (hg₁.toSchwartzMap hg₂)
    simpa [Complex.coe_smul] using this

private theorem freqTrL2_symm_ae_eq (g : Space → Coef) (h1 : MemLp g 1 volume)
    (h2 : MemLp g 2 volume) :
    (freqTrL2.symm (toLpOrZero 2 g) : Space → Coef) =ᵐ[volume] 𝓕⁻ g := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (VectorFourier.fourierIntegral_continuous (L := -innerₗ Space) (μ := volume)
      Real.continuous_fourierChar continuous_inner.neg (memLp_one_iff_integrable.mp h1)).locallyIntegrable
  · intro φ hφ hφc
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφc.comp_left rfl
    have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
    have := integral_smul_freqTrL2_symm_eq g h1 h2 (hg₁.toSchwartzMap hg₂)
    simpa [Complex.coe_smul] using this

/-- The propositions `FreqTrL1L2` and `FreqTrInvL1L2`, with no hypothesis. For every `g : ℝ³ → ℂ³`
in `L¹` and in `L²`, the transform `freqTrL2` of its class equals the Fourier integral of `g` almost
everywhere, and the inverse of `freqTrL2` equals the inverse Fourier integral. -/
theorem freqTrL1L2 :
    FreqTrL1L2 ∧ FreqTrInvL1L2 :=
  ⟨freqTrL2_ae_eq, freqTrL2_symm_ae_eq⟩

end Breakdown.Freq
