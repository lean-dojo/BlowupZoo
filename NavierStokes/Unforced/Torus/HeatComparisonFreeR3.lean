/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.HeatComparisonStatements
public import NavierStokes.Unforced.Torus.HeatComparisonProj
public import NavierStokes.Unforced.FreqTr.BilinTestFormula
public import NavierStokes.Unforced.FreqTr.H1Consistency
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import PDE.Analysis.Complex.Definitions

/-!
# The free heat flow of a test field on the whole space as a Fourier integral

On `ℝ³` the heat flow of a test field `φ` is a Fourier integral of the densities that appear in the
lattice sums of the torus side. `Breakdown.Periodic.r3FreeFormula` shows, given six properties of
the realization, that the velocity of `heatX τ (embedX φ)` is almost everywhere the real part of
`∫ freeDensity τ φ y ξ dξ`, and its `j`-th derivative that of `∫ freeGradDensity j τ φ y ξ dξ`.
`NavierStokes.Unforced.Torus.HeatComparison` passes it to
`Breakdown.Periodic.freeHeatComparison_of`.

## Motivation

The whole-space side of the free heat comparison in the torus chain (question `unforced`) must
be written as an integral of the density that appears in the lattice sum of the torus side.
This module proves: for a test field `φ`, the velocity and the gradient of
`heatX τ (embedX φ)` are the real parts of the integrals of `freeDensity` and
`freeGradDensity`, the proposition `Breakdown.Periodic.R3FreeFormula`.

## The idea

An element of `Freq.X` stores `2π|ξ|` times the Fourier transform of a divergence-free field,
and `heatX τ` multiplies by `e^(-4π²τ|ξ|²)`. For a test field `φ` the transform `φ̂` is a
Schwartz function. The element `g` with the values `e^(-4π²τ|ξ|²) φ̂(ξ)` lies in `Freq.X`, and
`heatX τ (embedX φ)` is `2π|ξ|` times `g`. The velocity of an element that is `2π|ξ|` times
`g` is the inverse Fourier transform of `g` (`Freq.VelocityInvertsHalfSsp`). For an integrable
function the inverse transform of `L²` is the integral `∫ e^(2πi ξ·y) g(ξ) dξ`
(`Freq.FreqTrInvL1L2`). The gradient is treated in the same way with the Schwartz function
`2πi ξⱼ φ̂(ξ)`, the transform of `∂ⱼφ`.

## Main results

* **all** `Breakdown.Periodic.r3FreeFormula`: for every test field `φ` and `τ ≥ 0`, for
  almost every `y`, the velocity of `heatX τ (embedX φ)` at `y` is the real part of
  `∫ freeDensity τ φ y ξ dξ`, and its `j`-th partial derivative is the real part of
  `∫ freeGradDensity j τ φ y ξ dξ`. Hypotheses: `Freq.FieldOpRealized`, `Freq.HeatSemigroup`,
  `Freq.VelocityInvertsHalfSsp`, `Freq.FreqTrInvL1L2`, `Freq.FreqTrL1L2`,
  `Freq.FreqTrConjSym`.
* **definition** `Breakdown.Periodic.FreeInverse.Internal.physRapid`: a test field as a
  Schwartz function with values in `ℂ³`.
* **general lemma** `Breakdown.Periodic.FreeInverse.Internal.freqTrVec_eq`: `freqTrVec φ` is the
  Fourier transform of that Schwartz function.
* **general lemma** `Breakdown.Periodic.FreeInverse.Internal.toPhys_heat`: if `f` in `L²` equals
  `e^(-4π²τ|ξ|²) T(ξ)` almost everywhere for a Schwartz function `T`, then `toPhys f` is
  almost everywhere `y ↦ Re ∫ e^(2πi ξ·y) e^(-4π²τ|ξ|²) T(ξ) dξ`.
* **general lemma** `Breakdown.Periodic.FreeInverse.Internal.hat_ae`: the `L²` Fourier transform of
  a test field agrees almost everywhere with the transform of its Schwartz function.
* **general lemma** `Breakdown.Periodic.FreeInverse.Internal.freqTr_deriv_eq`: the transform of the
  `j`-th derivative of the Schwartz function is `2πi ξⱼ` times its transform.
* **general lemma** `Breakdown.Periodic.FreeInverse.Internal.isH1Field_of_test`: a test field is an
  `H¹` field in the sense of `IsH1Field`.
* and 4 further lemmas.

## Relations

The proposition and the densities are defined in
`NavierStokes.Unforced.Torus.HeatComparisonStatements`. The proof uses
`NavierStokes.Unforced.Torus.HeatComparisonProj`,
`NavierStokes.Unforced.FreqTr.BilinTestFormula` and
`NavierStokes.Unforced.FreqTr.H1Consistency`. `NavierStokes.Unforced.Torus.HeatComparison`
passes the result to `Breakdown.Periodic.freeHeatComparison_of`. The fractional analogue
`NavierStokes.Unforced.Frac.TorusHeatCompareInverse` reuses the internal lemmas.

## What stays open

Nothing inside the module: the formula holds for every test field, given six properties of
the whole-space realization that `NavierStokes.Unforced.Torus.Main` supplies.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff SchwartzMap FourierTransform

noncomputable section

namespace Breakdown.Periodic

namespace FreeInverse.Internal

open Freq

/-- A test field is an `H¹` field in the sense of `IsH1Field`. -/
theorem isH1Field_of_test {φ : Space → Space} (hφ : IsTestField φ) : IsH1Field φ :=
  ⟨hφ.1, hφ.2.2, Freq.Internal.BilinTestFormula.test_memLp hφ 2,
    fun k => Freq.Internal.BilinTestFormula.partialField_memLp hφ k 2⟩

/-- A test field as a Schwartz function with values in `ℂ³`. -/
def physRapid {φ : Space → Space} (hφ : IsTestField φ) : 𝓢(Space, PDE.Analysis.Coef) :=
  (hφ.2.1.comp_left (g := complexifyVec) (map_zero _)).toSchwartzMap
    (complexifyVec.contDiff.comp hφ.1)

/-- For a test field `φ`, `freqTrVec φ` is the Fourier transform of the Schwartz function
`physRapid hφ`. -/
theorem freqTrVec_eq {φ : Space → Space} (hφ : IsTestField φ) (ξ : Space) :
    freqTrVec φ ξ = 𝓕 (physRapid hφ) ξ := by
  rw [SchwartzMap.fourier_coe]
  rfl

theorem norm_heatFactor_le (τ : ℝ) (ξ : Space) : ‖Freq.heatFactor τ ξ‖ ≤ 1 := by
  unfold Freq.heatFactor
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have : 0 ≤ 4 * π ^ 2 * max τ 0 * ‖ξ‖ ^ 2 := by positivity
  linarith

theorem memLp_heat (τ : ℝ) (T : 𝓢(Space, PDE.Analysis.Coef)) (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp (fun ξ => Freq.heatFactor τ ξ • T ξ) p volume := by
  refine (T.memLp p hp volume).of_le
    ((Freq.continuous_heatFactor τ).smul T.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_heatFactor_le τ ξ)

theorem freqTrInv_heat (τ : ℝ) (T : 𝓢(Space, PDE.Analysis.Coef)) (y : Space) :
    𝓕⁻ (fun ξ => Freq.heatFactor τ ξ • T ξ) y =
      ∫ ξ, expChar y ξ • (Freq.heatFactor τ ξ • T ξ) := by
  rw [Real.fourierInv_eq']
  congr 1
  funext ξ
  unfold expChar
  congr 2
  push_cast
  ring

/-- If `FreqTrInvL1L2` holds and `f` in `L²` is almost everywhere `ξ ↦ Freq.heatFactor τ ξ • T ξ`
with `T` Schwartz, then `toPhys f` is a Fourier integral. Almost everywhere, `toPhys f` is
`y ↦ Re ∫ e^(2πi ξ·y) Freq.heatFactor τ ξ • T ξ dξ`, where `Freq.heatFactor τ ξ` is `e^(-4π²τ|ξ|²)`
for `τ ≥ 0`. `FreqTrInvL1L2` says that the inverse transform on `L²` of a function in `L¹` and `L²`
is almost everywhere its inverse Fourier integral. -/
theorem toPhys_heat (h4 : FreqTrInvL1L2) (τ : ℝ) (T : 𝓢(Space, PDE.Analysis.Coef)) (f : L2C)
    (hf : (f : Space → PDE.Analysis.Coef) =ᵐ[volume] fun ξ => Freq.heatFactor τ ξ • T ξ) :
    (toPhys f : Space → Space) =ᵐ[volume]
      fun y => realVec (∫ ξ, expChar y ξ • (Freq.heatFactor τ ξ • T ξ)) := by
  have h2 := memLp_heat τ T 2 two_ne_zero
  have hf' : f = toLpOrZero 2 (fun ξ => Freq.heatFactor τ ξ • T ξ) := by
    apply Lp.ext
    exact hf.trans (Freq.toLpOrZero_ae h2).symm
  have h4' := h4 _ (memLp_heat τ T 1 one_ne_zero) h2
  rw [← hf'] at h4'
  have e : toPhys f = realPart (freqTrL2.symm f) := rfl
  rw [e]
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) realVec
    (freqTrL2.symm f), h4'] with y e1 e2
  rw [Freq.realPart, e1, e2, freqTrInv_heat]

/-- If `FreqTrL1L2` holds, the `L²` Fourier transform of a test field `φ` is almost everywhere the
Fourier transform of `physRapid hφ`. `FreqTrL1L2` says that the transform on `L²` of a function in
`L¹` and `L²` is almost everywhere its Fourier integral. -/
theorem hat_ae (h5 : FreqTrL1L2) {φ : Space → Space} (hφ : IsTestField φ) :
    (freqTrR (Freq.complexify (toLpOrZero 2 φ)) : Space → PDE.Analysis.Coef) =ᵐ[volume]
      fun ξ => 𝓕 (physRapid hφ) ξ := by
  have m1 : MemLp (fun x => complexifyVec (φ x)) 1 volume :=
    complexifyVec.comp_memLp' (Freq.Internal.BilinTestFormula.test_memLp hφ 1)
  have m2 : MemLp (fun x => complexifyVec (φ x)) 2 volume :=
    complexifyVec.comp_memLp' (Freq.Internal.BilinTestFormula.test_memLp hφ 2)
  have e : Freq.complexify (toLpOrZero 2 φ) = toLpOrZero 2 (fun x => complexifyVec (φ x)) := by
    apply Lp.ext
    exact (Freq.ae_complexify _
      (Freq.Internal.BilinTestFormula.test_memLp hφ 2)).trans
      (Freq.toLpOrZero_ae m2).symm
  have e2 : freqTrR (Freq.complexify (toLpOrZero 2 φ)) =
      freqTrL2 (toLpOrZero 2 (fun x => complexifyVec (φ x))) := by
    rw [e]
    rfl
  rw [e2]
  filter_upwards [h5 _ m1 m2] with ξ h
  rw [h, ← freqTrVec_eq hφ]
  rfl

open SchwartzMap LineDeriv in
/-- For a test field `φ`, the Fourier transform of the `j`-th derivative of the Schwartz function
`physRapid hφ` is `2πi ξⱼ` times its Fourier transform. -/
theorem freqTr_deriv_eq {φ : Space → Space} (hφ : IsTestField φ) (j : Fin 3) (ξ : Space) :
    𝓕 (∂_{unitVector j} (physRapid hφ)) ξ =
      (2 * π * Complex.I * ((ξ j : ℝ) : ℂ)) • 𝓕 (physRapid hφ) ξ := by
  have h : 𝓕 (∂_{unitVector j} (physRapid hφ)) ξ =
      (2 * π * Complex.I) • ((ξ j : ℝ) • 𝓕 (physRapid hφ) ξ) := by
    rw [fourier_lineDerivOp_eq]
    have hg : (fun x : Space => inner ℝ x (unitVector j)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (unitVector j)).hasTemperateGrowth
    rw [smul_apply, smulLeftCLM_apply_apply hg]
    simp [unitVector, EuclideanSpace.inner_single_right]
  rw [h, ← Complex.coe_smul (ξ j) (𝓕 (physRapid hφ) ξ), smul_smul]

end FreeInverse.Internal

open FreeInverse.Internal Freq.Internal.H1Consistency DivFreeProjection.Internal in
/-- If six properties of the realization hold, the heat flow of a test field on `ℝ³` is the real
part of a Fourier integral (`R3FreeFormula`). For every test field `φ` and `τ ≥ 0`, for almost every
`y`, the velocity of `heatX τ (embedX φ)` at `y` is the real part of `∫ freeDensity τ φ y ξ dξ`, and
its `j`-th partial derivative is the real part of `∫ freeGradDensity j τ φ y ξ dξ`. The hypotheses
are `Freq.FieldOpRealized`, `Freq.HeatSemigroup`, `Freq.VelocityInvertsHalfSsp`,
`Freq.FreqTrInvL1L2`, `Freq.FreqTrL1L2` and `Freq.FreqTrConjSym`. -/
theorem r3FreeFormula (h1 : Freq.FieldOpRealized) (h2 : Freq.HeatSemigroup)
    (h3 : Freq.VelocityInvertsHalfSsp) (h4 : Freq.FreqTrInvL1L2) (h5 : Freq.FreqTrL1L2)
    (h7 : Freq.FreqTrConjSym) : R3FreeFormula := by
  intro φ hφ τ _
  have hf := isH1Field_of_test hφ
  set W : Freq.L2C := Freq.freqTrR (Freq.complexify (Freq.toLpOrZero 2 φ)) with hW
  have hs : W ∈ Freq.Sig := hat_mem_sig h1 h7 hf
  have hog := ofGrad_ae h1 hf
  have hmem : Freq.ofGrad φ ∈ Freq.Sig :=
    mem_sig_of_ae h1 hs (fun ξ => 2 * π * ‖ξ‖) (fun ξ => by simp) hog
  have hemb : (Freq.embedX φ : Freq.L2C) = Freq.ofGrad φ := by rw [Freq.embedX, dite_eq_left hmem]
  have hWfreqTr := hat_ae h5 hφ
  set S := physRapid hφ with hSdef
  set g : Freq.X := Freq.heatX τ ⟨W, hs⟩ with hgdef
  have hg : ((g : Freq.L2C) : Space → PDE.Analysis.Coef) =ᵐ[volume]
      fun ξ => Freq.heatFactor τ ξ • 𝓕 S ξ := by
    have e : (g : Freq.L2C) = Freq.heatL2 τ W := h2.2.2.2.2.2 τ ⟨W, hs⟩
    rw [e]
    filter_upwards [heat_ae h1 τ W, hWfreqTr] with ξ e1 e2
    rw [Freq.heatL2, e1, e2]
  have hh : ((Freq.heatX τ (Freq.embedX φ) : Freq.X) : Space → PDE.Analysis.Coef) =ᵐ[volume]
      fun ξ => Freq.heatFactor τ ξ • ((2 * π * ‖ξ‖) • 𝓕 S ξ) := by
    rw [h2.2.2.2.2.2 τ (Freq.embedX φ), hemb]
    filter_upwards [heat_ae h1 τ (Freq.ofGrad φ), hog, hWfreqTr] with ξ e1 e2 e3
    rw [Freq.heatL2, e1, e2, e3]
  refine ⟨?_, fun j => ?_⟩
  · have hhalf : Freq.IsHalfSspOf g (Freq.heatX τ (Freq.embedX φ)) := by
      filter_upwards [hg, hh] with ξ e1 e2
      rw [e1, e2, smul_comm]
    filter_upwards [h3 _ _ hhalf, toPhys_heat h4 τ (𝓕 S) g hg] with y e1 e2
    rw [e1, e2]
    congr 2
  · set T : 𝓢(Space, PDE.Analysis.Coef) := 𝓕 (LineDeriv.lineDerivOp (unitVector j) S) with hTdef
    have hT : ∀ ξ, T ξ = (2 * π * Complex.I * ((ξ j : ℝ) : ℂ)) • 𝓕 S ξ :=
      fun ξ => freqTr_deriv_eq hφ j ξ
    have hd : (Freq.fieldOp id (fun ξ => Freq.cmul (Freq.derivSymbol j ξ))
        ((Freq.heatX τ (Freq.embedX φ) : Freq.X) : Freq.L2C) : Space → PDE.Analysis.Coef) =ᵐ[volume]
          fun ξ => Freq.heatFactor τ ξ • T ξ := by
      filter_upwards [derivSymbol_ae h1 j _, hh, Measure.ae_ne volume 0] with ξ e1 e2 hξ
      rw [e1, e2, hT, smul_comm (Freq.derivSymbol j ξ) (Freq.heatFactor τ ξ)]
      congr 1
      rw [← Complex.coe_smul (2 * π * ‖ξ‖) (𝓕 S ξ), smul_smul, deriv_mul j ξ hξ]
    have hpx : Freq.partialX j (Freq.heatX τ (Freq.embedX φ)) =
        Freq.toPhys (Freq.fieldOp id (fun ξ => Freq.cmul (Freq.derivSymbol j ξ))
          ((Freq.heatX τ (Freq.embedX φ) : Freq.X) : Freq.L2C)) := rfl
    rw [hpx]
    filter_upwards [toPhys_heat h4 τ T _ hd] with y e1
    rw [e1]
    congr 2
    funext ξ
    rw [freeGradDensity, freeDensity, hT, freqTrVec_eq hφ,
      smul_comm (Freq.heatFactor τ ξ) (2 * π * Complex.I * ((ξ j : ℝ) : ℂ)),
      smul_comm (expChar y ξ) (2 * π * Complex.I * ((ξ j : ℝ) : ℂ))]

end Breakdown.Periodic
