/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Realization
public import NavierStokes.Unforced.FreqTr.EmbedMem
public import NavierStokes.Unforced.FreqTr.VelocityExists
public import PDE.Analysis.Complex.Definitions

/-!
# The partial derivatives of an element of `X` have zero trace

On the Fourier side an element of `X` has no component along `ξ`, and in physical space this says
that the weak gradient of a slice has zero trace, so that the velocity is divergence free.
`Breakdown.Cert.partialX_divergence` states it: for every `x` in `X`, `∑ᵢ (partialX i x)(y)ᵢ = 0`
for almost every `y`. `NavierStokes.Unforced.Cert.SliceFields`,
`NavierStokes.Unforced.Cert.FreePerturbation` and `NavierStokes.Unforced.Cert.SliceReading` use it.

## Motivation

The space `X` is defined on the Fourier side by the condition `ξ·f̂(ξ) = 0`. The estimates of
a certificate need the same fact in physical space: the weak gradient of a slice has zero
trace, that is, the velocity is divergence free. This module proves it. It is a tool for the
fields of a slice in the fixed point of a certificate (question `unforced`), used in the
chains certificate, coercive, cell and fractional.

## The idea

The map `x ↦ ∑ᵢ (partialX i x)ᵢ` is continuous and linear from `X` to `L²`. For a
divergence-free test field `φ` the fields `partialX i (embedX φ)` are the partial derivatives
of `φ`, so the map sends `embedX φ` to `div φ = 0`. The span of these elements is dense in
`X`, so the map vanishes on `X`.

## Main results

* **all** `Breakdown.Cert.partialX_divergence`: for every `x` in `X`,
  `∑ᵢ (partialX i x)(y)ᵢ = 0` for almost every `y`.
* **definition** `Breakdown.Cert.Internal.SliceFieldsDivergence.divMap`: the continuous linear
  map from `X` to `L²(ℝ³; ℝ³)` whose value has the function `∑ᵢ (partialX i x)ᵢ` as first
  coordinate and zero as the others.
* **all** `Breakdown.Cert.Internal.SliceFieldsDivergence.divMap_embed`,
  `Breakdown.Cert.Internal.SliceFieldsDivergence.divMap_apply_eq_zero`: `divMap (embedX φ) = 0`
  for a divergence-free test field `φ`, and `divMap x = 0` for every `x`.
* **general lemma** `Breakdown.Cert.Internal.SliceFieldsDivergence.divMap_ae`: the formula for
  `divMap x` almost everywhere.

These are all the declarations of the module.

## Relations

The module uses `Breakdown.Freq.partial_holds`, `Breakdown.Freq.testSpan_holds` and
`Breakdown.Freq.testDense_holds` of `NavierStokes.Unforced.FreqTr.Realization`. The result
is used by `NavierStokes.Unforced.Cert.SliceFields`,
`NavierStokes.Unforced.Cert.FreePerturbation` and `NavierStokes.Unforced.Cert.SliceReading`.

## What stays open

Nothing: the statement is proved for every element of `X`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.SliceFieldsDivergence

/-- The continuous linear map from `X` to `L²(ℝ³; ℝ³)` whose value has the function
`∑ᵢ (partialX i x)ᵢ` as first coordinate and zero as the others. -/
def divMap : X →L[ℝ] L2R :=
  ∑ i : Fin 3, (ContinuousLinearMap.compLpL 2 volume (Freq.Internal.EmbedMem.coordReal i)).comp
    (partialX i)

/-- For every `x` in `X`, almost everywhere `divMap x` is `y ↦ (∑ i, (partialX i x) y i) • e₀`, with
`e₀` the first unit vector of `ℝ³`. -/
theorem divMap_ae (x : X) :
    (divMap x : Space → Space) =ᵐ[volume]
      fun y => (∑ i : Fin 3, (partialX i x : Space → Space) y i) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  have hs : divMap x = ∑ i : Fin 3, ContinuousLinearMap.compLpL 2 volume
      (Freq.Internal.EmbedMem.coordReal i) (partialX i x) := by
    simp [divMap]
  rw [hs]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 => ContinuousLinearMap.compLpL 2
      volume (Freq.Internal.EmbedMem.coordReal i) (partialX i x)),
    ae_all_iff.2 fun i : Fin 3 => ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume)
      (Freq.Internal.EmbedMem.coordReal i) (partialX i x)] with y hs hi
  rw [hs, Finset.sum_apply]
  simp only [hi, Freq.Internal.EmbedMem.coordReal_apply]
  rw [← Finset.sum_smul]

theorem divMap_embed {φ : Space → Space} (hφ : IsTestField φ) : divMap (embedX φ) = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hd := isDecayField_of_isTestField hφ
  filter_upwards [divMap_ae (embedX φ), ae_all_iff.2 fun i => partial_holds.1 φ hd i] with y h1 h2
  rw [h1]
  simp only [h2]
  have h3 : ∑ i : Fin 3, partialField φ i y i = 0 := hφ.2.2 y
  rw [h3, zero_smul]
  rfl

theorem divMap_apply_eq_zero (x : X) : divMap x = 0 := by
  have hsub : (testSpan : Set X) ⊆ {z : X | divMap z = 0} := by
    intro z hz
    obtain ⟨ψ, hψ, rfl⟩ := testSpan_holds z hz
    exact divMap_embed hψ
  have hcl := closure_minimal hsub (isClosed_eq divMap.continuous continuous_const)
  rw [testDense_holds.2.closure_eq] at hcl
  exact hcl (mem_univ x)

end Internal.SliceFieldsDivergence

/-- For every `x` in `X`, `∑ᵢ (partialX i x)(y)ᵢ = 0` for almost every `y`. -/
theorem partialX_divergence (x : X) :
    ∀ᵐ y ∂volume, ∑ i : Fin 3, (partialX i x : Space → Space) y i = 0 := by
  have h0 := Internal.SliceFieldsDivergence.divMap_ae x
  rw [Internal.SliceFieldsDivergence.divMap_apply_eq_zero x] at h0
  filter_upwards [h0, Lp.coeFn_zero Space 2 volume] with y h1 h2
  have h3 := congrArg (fun w : Space => w 0) (h1.symm.trans h2)
  simpa using h3

end Breakdown.Cert
