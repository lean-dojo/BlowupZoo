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
# The framework and the realization on the Fourier side, assembled from their properties

## Motivation

The abstract theory needs a `MildFramework` on a Hilbert space and a `Realization` that ties
it to fields on `ℝ³`. The folder proves the required properties of the model on the Fourier
side one by one, as named propositions. This module packs them into the two structures. It
serves the realization of the equations, which is step 1 of the chain, from a profile to an
orbit (question `unforced`). Every headline chain reaches the module.

## The idea

The framework on `X` has the heat flow `heatX`, the bilinear term `bilinX` and the dilation
`dilX`. Its fields are the semigroup law and the contraction property of the heat flow, the
symmetry and the bound `C τ^{-3/4}` of the bilinear term with its continuity and its
compatibility with the heat flow, the algebra of the dilation, and the compactness of the
bilinear term with one argument in the span of test fields, which is dense. The symmetry of
`bilinX` is proved here, from the symmetric formula that defines it. The realization adds the
action of isometries, the embedding of decaying fields with its norm, and the statement that
a weak solution is a mild solution.

## Main results

* **construction** `Breakdown.Freq.frameOf`: the `MildFramework` on `X` from nine propositions
  (`HeatSemigroup`, `DilationAlgebra`, `DilationContinuous`, `BilinBound`, `BilinContinuous`,
  `BilinShift`, `BilinDilate`, `TestDense`, `BilinCompact`).
* **construction** `Breakdown.Freq.realizationOf`: the `Realization` of `X` from these nine and
  nine further propositions (`RotationAlgebra`, `BilinRotate`, `EmbedLinear`, `EmbedNorm`,
  `EmbedNeZero`, `EmbedRot`, `EmbedDilate`, `MildOfWeak`, `TestSpanSpec`).
* **all** `Breakdown.Freq.bilinX_symm`: `bilinX τ u v = bilinX τ v u` for all `τ`, `u`, `v`.
* **all** `Breakdown.Freq.bilinX_opNorm_le`: under `BilinBound` with constant `C`,
  `‖bilinX τ‖ ≤ C τ^{-3/4}` for `τ > 0`.

## Relations

The propositions are defined in `NavierStokes.Unforced.FreqTr.Statements`, the structures in
`NavierStokes.Unforced.Base.Framework` and `NavierStokes.Unforced.Base.Realization`, and the
operators in `NavierStokes.Unforced.FreqTr.Basic`. `NavierStokes.Unforced.FreqTr.Realization`
applies `realizationOf` to the eighteen proofs of the folder and obtains
`Breakdown.Freq.realization`.

## What stays open

The two constructions take the eighteen propositions as arguments; they are proved in the
other modules of the folder. Several operators of the model (`bilinX`, `rotX`, `embedX`) are
defined by choice with a default value, and have content only through these propositions.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

/-- `bilinX τ u v = bilinX τ v u` for all `τ`, `u`, `v`. -/
theorem bilinX_symm (τ : ℝ) (u v : X) : bilinX τ u v = bilinX τ v u := by
  unfold bilinX
  split_ifs with h
  · apply ext_inner_right ℝ
    intro ψ
    rw [h.2.choose_spec u v ψ, h.2.choose_spec v u ψ]
    unfold bilinForm
    ring
  · rfl

/-- If `BilinBound` holds, then `‖bilinX τ‖ ≤ C τ^{-3/4}` for `τ > 0`, where `C` is the constant
that `BilinBound` gives. -/
theorem bilinX_opNorm_le (hB : BilinBound) (τ : ℝ) (hτ : 0 < τ) :
    ‖bilinX τ‖ ≤ hB.choose * τ ^ (-(3 / 4 : ℝ)) :=
  ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg hB.choose_spec.1 (Real.rpow_nonneg hτ.le _))
    (hB.choose_spec.2 τ hτ)

/-- The `MildFramework` on `X` with `G = heatX`, `K = bilinX` and `D = dilX`, built from nine
propositions taken as hypotheses. They are `HeatSemigroup`, `DilationAlgebra`, `DilationContinuous`,
`BilinBound`, `BilinContinuous`, `BilinShift`, `BilinDilate`, `TestDense` and `BilinCompact`. -/
def frameOf (hH : HeatSemigroup) (hD : DilationAlgebra) (hDc : DilationContinuous)
    (hB : BilinBound) (hBc : BilinContinuous) (hBs : BilinShift) (hBd : BilinDilate)
    (hT : TestDense) (hK : BilinCompact) : MildFramework X where
  G := heatX
  G_zero := hH.1
  G_add := hH.2.1
  G_norm := hH.2.2.1
  G_cont := hH.2.2.2.1
  K := bilinX
  K_symm := bilinX_symm
  CK := hB.choose
  K_bound := fun τ hτ _ => bilinX_opNorm_le hB τ hτ
  K_cont := hBc
  K_shift := hBs
  D := dilX
  D_norm := hD.1
  D_one := hD.2.1
  D_mul := hD.2.2.1
  D_cont := hDc
  D_G := hD.2.2.2.1
  D_K := hBd
  compact := ⟨testSpan, hT, hK⟩

/-- The `Realization` of `X` on the framework `frameOf`, with `rot = rotX` and `embed = embedX`,
built from eighteen propositions taken as hypotheses. They are the nine of `frameOf` and
`RotationAlgebra`, `BilinRotate`, `EmbedLinear`, `EmbedNorm`, `EmbedNeZero`, `EmbedRot`,
`EmbedDilate`, `MildOfWeak` and `TestSpanSpec`. -/
def realizationOf (hH : HeatSemigroup) (hD : DilationAlgebra) (hDc : DilationContinuous)
    (hB : BilinBound) (hBc : BilinContinuous) (hBs : BilinShift) (hBd : BilinDilate)
    (hT : TestDense) (hK : BilinCompact) (hR : RotationAlgebra) (hBr : BilinRotate)
    (hEl : EmbedLinear) (hEn : EmbedNorm) (hEz : EmbedNeZero) (hEr : EmbedRot) (hEd : EmbedDilate)
    (hM : MildOfWeak) (hS : TestSpanSpec) : Realization X where
  F := frameOf hH hD hDc hB hBc hBs hBd hT hK
  rot := rotX
  rot_commutes := fun R => ⟨(hR R).2.1, hBr R, (hR R).2.2⟩
  embed := embedX
  embed_sub := hEl.2.1
  embed_norm := hEn
  embed_ne_zero := hEz
  embed_rot := hEr
  embed_dilate := hEd
  mild_of_weak := fun v a b hab h1 h2 h3 h4 h5 h6 => hM v a b hab ⟨h1, h2, h3, h4, h5, h6⟩
  test := testSpan
  test_dense := hT
  test_spec := hS

end Breakdown.Freq
