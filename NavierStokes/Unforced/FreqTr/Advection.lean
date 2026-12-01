/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
import PDE.Analysis.Complex.Definitions

/-!
# The advection term of a decaying field as the trilinear form of the space `X`

For a smooth divergence-free field `f` with decay, the trilinear form `T(u, v, w) = ∫ (u·∇)v · w` of
the space `X`, taken at the symbol of `f`, is the advection term `(f·∇)f` paired with `w`. This is
`Breakdown.Freq.advectionTrilinear`: if `VelocityDecay` and `PartialDecay` hold, then
`advectionPairing f w = trilinear (embedX f) (embedX f) w` for every such `f` and every test field
`w`. `NavierStokes.Unforced.FreqTr.Realization` supplies the two hypotheses, and
`NavierStokes.Unforced.Weak.AdvectionByParts` uses the identity.

## Motivation

The nonlinear term of the equations is defined on the space `X` of symbols through the
trilinear form `T(u, v, w) = ∫ (u·∇)v · w`, written with the abstract velocity and partial
derivatives of elements of `X`. To show that a classical solution is a mild solution one must
know that, for an embedded field, this form is the advection term of the field paired with a
test field. This module proves it. It serves the realization of the equations on the Fourier
side, which is step 1 of the chain, from a profile to an orbit (question `unforced`). Every
headline chain reaches the module.

## The idea

Let `f` be a decaying field in the sense of `IsDecayField`: smooth, divergence free, with
decay. The velocity of its embedding is `f` almost everywhere, and the partial derivatives of
the embedding are the partial derivatives of `f` (two hypotheses). At
each point, `∑ⱼ fⱼ ⟨∂ⱼf, w⟩ = ⟨(∇f) f, w⟩`, which is the integrand of the advection pairing.

## Main results

* **all** `Breakdown.Freq.advectionTrilinear`: assume `VelocityDecay` and `PartialDecay`. Then
  for every `f` with `IsDecayField f` and every test field `w`,
  `advectionPairing f w = trilinear (embedX f) (embedX f) w` (`AdvectionTrilinear`).
* **general lemma** `Breakdown.Freq.Internal.Advection.sum_coord_inner`: for a linear map `L` on
  `ℝ³` and vectors `v`, `a`, `∑ⱼ vⱼ ⟨L eⱼ, a⟩ = ⟨L v, a⟩`.

## Relations

The propositions are defined in `NavierStokes.Unforced.FreqTr.Statements`.
`NavierStokes.Unforced.FreqTr.Realization` supplies the two hypotheses, and
`NavierStokes.Unforced.Weak.AdvectionByParts` uses both declarations;
`NavierStokes.Unforced.Cert.HeldWeakEquation` uses the lemma.

## What stays open

Nothing beyond the two hypotheses, which other modules of the folder prove.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace Internal.Advection

/-- For a linear map `L` on `ℝ³` and vectors `v`, `a`, `∑ⱼ vⱼ ⟨L eⱼ, a⟩ = ⟨L v, a⟩`. -/
theorem sum_coord_inner (L : Space →L[ℝ] Space) (v a : Space) :
    ∑ j : Fin 3, v j * inner ℝ (L (unitVector j)) a = inner ℝ (L v) a := by
  have hv : v = ∑ j : Fin 3, v j • unitVector j := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
    simpa [unitVector] using this.symm
  conv_rhs => rw [hv]
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_left]

end Internal.Advection

/-- If `VelocityDecay` and `PartialDecay` hold, then
`advectionPairing f w = trilinear (embedX f) (embedX f) w` for every decay field `f` and every test
field `w`. This is the proposition `AdvectionTrilinear`. `VelocityDecay` and `PartialDecay` say that
`velocity (embedX f) = f` and `partialX j (embedX f) = partialField f j` almost everywhere for a
decay field `f`. -/
theorem advectionTrilinear (h1 : VelocityDecay) (h2 : PartialDecay) :
    AdvectionTrilinear := by
  intro f w hf _
  unfold advectionPairing trilinear
  refine integral_congr_ae ?_
  filter_upwards [h1 f hf, ae_all_iff.2 (fun j => h2 f hf j)] with x hv hp
  simp only [hv, hp, partialField, advectionAt]
  exact (Internal.Advection.sum_coord_inner (fderiv ℝ f x) (f x) (w x)).symm

end Breakdown.Freq
