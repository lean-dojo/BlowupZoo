/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedCoerciveMinorant

/-!
# The block term with a measurable coefficient: definitions for the passage to the limit

The block term `pieceBlockWith` depends on the weak second derivative `HW` only through the
coefficient `vortGradSupWith HW`, a supremum that need not be measurable.
`Breakdown.CoerciveWeak.Internal.PieceDensityPassageWeak.pieceBlockWith_eq` writes it as the block
term for `HW = 0` minus `vortGradSupWith HW y * blockGain m v G σ y`, for all weights and fields.
The lowered block term `Breakdown.CoerciveWeak.Internal.PieceDensityPassageWeak.pieceBlockLower` has
the measurable minorant `vortGradSupLower HW` in place of the supremum.
`NavierStokes.Unforced.Cert.ExtendedCoercivePassageDiff` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage` use these definitions.

## Motivation

In the density inequality for a model with a weak second derivative, the block term
`pieceBlockWith` has the coefficient `vortGradSupWith HW`, a supremum that need not be
measurable. The passage to the limit along smooth perturbations works with integrals of
measurable functions. This module defines the block term with a measurable coefficient. It
serves the passage to the limit in the coercive estimate of an extended certificate (question
`unforced`).

## The idea

The block term depends on the weak second derivative only through one summand for each
vorticity piece: the weight of the piece times `vortGradSupWith HW`, times the norm of the
velocity modes of the piece, times the norm of its vorticity modes. So the block term is the
block term for `HW = 0` minus `vortGradSupWith HW` times a nonnegative gain. The lowered block
term has the measurable minorant `vortGradSupLower HW` in the place of the supremum.

## Main results

* **definition** `Breakdown.CoerciveWeak.Internal.PieceDensityPassageWeak.blockGain`: the sum
  over the vorticity pieces of the weight at `y`, times the norm of the velocity modes of `v`
  in the piece, times the norm of the vorticity modes of `G` in the piece.
* **definition** `Breakdown.CoerciveWeak.Internal.PieceDensityPassageWeak.pieceBlockLower`:
  `pieceBlockWith m W 0 v G H - vortGradSupLower HW · blockGain m v G`.
* **all** `Breakdown.CoerciveWeak.Internal.PieceDensityPassageWeak.pieceBlockWith_eq`: for all
  weights and fields, `pieceBlockWith m W HW v G H` equals
  `pieceBlockWith m W 0 v G H - vortGradSupWith HW · blockGain m v G`.
* **all** `Breakdown.CoerciveWeak.Internal.PieceDensityPassageWeak.blockGain_nonneg`: the gain
  is nonnegative when the weights of the vorticity pieces are.
* **all** `Breakdown.CoerciveWeak.Internal.PieceDensityPassageWeak.vortGradSupWith_zero`: the
  supremum vanishes for `HW = 0`.

## Relations

The module uses `Breakdown.CoerciveWeak.Internal.Minorant.vortGradSupLower` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveMinorant` and `Breakdown.CoerciveWeak.pieceBlockWith`
of `NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`. The definitions are used by
`NavierStokes.Unforced.Cert.ExtendedCoercivePassageDiff` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage`.

## What stays open

Nothing: the module has two definitions and three identities or sign facts that hold for all
weights and fields. That the lowered block term gives the same integrals is proved in
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage`.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace CoerciveWeak

open PieceWeights

namespace Internal.PieceDensityPassageWeak

open Internal.Minorant

section Block

variable {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM)

/-- The sum over the vorticity pieces of the weight at `y` times two norms over the modes of the
piece. The norms are those of the velocity modes of `v` and of the vorticity modes of `G`, that is
`pieceNorm` of `velAmp v κ σ y` and of `vortAmp G κ σ y`. -/
def blockGain (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (σ : ℝ) (y : Space) : ℝ :=
  ∑ β : Fin nE, (m.epsP β).wt y * Coercive.pieceNorm (m.epsP β).modes (fun κ => Coercive.velAmp v κ σ y)
    * Coercive.pieceNorm (m.epsP β).modes (fun κ => Coercive.vortAmp G κ σ y)

/-- The lowered block term: `pieceBlockWith m W 0 v G H σ y` minus
`vortGradSupLower HW y * blockGain m v G σ y`. It is the block term
`pieceBlockWith m W HW v G H σ y` with the measurable minorant `vortGradSupLower HW` in place of the
supremum `vortGradSupWith HW`. -/
def pieceBlockLower (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (σ : ℝ) (y : Space) : ℝ :=
  pieceBlockWith m W 0 v G H σ y - vortGradSupLower HW y * blockGain m v G σ y

/-- The supremum `vortGradSupWith HW y` vanishes for `HW = 0`. It is the supremum over `(σ, φ)` of
`‖vortGradMap (HW σ (axialRot φ y))‖`. -/
theorem vortGradSupWith_zero (y : Space) :
    vortGradSupWith (0 : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) y = 0 := by
  have hz : ∀ p : ℝ × ℝ, ‖vortGradMap ((0 : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) p.1
      (axialRot p.2 y))‖ = 0 := fun p => by
    simp [vortGradMap, vortGrad]
  unfold vortGradSupWith
  simp only [hz, ciSup_const]

/-- The gain `blockGain m v G σ y` is nonnegative when the weights `(m.epsP β).wt` of the vorticity
pieces are nonnegative. -/
theorem blockGain_nonneg (hE : ∀ β y, 0 ≤ (m.epsP β).wt y) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (σ : ℝ) (y : Space) : 0 ≤ blockGain m v G σ y :=
  Finset.sum_nonneg fun β _ => mul_nonneg (mul_nonneg (hE β y) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- For all weights and fields, `pieceBlockWith m W HW v G H` equals `pieceBlockWith m W 0 v G H`
minus `vortGradSupWith HW · blockGain m v G`. -/
theorem pieceBlockWith_eq (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (σ : ℝ) (y : Space) :
    pieceBlockWith m W HW v G H σ y
      = -(-pieceBlockWith m W 0 v G H σ y + vortGradSupWith HW y * blockGain m v G σ y) := by
  have e : ∀ β, pieceEpsBlockWith m W HW v G H β σ y = pieceEpsBlockWith m W 0 v G H β σ y
      - vortGradSupWith HW y * ((m.epsP β).wt y
        * Coercive.pieceNorm (m.epsP β).modes (fun κ => Coercive.velAmp v κ σ y)
        * Coercive.pieceNorm (m.epsP β).modes (fun κ => Coercive.vortAmp G κ σ y)) := by
    intro β
    unfold pieceEpsBlockWith
    rw [vortGradSupWith_zero]
    ring
  unfold pieceBlockWith blockGain
  rw [Finset.sum_congr rfl fun β _ => e β, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

end Block

end Internal.PieceDensityPassageWeak

end CoerciveWeak

end Breakdown
