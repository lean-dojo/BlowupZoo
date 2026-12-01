/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellDataDefs

/-!
# Statement: the weak radial derivative of a velocity mode on a cell

## Motivation

Several proofs of the cell calculus start from one fact: on the rectangle of a cell, the
gradient mode with second index `0` is the weak derivative in `r` of the velocity mode. This
module states it once, so that these proofs can take it as a hypothesis. It serves the
analogue with fractional dissipation (question `unforced`), and the cell layer of the
unforced chain reaches it too.

## The idea

The statement has three parts for a cell box and a field of second order. The velocity mode
is integrable on the rectangle, without a weight. The gradient mode times `lineWeight` is
integrable on the rectangle. For every `C¹` function `ψ` of `r` that vanishes at `r₁` and at
`r₂` and every continuous `t` of `z`, the integral over the rectangle of
`(ψ'(r) v_n + ψ(r) G_n[a, 0]) t(z)` is zero. This is integration by parts in `r` without
boundary terms, tested against functions of `z`.

## Main results

The module has one definition and no theorem.

* **definition** `Breakdown.CellCert.CellAnalysis.ModeRadialWeakStatement`: the proposition
  described above, for every cell box, every field of second order, every `n` and every `a`.

## Relations

The module imports `NavierStokes.Unforced.FracCell.CellDataDefs`. The statement is proved in
`NavierStokes.Unforced.FracCell.ModeRadialWeakProof`
(`Breakdown.CellCert.CellAnalysis.modeRadialWeak`). It is a hypothesis in
`NavierStokes.Unforced.FracCell.ModeRadialLine`, `NavierStokes.Unforced.FracCell.RadialAxisCross`,
`NavierStokes.Unforced.FracCell.RelRadialSide` and
`NavierStokes.Unforced.FracCell.SharpCoefTail`, among others.

## What stays open

The module proves nothing; the proof is in another module.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert

def ModeRadialWeakStatement : Prop :=
  ∀ (K : CellBox), IsCellBox K → ∀ (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H → ∀ (n : ℤ) (a : Fin 3),
      IntegrableOn (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) K.rect ∧
      IntegrableOn (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * gradMode m n G a 0 p) K.rect ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ K.r₁ = 0 → ψ K.r₂ = 0 → ∀ t : ℝ → ℝ, Continuous t →
        ∫ p in K.rect, (((deriv ψ p.1 : ℝ) : ℂ) * modeVec m n v p.1 p.2 a + ((ψ p.1 : ℝ) : ℂ) * gradMode m n G a 0 p)
          * ((t p.2 : ℝ) : ℂ) = 0

end CellAnalysis

end CellCert

end Breakdown
