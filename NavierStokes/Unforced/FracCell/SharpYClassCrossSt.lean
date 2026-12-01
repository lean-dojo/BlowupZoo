/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpYChargeSt

/-!
# Statements on the cross terms between low parts and the remainders of unresolved modes

## Motivation

The proof that the class losses bound the cross terms of a cell is cut into propositions. This
module defines the density of the cross terms and states the proposition on its integrability.
It serves the analogue with fractional dissipation, in the bound of one cell (question
`unforced`).

## The idea

For a set `T` of modes, `classCrossDensity T n n' p` is the real part of the two wave pairings
between the low part of the mode `n` and the remainder of the mode `n'` at the point `p`, set
to zero when `n'` is not in `T`. Its integral with the weight `r` over the rectangle, summed
over `n'` and over the resolved `n`, is the cross term `crossOn T`. The class loss of a pair
`(s, v)` for the class `i` is
`strainDevᵢ · curlSq s + ½ √(7/2) · gradDevᵢ · (ℓ · sumSq s + vecSq v / ℓ)`, with the
deviation bounds of the class and the split length `ℓ`.

## Main results

The module has only definitions, these two.

* **definition** `Breakdown.CellCert.CellAnalysis.SharpParts.classCrossDensity`: the density
  above.
* **definition** `Breakdown.CellCert.CellAnalysis.ClassCrossRegularStatement`: for
  `1 < α < 5/4`, form data, cell data of a cell with an axisymmetric weight and an admissible
  field: for every resolved `n` and every `n'`, `r · classCrossDensity Tᶜ n n'` is integrable
  on the rectangle, with `T` the set of the resolved modes and of the band; and for every
  resolved `n` and every class `i`, `r` times the class loss of the low part of the mode `n` is
  integrable on the rectangle.

## Relations

The module builds on the low parts, the remainders and the wave pairing of
`NavierStokes.Unforced.FracCell.SharpYChargeSt`.
`NavierStokes.Unforced.FracCell.ClassCrossRegular` proves `ClassCrossRegularStatement`;
`NavierStokes.Unforced.FracCell.SharpYClassCrossAe` uses it.

## What stays open

The module states one proposition and does not prove it.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly SharpParts

namespace SharpParts

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (x : FieldTuple k)

open Classical in
def classCrossDensity (T : Set ℤ) (n n' : ℤ) (p : ℝ × ℝ) : ℝ :=
  (if n' ∈ T then
      pairWave c n n' p (lowGrad c K S x n p) (lowVel c K S x n p) (sharpGrad c K S x n' p) (sharpVel c K S x n' p)
        + pairWave c n' n p (sharpGrad c K S x n' p) (sharpVel c K S x n' p) (lowGrad c K S x n p) (lowVel c K S x n p)
      else 0).re

end SharpParts

open SharpParts

def ClassCrossRegularStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x →
      (∀ n ∈ S.resolved, ∀ n', IntegrableOn (fun p : ℝ × ℝ => p.1 * classCrossDensity c K S x (↑(S.resolved ∪ S.band))ᶜ n n' p) K.rect) ∧
      (∀ n ∈ S.resolved, ∀ i, IntegrableOn (fun p : ℝ × ℝ => p.1 * Cl.classLoss S.splitLength i p
        (K.lowStrainAt c.order n S.degHigh x.2.1 p) (K.lowVelocityAt c.order n S.degHigh x.1 p)) K.rect)

end CellAnalysis

end CellCert

end Breakdown
