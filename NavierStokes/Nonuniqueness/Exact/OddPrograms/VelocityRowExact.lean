/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ExactRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The rows of the weighted velocity of a stored odd field are the Laurent rows of its tables

## Motivation

A pairing of a residual with a stored odd field `v` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5, pp. 42-43) is a sum over nodes `β` of integrals in `θ` of
products of two rows: a row of the residual and a row of the weighted velocity
`sin β / cos² β ⟨frame, v⟩`. The rules take the Laurent rows of the tables
`B.weightedVelocityTrig k` (`velocityLaurentRow`). The row program approximates the rows
`massRow B k β`, which are sums over the angular columns of the field. Are these the same
rows, slot by slot, at every `β`?

## The idea

The weighted table is the table of column `0` plus `sin β` times the quotient by `cos β` of
the table of the later columns. The quotients are trigonometric polynomials, so both parts
have values at every `β`, also where `cos β = 0`: column `0` through the cosine polynomials
`cos ((2m+1)β) / cos β`, the later columns through the quotient table. These two values add up
to the series of `massRow B k β`, a cosine series for the radial component and a sine series
for the other two.

A table with the parity in `θ` of a velocity component is the series of one of its two
Laurent rows, and a symmetric row is determined by its cosine series, an antisymmetric one by
its sine series. So a row with the shape of the component whose series is the value of the
table is the Laurent row of the table. The window `2L` of `massRow` is the degree in `θ` of
the table: no table is padded.

## Main results

* `laurentShape_massRow` (scope: all stored odd fields, all components, all `β`): the row
  `massRow B k β` is symmetric for the radial component and antisymmetric for the other two.
* `laurentEval_massRow` (scope: all stored odd fields `B`, all components `k`, all `(β, θ)`;
  no condition on `cos β`): the series of `massRow B k β` at `θ` is the value of
  `B.weightedVelocityTrig k` at `(β, θ)`.
* `massRow_eq_velocityLaurentRow` (scope: all stored odd fields `B`, all `β`, all components
  `k`, all slots `q < 4L + 1`): `massRow B k β q` is the entry `q` of
  `velocityLaurentRow (fun k ↦ B.weightedVelocityTrig k) β (2 * L) k`.

## Relations

`massRow` (`Exact/OddPrograms/ExactLeaves.lean`); its series `laurentCos_massRow_zero`,
`laurentSin_massRow_one`, `laurentSin_massRow_two` (`Exact/OddPrograms/FieldOnlyValues.lean`)
and its symmetry `isLaurentSymm_massRow_zero`, `isLaurentAnti_massRow_one`,
`isLaurentAnti_massRow_two` (`Exact/OddPrograms/LeafValues.lean`);
`Eigenpair.CandidateCoefficients.weightedVelocityTrig`, `weightedVelocityTrig_parityAtθ_zero`
(`Exact/Odd/ResidualRule.lean`); the quotients of column `0` by `cos β`,
`EigenResidual.eval_divCosβ_firstVelocityTrig_zero`, `_one`, `_two`
(`ExactCert/EigenResidual/ExactVars.lean`); `ParityAtθ.eq_mul_cosLaurentRowθ`,
`ParityAtθ.eq_mul_sinLaurentRowθ` (staged,
`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/TrigPoly2RowParity.lean`);
`velocityLaurentRow`, `VelocityRowsNear` (`Exact/OddPrograms/RowsNear.lean`);
`eq_mul_velocityLaurentRow_of_laurentEval` (`Exact/OddPrograms/ExactRows.lean`), which also
gives `coeff_velExprOf_eq_mul_velocityLaurentRow` there. The program
rows that approximate `massRow` are `RowKernel.weightedVelocityRow`
(`Exact/OddPrograms/VelocityRowPrograms.lean`).

## What stays open

The entries of `massRow B k β` at and past the slot `4L + 1` are not compared. The distance of
the program rows from `massRow` is not in this module.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank (LaurentShape velocityParityθ₀)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)

variable {M L Nβ Nθ : ℕ}

variable (B : Eigenpair.CandidateCoefficients M L)

/-- **The shape of the row of the weighted velocity** of the component `k` of a stored odd
field, at every `β`: symmetric on the window `2L` for the radial component, antisymmetric for
the polar and the azimuthal one. -/
theorem laurentShape_massRow (k : Fin 3) (β : ℝ) :
    LaurentShape (decide (k = 0)) (2 * L) (massRow B k β) := by
  fin_cases k
  · exact isLaurentSymm_massRow_zero B β
  · exact isLaurentAnti_massRow_one B β
  · exact isLaurentAnti_massRow_two B β

/-- **The series of the row of the weighted velocity is the value of the weighted table.**
For every stored odd field `B`, every component `k` and every `(β, θ)`: the series on the
window `2L` of `massRow B k β`, a cosine series for the radial component and a sine series for
the other two, has at `θ` the value of `B.weightedVelocityTrig k` at `(β, θ)`. Nothing is
assumed about `cos β`: the table is the table of column `0` plus `sin β` times the quotient by
`cos β` of the table of the later columns, and both quotients are trigonometric
polynomials. -/
theorem laurentEval_massRow (k : Fin 3) (β θ : ℝ) :
    laurentEval (decide (k = 0)) (2 * L) (massRow B k β) θ =
      (B.weightedVelocityTrig k).eval β θ := by
  -- the table is the table of column `0` plus `sin β` times the later quotient table
  have hadd : ∀ c : Fin 3, (B.weightedVelocityTrig c).eval β θ =
      (B.firstColumn.weightedVelocityTrig c).eval β θ +
        Real.sin β * (divCosβ (B.laterVelocityTrig c)).eval β θ := fun c ↦ by
    rw [Eigenpair.CandidateCoefficients.weightedVelocityTrig, eval_add,
      eval_resize (by omega) (by omega), eval_mul, eval_sinβ]
  fin_cases k
  · change laurentCos (2 * L) (massRow B 0 β) θ = (B.weightedVelocityTrig 0).eval β θ
    rw [laurentCos_massRow_zero, hadd, FiniteRank.OddCoefficients.weightedVelocityTrig,
      eval_resize (by omega) (by omega), eval_mul, eval_sinβ,
      EigenResidual.eval_divCosβ_firstVelocityTrig_zero B]
    ring
  · change laurentSin (2 * L) (massRow B 1 β) θ = (B.weightedVelocityTrig 1).eval β θ
    rw [laurentSin_massRow_one, hadd, FiniteRank.OddCoefficients.weightedVelocityTrig,
      eval_resize (by omega) (by omega), eval_mul, eval_sinβ,
      EigenResidual.eval_divCosβ_firstVelocityTrig_one B]
    ring
  · change laurentSin (2 * L) (massRow B 2 β) θ = (B.weightedVelocityTrig 2).eval β θ
    rw [laurentSin_massRow_two, hadd, FiniteRank.OddCoefficients.weightedVelocityTrig,
      eval_resize (by omega) (by omega), eval_mul, eval_sinβ,
      EigenResidual.eval_divCosβ_firstVelocityTrig_two B]
    ring

/-- **The rows of the weighted velocity are the Laurent rows of the weighted tables.** For
every stored odd field `B`, every `β`, every component `k` and every slot `q < 4L + 1`: the
entry `q` of `massRow B k β`, the sum over the angular columns of `sin β` times the quotient by
`cos β` of the column, is the entry `q` of the Laurent row on the window `2L` at `β` of the
table `B.weightedVelocityTrig k`, the cosine row for the radial component and the sine row for
the other two. The window is the degree in `θ` of the table, so the table is not padded. The
parity of the table is `weightedVelocityTrig_parityAtθ_zero`. -/
theorem massRow_eq_velocityLaurentRow (β : ℝ) (k : Fin 3) {q : ℕ}
    (hq : q < 2 * (2 * L) + 1) :
    massRow B k β q =
      velocityLaurentRow (fun k ↦ B.weightedVelocityTrig k) β (2 * L) k q := by
  have h := eq_mul_velocityLaurentRow_of_laurentEval
    (p := fun k ↦ B.weightedVelocityTrig k)
    (fun k ↦ B.weightedVelocityTrig_parityAtθ_zero k) (β := β) (c := 1) k
    (laurentShape_massRow B k β)
    (fun θ ↦ (laurentEval_massRow B k β θ).trans (one_mul _).symm) hq
  rwa [one_mul] at h

end NavierStokes.Nonuniqueness.Exact.OddPrograms
