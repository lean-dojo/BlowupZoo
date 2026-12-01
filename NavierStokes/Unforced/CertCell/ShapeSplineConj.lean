/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeStatements
public import PDE.Analysis.Complex.Numbers

/-!
# The conjugate of a joined spline is joined and takes the conjugate values

Conjugating a spline means conjugating the coefficients of every polynomial piece on the same mesh.
`Breakdown.CertCell.GivenShape.splineConjugation` shows that if `S` is joined to the orders
`(a, b)`, then so is its conjugate `Spline.conj S`, and `S.conj.evalHalf t x` is the complex
conjugate of `S.evalHalf t x` for all real `t`, `x`. The join conditions survive because conjugation
commutes with the partial derivatives and with the restriction to a real break.
`Breakdown.CertCell.GivenShape.closureDataValid` in
`NavierStokes.Unforced.CertCell.ShapeClosureData` uses the theorem.

## Motivation

The amplitudes of the key `-κ` are the conjugates of the amplitudes of `κ`. For the field of
`-κ` to be the conjugate field, the conjugate spline must have the same regularity and the
conjugate values. This module proves both. It serves the shape step of the cell layer
(question `unforced`).

## The idea

`Spline.conj` conjugates the coefficients of every polynomial piece and keeps the mesh.
Conjugating the coefficients commutes with the partial derivatives and with the substitution
of a real number for one variable. The join conditions are equalities between such
derivatives restricted to a break, and the breaks are real, so they are kept. At a real point
`(t, x)` the value of the conjugated polynomial is the conjugate of the value.

## Main results

* **general lemma** `Breakdown.CertCell.GivenShape.splineConjugation`: the proposition
  `SplineConjugation`. If `S` is joined to the orders `(a, b)`, then so is `S.conj`, and
  `S.conj.evalHalf t x` is the conjugate of `S.evalHalf t x` for all real `t`, `x`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.tDeriv_map_conj`,
  `Breakdown.CertCell.GivenShape.Internal.xDeriv_map_conj`: conjugating the coefficients
  commutes with the iterated partial derivatives in `t` and in `x`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.atFirst_map_conj`,
  `Breakdown.CertCell.GivenShape.Internal.atSecond_map_conj`: it commutes with the
  substitution of a real number for the first or for the second variable.

## Relations

`Spline.conj` is defined in `NavierStokes.Unforced.FracCell.StatementDefs`, and the
proposition in `NavierStokes.Unforced.CertCell.ShapeStatements`. The theorem is the field
`spline_conjugation` of `Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`. It is a hypothesis in
`NavierStokes.Unforced.CertCell.ShapeClosureData`, and
`NavierStokes.Unforced.CertCell.ShapeKeyConj` uses `eval_real_map_conj`.

The module uses the shared lemmas `PDE.Analysis.eval_real_map_conj` of
`PDE.Analysis.Complex.Numbers`.

## What stays open

Nothing: the statement is proved for all joined splines.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellCount atFirst atSecond tDeriv xDeriv)

namespace Internal

theorem tDeriv_map_conj (o : ℕ) (P : MvPolynomial (Fin 2) ℂ) :
    tDeriv o (MvPolynomial.map (starRingEnd ℂ) P) = MvPolynomial.map (starRingEnd ℂ) (tDeriv o P) := by
  unfold tDeriv
  induction o with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, MvPolynomial.pderiv_map]

theorem xDeriv_map_conj (o : ℕ) (P : MvPolynomial (Fin 2) ℂ) :
    xDeriv o (MvPolynomial.map (starRingEnd ℂ) P) = MvPolynomial.map (starRingEnd ℂ) (xDeriv o P) := by
  unfold xDeriv
  induction o with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, MvPolynomial.pderiv_map]

theorem atFirst_map_conj (r : ℝ) (P : MvPolynomial (Fin 2) ℂ) :
    atFirst (r : ℂ) (MvPolynomial.map (starRingEnd ℂ) P) =
      MvPolynomial.map (starRingEnd ℂ) (atFirst (r : ℂ) P) := by
  unfold atFirst
  rw [MvPolynomial.map_bind₁]
  congr 1
  congr 1
  funext k
  split_ifs <;> simp

theorem atSecond_map_conj (r : ℝ) (P : MvPolynomial (Fin 2) ℂ) :
    atSecond (r : ℂ) (MvPolynomial.map (starRingEnd ℂ) P) =
      MvPolynomial.map (starRingEnd ℂ) (atSecond (r : ℂ) P) := by
  unfold atSecond
  rw [MvPolynomial.map_bind₁]
  congr 1
  congr 1
  funext k
  split_ifs <;> simp

end Internal

/-- The proposition `SplineConjugation`. If `S` is joined to the orders `(a, b)`, then so is
`S.conj`, and `S.conj.evalHalf t x` is the conjugate of `S.evalHalf t x` for all real `t`, `x`. -/
theorem splineConjugation : SplineConjugation := by
  intro a b S hS
  refine ⟨⟨hS.mesh, ?_, ?_⟩, ?_⟩
  · intro i hi hic j hj o ho
    change atFirst _ (tDeriv o (MvPolynomial.map (starRingEnd ℂ) (S.piece (i - 1) j))) =
      atFirst _ (tDeriv o (MvPolynomial.map (starRingEnd ℂ) (S.piece i j)))
    rw [Internal.tDeriv_map_conj, Internal.tDeriv_map_conj, Internal.atFirst_map_conj,
      Internal.atFirst_map_conj]
    exact congrArg _ (hS.t_joins i hi hic j hj o ho)
  · intro j hj hjc i hi o ho
    change atSecond _ (xDeriv o (MvPolynomial.map (starRingEnd ℂ) (S.piece i (j - 1)))) =
      atSecond _ (xDeriv o (MvPolynomial.map (starRingEnd ℂ) (S.piece i j)))
    rw [Internal.xDeriv_map_conj, Internal.xDeriv_map_conj, Internal.atSecond_map_conj,
      Internal.atSecond_map_conj]
    exact congrArg _ (hS.x_joins j hj hjc i hi o ho)
  · intro t x
    exact eval_real_map_conj t x _

end GivenShape

end CertCell

end Breakdown
