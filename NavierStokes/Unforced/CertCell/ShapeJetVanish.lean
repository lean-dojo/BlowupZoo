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
public import PDE.Analysis.Scalar.Discrete

/-!
# A jet spline with zero coefficients from a time on has zero pieces from that time on

The amplitude splines of an actuator must vanish for chart times `t ≥ tb`, with `tb < 1`, and the
data give them by jet coefficients. `Breakdown.CertCell.GivenShape.jetSplineVanishesFrom` proves
`JetSplineVanishesFrom`: if `H` has jet axes on `[0, 1]` and `[-1, 1]` and its coefficients at the
breaks `≥ tb` of the `t` axis are zero, then `H.toSpline.VanishesFrom tb`. On a cell of the `t` axis
only the nodes at its two ends and its own bubbles have a nonzero polynomial. The theorem is the
field `jet_vanish` of `Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`.

## Motivation

The actuators (the auxiliary forces of a certificate) must have compact support. In shape data
this is the condition that the amplitude splines vanish for chart times `t ≥ tb`, with `tb < 1`
(`Spline.VanishesFrom`). The data give the splines by jet coefficients. This module shows that
it is enough that the coefficients vanish from `tb` on. It serves the shape step of the cell
layer (question `unforced`).

## The idea

The piece of a jet spline on the cell `(i, j)` is the sum, over the degrees of freedom `d` of
the `t` axis and `e` of the `x` axis, of the coefficient `H.coef d e` times a polynomial in `t`
and a polynomial in `x`. On the cell `i` of the `t` axis only three kinds of degrees of freedom
have a nonzero polynomial: the nodes `i` and `i + 1` and the bubbles of the cell `i`. If the
left break of the cell is at least `tb`, the hypotheses make the coefficients of the node `i`
and of the bubbles zero. The breaks increase and the last one is `1`, so the break of the node
`i + 1` is at least `tb` too, and its coefficients vanish. Every term of the sum is zero.

## Main results

* **all** `Breakdown.CertCell.GivenShape.jetSplineVanishesFrom`: the proposition
  `JetSplineVanishesFrom`. For every jet spline `H` whose axes are valid on `[0, 1]` and
  `[-1, 1]` and every real `tb`: if `H.coef (JetDof.node k p) e = 0` whenever the break `k` of
  the `t` axis is at least `tb`, and `H.coef (JetDof.bubble i s) e = 0` whenever the break `i`
  is at least `tb`, then `H.toSpline.VanishesFrom tb`, that is, every piece `(i, j)` whose left
  break in `t` is at least `tb` is the zero polynomial.

The two private lemmas are the monotonicity of the breaks with the default value `1`, and the
vanishing of one term of the sum.

## Relations

`Breakdown.CertCell.GivenShape.JetSplineVanishesFrom` is defined in
`NavierStokes.Unforced.CertCell.ShapeStatements`. The theorem is the field `jet_vanish` of
`Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`.

## What stays open

Nothing: the lemma is proved for all jet splines as stated. That the coefficients of given
actuators vanish from some `tb < 1` on is a condition on the data.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (Spline cellCount)

namespace Internal

private theorem dof_term_zero (H : JetSpline) (tb : ℝ) (hA : IsJetAxis H.tAxis 0 1)
    (hnode : ∀ k p e, tb ≤ H.tAxis.breaks.getD k 1 → H.coef (JetDof.node k p) e = 0)
    (hbub : ∀ i s e, tb ≤ H.tAxis.breaks.getD i 1 → H.coef (JetDof.bubble i s) e = 0)
    (i : ℕ) (hi : tb ≤ H.tAxis.breaks.getD i 1) (d e : JetDof) :
    MvPolynomial.C (H.coef d e) * embedFirst (H.tAxis.dofPoly i d) = 0 := by
  cases d with
  | node k p =>
    simp only [JetAxis.dofPoly]
    split_ifs with hp hk hk1
    · subst hk
      rw [hnode k p e hi]
      simp
    · subst hk1
      rw [hnode (i + 1) p e (hi.trans (getD_le_getD_succ_of_pairwise_lt _ hA.sorted hA.last i))]
      simp
    · simp [embedFirst]
    · simp [embedFirst]
  | bubble i' s =>
    simp only [JetAxis.dofPoly]
    split_ifs with h
    · rw [h.1, hbub i s e hi]
      simp
    · simp [embedFirst]

end Internal

/-- The proposition `JetSplineVanishesFrom`. For every jet spline `H` whose axes are valid on
`[0, 1]` and `[-1, 1]` and every real `tb`: if `H.coef (JetDof.node k p) e = 0` whenever the break
`k` of the `t` axis is at least `tb`, and `H.coef (JetDof.bubble i s) e = 0` whenever the break `i`
is at least `tb`, then `H.toSpline.VanishesFrom tb`, that is, every piece `(i, j)` whose left break
in `t` is at least `tb` is the zero polynomial. -/
theorem jetSplineVanishesFrom : JetSplineVanishesFrom := by
  intro H tb hA _ hnode hbub i j hi
  change (∑ d ∈ H.tAxis.dofs, ∑ e ∈ H.xAxis.dofs,
    MvPolynomial.C (H.coef d e) * embedFirst (H.tAxis.dofPoly i d) * embedSecond (H.xAxis.dofPoly j e)) = 0
  refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => ?_
  rw [Internal.dof_term_zero H tb hA hnode hbub i hi d e, zero_mul]

end GivenShape

end CertCell

end Breakdown
