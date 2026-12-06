/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Instance
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.ProgramCheck
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenRadRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPolRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenSwRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPrRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenA0Rows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenB0Rows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TrigTable2008Data
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Instance
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RadRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.PolRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SwRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.PrRows
public import CAS.Numerics.PairForms

/-!
# The node test of the gradient of the stored eigenfunction

## Motivation

(4.69) of arXiv:2509.25116v3 (p. 42) bounds the gradient of the eigenfunction away from the
origin. The grid bound (7.2) of the paper (p. 67), which is stated there for one scalar
function, has a form for the Euclidean norm of several tables, and that form takes the largest
Frobenius norm of the gradient at the nodes of a grid. Which test on the variables of the row
program of the (4.66) certificate bounds that norm at the nodes of a row?

## The idea

In the spherical frame at the point `r = 22 tan β` the nine entries of the gradient are
`cos² β / 22` times polynomials in 22 node variables of the row program: the words of `sin β`,
`cos β`, `sin θ`, `cos θ`; the values, the `β` derivatives, three quotients and the `θ`
derivatives of these quotients of the tables of the columns `l ≥ 1` and of the swirl; and six
numbers of column 0. The part of column 0 is odd about `β = 0` and the part of the later
columns is even, so the gradient at `-β` is, up to a sign, the difference of the two parts at
`β`, and the grid bound needs the norm of both combinations at the nodes of the quadrant. The
test forms the nine entries of `±F + V` on pairs of natural numbers at one scale, `2^306`
after the factor `cos² β` is taken out, adds their squares, multiplies by the square of
`cos² β`, and compares the integer with one threshold for both signs. Here `F` and `V` are the
two parts of `22` times the gradient. Six terms take the factor `2^62`: a factor row with no
word next to it, or the origin quotient of column 0 with one word. Four entries have no part
of column 0, and two of them, `(0, 2)` and `(1, 2)`, are products with a sign that the test
drops; their squares do not depend on it.

## Main results

* `gradOriginPair`, `gradSq` (definitions, for all node variables): the origin quotient of
  column 0 at the scale `2^244`, and the integer `∑ (±F + V)²` of the nine entries at a node,
  at the scale `2^860`: `22²` times the sum of the squares of the nine entries of the gradient
  for the sign `+`.
* `gradRowCheck` (definition, for all node variables, every number of nodes and every stride):
  the test of both signs at the nodes `d · m`, `m ≤ P`, of a row against a threshold.
* `gradThreshold`, `gradRowCheckAt` (one example, the November eigenfunction): the threshold
  `⌊736164 · 2^860 / 10^6⌋`, which stands for a Frobenius norm of at most `0.039` (`22 · 0.039`
  is `0.858`, and its square `0.736164`), and the test of the row `j ≤ 2008` at every second
  node of `θ`.

## Relations

`eigenNodeVars`, `signedPair` are those of `EigenResidual.RowCheck`, `pairSq` is level 8's,
`pairMul`, `pairAdd`, `pairSub`, `pairSmul` are SymLean's, and the arguments of
`gradRowCheckAt` are those of `eigenRowCheckAt` (`EigenResidual.RowBounds`) and of
`supRowCheckAt` (`EigenResidual.SupProgram`, the test of (4.68), which this module does not
import). The entries are those of `Eigenpair.CandidateCoefficients.gradientTrig`
(`Exact/Odd/GradientSup.lean`), as polynomials in the node variables
(`EigenResidual.GradFormula`). The modules `GradRows*` run the test in the kernel,
`EigenResidual.GradNode` proves what a passing test gives, and `EigenResidual.GradBound` uses
it for (4.69).

## What stays open

Nothing is proved here. The module has definitions only, so that a change of a proof about the
test does not rebuild the row checks. That the integer is the sum of the squares of the nine
entries, and what a passing test gives, are in `EigenResidual.GradNode`. The stride two
in `θ` is a choice: with the 706 nodes `θ = m π / 1410` the factor of the grid bound for the
degree `(606, 301)` is `1.0921`, and `0.039 · 1.0921 = 0.04259` is below `0.0432`; with the
1411 nodes of the row the factor would be `1.0440` and the test twice as long.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The origin quotient `q_f + q_g` of column 0 (the variables `46`, `47`) on pairs, with the
factor `2^62` that brings a number of column 0 to the scale `2^244` of a factor row. -/
def gradOriginPair (x : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  pairSmul (Nat.pow 2 62) (pairAdd (x 46) (x 47))

/-- The sum of the squares of the nine entries of `±F + V` at a node, on pairs: `F` is the
part of column 0 and `V` the part of the later columns of `22` times the gradient in the
spherical frame. Each entry is `cos² β` times a polynomial at the scale `2^306`; the squares of
the nine polynomials are added and multiplied by the square of `cos² β`, so the integer has the
scale `2^860`. The entries, in the order `(0,0)`, `(0,1)`, `(0,2)`, `(1,0)`, ..., `(2,2)`:
`±(c f' - s f) cos θ + (c ∂_β V₀ - s V₀)`, `∓ q sin θ + (∂_θ (V₀ / s) - P sin θ)`, `S sin θ`,
`±(c g' - s g) sin θ + (c ∂_β V₁ - s V₁)`, `± q cos θ + (∂_θ P sin θ + P cos θ + V₀ / s)`,
`S cos θ`, `c ∂_β V₂ - s V₂`, `∂_θ S sin θ + S cos θ`, `± q cos θ + (V₀ / s + P cos θ)`, with
`s = sin β`, `c = cos β`, `P = V₁ / (sin β sin θ)`, `S = V₂ / (sin β sin θ)` and
`q = q_f + q_g`. -/
def gradSq (neg : Bool) (x : ℕ → ℕ × ℕ) : ℕ :=
  Nat.mul (pairSq (pairMul (x 1) (x 1)))
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (pairSq (pairAdd
        (signedPair neg
          (pairMul (pairSub (pairMul (x 1) (x 41)) (pairMul (x 0) (x 40))) (x 3)))
        (pairSub (pairMul (x 1) (x 15)) (pairMul (x 0) (x 14)))))
      (pairSq (pairSub
        (pairSub (pairSmul (Nat.pow 2 62) (x 19)) (pairMul (x 26) (x 2)))
        (signedPair neg (pairMul (gradOriginPair x) (x 2))))))
      (pairSq (pairMul (x 34) (x 2))))
      (pairSq (pairAdd
        (signedPair neg
          (pairMul (pairSub (pairMul (x 1) (x 44)) (pairMul (x 0) (x 43))) (x 2)))
        (pairSub (pairMul (x 1) (x 23)) (pairMul (x 0) (x 22))))))
      (pairSq (pairAdd
        (signedPair neg (pairMul (gradOriginPair x) (x 3)))
        (pairAdd (pairAdd (pairMul (x 27) (x 2)) (pairMul (x 26) (x 3)))
          (pairSmul (Nat.pow 2 62) (x 18))))))
      (pairSq (pairMul (x 34) (x 3))))
      (pairSq (pairSub (pairMul (x 1) (x 30)) (pairMul (x 0) (x 29)))))
      (pairSq (pairAdd (pairMul (x 35) (x 2)) (pairMul (x 34) (x 3)))))
      (pairSq (pairAdd
        (signedPair neg (pairMul (gradOriginPair x) (x 3)))
        (pairAdd (pairSmul (Nat.pow 2 62) (x 18)) (pairMul (x 26) (x 3))))))

/-- The test of a row with the stride `d`: at each of the nodes `d · m`, `m ≤ P`, the integers
`gradSq false` and `gradSq true` of the node variables are at most `G`. -/
def gradRowCheck (P d : ℕ) (x : ℕ → ℕ → ℕ × ℕ) (G : ℕ) : Bool :=
  natAll (P + 1) fun m ↦
    Nat.ble (gradSq false (x (Nat.mul d m))) G && Nat.ble (gradSq true (x (Nat.mul d m))) G

/-- The threshold of the node test of the gradient of the November eigenfunction:
`⌊736164 · 2^860 / 10^6⌋`. A passing test says that `∑ (±F + V)²`, with `F` and `V` the two
parts of `22` times the gradient, is at most `0.736164 = (22 · 0.039)²` for the program values,
a Frobenius norm of at most `0.039`. -/
def gradThreshold : ℕ := Nat.div (Nat.mul 736164 (Nat.pow 2 860)) (Nat.pow 10 6)

/-- The node test of the gradient of the stored November eigenfunction at the row `j`: for both
signs of the part of column 0 the integer of the nine entries is at most `gradThreshold` at the
706 nodes `θ = 2 m π / 2820`, `m ≤ 705`, of the row. The node variables are those of
`eigenRowCheckAt j`. -/
def gradRowCheckAt (j : ℕ) : Bool :=
  gradRowCheck 705 2
    (eigenNodeVars (betaWord 2008 trigTableLiteral2008 1 1 j)
      (betaWord 2008 trigTableLiteral2008 0 1 j) (betaWord 1410 tables.lit 1 1)
      (betaWord 1410 tables.lit 0 1)
      (eigenFactorRows tables oddTables 2008 700 300 trigTableLiteral2008 profileRad
        profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr j)
      (firstScalar 2008 300 trigTableLiteral2008 eigenA0 eigenB0 j))
    gradThreshold

end NavierStokes.Nonuniqueness.Exact.EigenResidual
