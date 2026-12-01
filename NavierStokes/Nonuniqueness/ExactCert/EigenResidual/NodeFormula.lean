/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.PairPolynomial
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

/-!
# The residual of the eigenpair at a node as polynomials

## Motivation

At a node `(β, θ)` the weighted residual of the stored eigenpair is `a + p + b`: the velocity
part of column 0, the pressure part and the part of the later columns. At the three reflected
nodes of the orbit of `β` it is `-a - p + b`, `a - p + b` and `-a + p + b`. Which polynomials
in which node variables are the three parts, and which integer program evaluates them?

## The idea

There are 53 node variables: the sines and cosines of the two angles (`0` to `3`), ten factors
of the profile (`4` to `13`), 26 factors of the later columns (`14` to `39`), ten numbers of
column 0 (`40` to `49`) and three factors of the pressure (`50` to `52`). Each component of each
part is a polynomial in them, written once as a formula with the inverse scales `κ₁`, `κ₂` and
the eigenvalue, once as a list of integer monomials for the perturbation bound, and once as
straight-line code on pairs of natural numbers. The code reads the variables that do not
depend on the `θ` node (`sin β`, `cos β` and the numbers of column 0) from a map `c` of its own
and the others from the map `x` of the node (`eigenPick`), and it forms the products of the
first kind first. The row check passes the same closed term `c` at every node of a row, so
these products are the same terms at every node and the kernel, which caches reductions by
term, forms them once in a row: 248 of the 362 products of a node. The three parts are kept
apart; the row check adds them with the four sign combinations.

## Main results

All for the scale `22` and the stored eigenvalue, which is `-4077108353970909 / 2 ^ 55`
(scope: one example); the formulas hold for all `κ₁`, `κ₂`, `lam` and all values of the
variables.

* `firstFormula0/1/2`, `pressureFormula0/1`, `laterFormula0/1/2`: the components of `a`, `p`,
  `b`. The third component of `p` is zero.
* `firstMonomials0/1/2`, `pressureMonomials0/1`, `laterMonomials0/1/2`, with
  `pairPolyValue_*`: the lists evaluate to `968 · 2 ^ 55` times the formulas.
* `eigenScale`, `eigenPick`: the scale of a node variable, and the map that it is read from.
* `firstPair0/1/2`, `pressurePair0/1`, `laterPair0/1/2`, with `pairValue_*`: the code on the
  maps `c` and `x` evaluates to `968 · 2 ^ 55 · 2 ^ 674` times the formulas at the scaled
  variables of `eigenPick c x`.

## Relations

This is the twin of `NavierStokes.SpectralProfile.residualFormula0`, `residualMonomials0`,
`residualPair0` and their links (`Profile/ResidualNodeFormula.lean`) for the linearized
operator. The operator tables are `CompactifiedTrig.drift`, `convection`, `radialLaplacian`,
`angularLaplacian`, `pressureGradient` and `originAngularLaplacian`. `CAS.Numerics.pairMul`,
`pairAdd`, `PairMonomial` and `pairPolyValue` are SymLean's.

## What stays open

That the formulas at the exact node variables are the values of
`CandidateCoefficients.rawResidualTrig` is not proved here. `EigenResidual.ExactVars` proves it
(`comboFormula_eigenExactVars`, and `massFormula_eigenExactVars` for the weighted velocity).

Written by `Computation/Exact/generate-eigen-residual.py` (stage `formula`); do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics

/-- The scale of the node variable `v`: its stored pair stands for the value times `2 ^ eigenScale
v`. The angles have 62 bits, the factor rows 244, the numbers of column 0 (variables `40` to `49`)
182. -/
def eigenScale (v : ℕ) : ℕ :=
  if v < 4 then 62 else if v < 40 then 244 else if v < 50 then 182 else 244

/-- The node variable `v` of a pair code: read from the map `c` if it is constant along a row (the
words of `sin β` and `cos β`, variables `0` and `1`, and the ten numbers of column 0, variables `40`
to `49`), and from the map `x` of the node otherwise. -/
def eigenPick (c x : ℕ → ℕ × ℕ) (v : ℕ) : ℕ × ℕ :=
  if v < 2 then c v else if v < 40 then x v else if v < 50 then c v else x v

/-- Component `0` of the part of the columns `l ≥ 1` and of the swirl at a node, in the 53 node
variables `y`, for all inverse scales `κ₁`, `κ₂` and every number `lam` in the place of the
eigenvalue. -/
noncomputable def laterFormula0 (κ₁ κ₂ lam : ℝ) (y : ℕ → ℝ) : ℝ :=
  let sb := y 0
  let cb := y 1
  let st := y 2
  let ct := y 3
  let A0 := y 4
  let A0b := y 5
  let A0t := y 6
  let A1 := y 7
  let A2 := y 10
  let V0 := y 14
  let V0b := y 15
  let V0bb := y 16
  let V0t := y 17
  let Q0 := y 18
  let Z := y 20
  let Zt := y 21
  let V1 := y 22
  let W1 := y 26
  let W1t := y 27
  let V2 := y 29
  let D0 := y 37
  (-(1 / 2) * (sb * cb * V0 + sb ^ 2 * V0b) +
      κ₁ * (sb * cb * A0 * (cb * V0b - sb * V0) + cb * (A1 * V0t - A1 * V1 - A2 * V2)) +
      κ₁ * (sb * cb * V0 * (cb * A0b - sb * A0) + cb * (V1 * A0t - V1 * A1 - V2 * A2)) -
      κ₂ * (-3 * sb * cb ^ 3 * V0 + (2 * cb ^ 4 - 2 * sb ^ 2 * cb ^ 2) * V0b +
        sb * cb ^ 3 * V0bb) -
      κ₂ * cb * (2 * ct * Z + st * Zt - 2 * Q0 - 4 * ct * W1 - 2 * st * W1t) -
      lam * sb * D0)

/-- Component `1` of the part of the columns `l ≥ 1` and of the swirl at a node, in the 53 node
variables `y`, for all inverse scales `κ₁`, `κ₂` and every number `lam` in the place of the
eigenvalue. -/
noncomputable def laterFormula1 (κ₁ κ₂ lam : ℝ) (y : ℕ → ℝ) : ℝ :=
  let sb := y 0
  let cb := y 1
  let st := y 2
  let ct := y 3
  let A0 := y 4
  let A1 := y 7
  let A1b := y 8
  let A1t := y 9
  let A2 := y 10
  let A2q := y 13
  let V0 := y 14
  let Q0t := y 19
  let V1 := y 22
  let V1b := y 23
  let V1bb := y 24
  let V1t := y 25
  let W1 := y 26
  let W1t := y 27
  let W1tt := y 28
  let V2 := y 29
  let V2q := y 33
  let D1 := y 38
  (-(1 / 2) * (sb * cb * V1 + sb ^ 2 * V1b) +
      κ₁ * (sb * cb * A0 * (cb * V1b - sb * V1) + cb * (A1 * V1t + A1 * V0 - ct * A2 * V2q)) +
      κ₁ * (sb * cb * V0 * (cb * A1b - sb * A1) + cb * (V1 * A1t + V1 * A0 - ct * V2 * A2q)) -
      κ₂ * (-3 * sb * cb ^ 3 * V1 + (2 * cb ^ 4 - 2 * sb ^ 2 * cb ^ 2) * V1b +
        sb * cb ^ 3 * V1bb) -
      κ₂ * cb * (-2 * st * W1 + 3 * ct * W1t + st * W1tt + 2 * Q0t) -
      lam * sb * D1)

/-- Component `2` of the part of the columns `l ≥ 1` and of the swirl at a node, in the 53 node
variables `y`, for all inverse scales `κ₁`, `κ₂` and every number `lam` in the place of the
eigenvalue. -/
noncomputable def laterFormula2 (κ₁ κ₂ lam : ℝ) (y : ℕ → ℝ) : ℝ :=
  let sb := y 0
  let cb := y 1
  let st := y 2
  let ct := y 3
  let A0 := y 4
  let A1 := y 7
  let A2 := y 10
  let A2b := y 11
  let A2t := y 12
  let A2q := y 13
  let V0 := y 14
  let V1 := y 22
  let V2 := y 29
  let V2b := y 30
  let V2bb := y 31
  let V2t := y 32
  let V2q := y 33
  let W2 := y 34
  let W2t := y 35
  let W2tt := y 36
  let D2 := y 39
  (-(1 / 2) * (sb * cb * V2 + sb ^ 2 * V2b) +
      κ₁ * (sb * cb * A0 * (cb * V2b - sb * V2) + cb * (A1 * V2t + A2 * V0 + ct * A2q * V1)) +
      κ₁ * (sb * cb * V0 * (cb * A2b - sb * A2) + cb * (V1 * A2t + V2 * A0 + ct * V2q * A1)) -
      κ₂ * (-3 * sb * cb ^ 3 * V2 + (2 * cb ^ 4 - 2 * sb ^ 2 * cb ^ 2) * V2b +
        sb * cb ^ 3 * V2bb) -
      κ₂ * cb * (-2 * st * W2 + 3 * ct * W2t + st * W2tt) -
      lam * sb * D2)

/-- Component `0` of the velocity part of column 0 at a node, in the 53 node variables `y`, for all
inverse scales `κ₁`, `κ₂` and every number `lam` in the place of the eigenvalue. -/
noncomputable def firstFormula0 (κ₁ κ₂ lam : ℝ) (y : ℕ → ℝ) : ℝ :=
  let sb := y 0
  let cb := y 1
  let st := y 2
  let ct := y 3
  let A0 := y 4
  let A0b := y 5
  let A0t := y 6
  let A1 := y 7
  let f := y 40
  let f1 := y 41
  let f2 := y 42
  let g := y 43
  let qf := y 46
  let qg := y 47
  let Df := y 48
  (-(1 / 2) * (sb * cb * (f * ct) + sb ^ 2 * (f1 * ct)) +
      κ₁ * (sb * cb * A0 * (cb * (f1 * ct) - sb * (f * ct)) +
        cb * (A1 * (-(f * st)) - A1 * (g * st))) +
      κ₁ * (sb * cb * (f * ct) * (cb * A0b - sb * A0) + cb * (g * st * A0t - g * st * A1)) -
      κ₂ * (-3 * sb * cb ^ 3 * (f * ct) + (2 * cb ^ 4 - 2 * sb ^ 2 * cb ^ 2) * (f1 * ct) +
        sb * cb ^ 3 * (f2 * ct)) -
      κ₂ * cb * (-4 * (qf + qg) * ct) -
      lam * sb * (Df * ct))

/-- Component `1` of the velocity part of column 0 at a node, in the 53 node variables `y`, for all
inverse scales `κ₁`, `κ₂` and every number `lam` in the place of the eigenvalue. -/
noncomputable def firstFormula1 (κ₁ κ₂ lam : ℝ) (y : ℕ → ℝ) : ℝ :=
  let sb := y 0
  let cb := y 1
  let st := y 2
  let ct := y 3
  let A0 := y 4
  let A1 := y 7
  let A1b := y 8
  let A1t := y 9
  let f := y 40
  let g := y 43
  let g1 := y 44
  let g2 := y 45
  let qf := y 46
  let qg := y 47
  let Dg := y 49
  (-(1 / 2) * (sb * cb * (g * st) + sb ^ 2 * (g1 * st)) +
      κ₁ * (sb * cb * A0 * (cb * (g1 * st) - sb * (g * st)) +
        cb * (A1 * (g * ct) + A1 * (f * ct))) +
      κ₁ * (sb * cb * (f * ct) * (cb * A1b - sb * A1) + cb * (g * st * A1t + g * st * A0)) -
      κ₂ * (-3 * sb * cb ^ 3 * (g * st) + (2 * cb ^ 4 - 2 * sb ^ 2 * cb ^ 2) * (g1 * st) +
        sb * cb ^ 3 * (g2 * st)) -
      κ₂ * cb * (-2 * (qf + qg) * st) -
      lam * sb * (Dg * st))

/-- Component `2` of the velocity part of column 0 at a node, in the 53 node variables `y`, for all
inverse scales `κ₁`, `κ₂` and every number `lam` in the place of the eigenvalue. -/
noncomputable def firstFormula2 (κ₁ _κ₂ _lam : ℝ) (y : ℕ → ℝ) : ℝ :=
  let sb := y 0
  let cb := y 1
  let st := y 2
  let ct := y 3
  let A2 := y 10
  let A2b := y 11
  let A2t := y 12
  let A2q := y 13
  let f := y 40
  let g := y 43
  (κ₁ * (cb * (A2 * (f * ct) + ct * A2q * (g * st))) +
      κ₁ * (sb * cb * (f * ct) * (cb * A2b - sb * A2) + cb * (g * st * A2t)))

/-- Component `0` of the pressure part at a node, in the 53 node variables `y`, for all inverse
scales `κ₁`, `κ₂` and every number `lam` in the place of the eigenvalue. -/
noncomputable def pressureFormula0 (κ₁ _κ₂ _lam : ℝ) (y : ℕ → ℝ) : ℝ :=
  let sb := y 0
  let cb := y 1
  let P := y 50
  let Pb := y 51
  (-(κ₁ * (sb * cb * Pb - sb ^ 2 * P)))

/-- Component `1` of the pressure part at a node, in the 53 node variables `y`, for all inverse
scales `κ₁`, `κ₂` and every number `lam` in the place of the eigenvalue. -/
noncomputable def pressureFormula1 (κ₁ _κ₂ _lam : ℝ) (y : ℕ → ℝ) : ℝ :=
  let Pt := y 52
  (-(κ₁ * Pt))

/-- The integer polynomial `968 · 2 ^ 55 ·` component `0` of the part of the columns `l ≥ 1` and of
the swirl, at the scale `22` and the stored eigenvalue, as monomials. -/
def laterMonomials0 : List PairMonomial :=
  [⟨false, 144115188075855872, [0, 0, 1, 1, 15]⟩,
    ⟨true, 3170534137668829184, [0, 0, 1, 4, 14]⟩,
    ⟨true, 17437937757178560512, [0, 0, 15]⟩,
    ⟨false, 216172782113783808, [0, 1, 1, 1, 14]⟩,
    ⟨true, 72057594037927936, [0, 1, 1, 1, 16]⟩,
    ⟨false, 1585267068834414592, [0, 1, 1, 4, 15]⟩,
    ⟨false, 1585267068834414592, [0, 1, 1, 5, 14]⟩,
    ⟨true, 17437937757178560512, [0, 1, 14]⟩,
    ⟨false, 3946640886643839912, [0, 37]⟩,
    ⟨true, 144115188075855872, [1, 1, 1, 1, 15]⟩,
    ⟨true, 72057594037927936, [1, 2, 21]⟩,
    ⟨false, 144115188075855872, [1, 2, 27]⟩,
    ⟨true, 144115188075855872, [1, 3, 20]⟩,
    ⟨false, 288230376151711744, [1, 3, 26]⟩,
    ⟨false, 1585267068834414592, [1, 6, 22]⟩,
    ⟨false, 1585267068834414592, [1, 7, 17]⟩,
    ⟨true, 3170534137668829184, [1, 7, 22]⟩,
    ⟨true, 3170534137668829184, [1, 10, 29]⟩,
    ⟨false, 144115188075855872, [1, 18]⟩]

/-- The integer polynomial `968 · 2 ^ 55 ·` component `1` of the part of the columns `l ≥ 1` and of
the swirl, at the scale `22` and the stored eigenvalue, as monomials. -/
def laterMonomials1 : List PairMonomial :=
  [⟨false, 144115188075855872, [0, 0, 1, 1, 23]⟩,
    ⟨true, 1585267068834414592, [0, 0, 1, 4, 22]⟩,
    ⟨true, 1585267068834414592, [0, 0, 1, 7, 14]⟩,
    ⟨true, 17437937757178560512, [0, 0, 23]⟩,
    ⟨false, 216172782113783808, [0, 1, 1, 1, 22]⟩,
    ⟨true, 72057594037927936, [0, 1, 1, 1, 24]⟩,
    ⟨false, 1585267068834414592, [0, 1, 1, 4, 23]⟩,
    ⟨false, 1585267068834414592, [0, 1, 1, 8, 14]⟩,
    ⟨true, 17437937757178560512, [0, 1, 22]⟩,
    ⟨false, 3946640886643839912, [0, 38]⟩,
    ⟨true, 144115188075855872, [1, 1, 1, 1, 23]⟩,
    ⟨false, 144115188075855872, [1, 2, 26]⟩,
    ⟨true, 72057594037927936, [1, 2, 28]⟩,
    ⟨true, 1585267068834414592, [1, 3, 10, 33]⟩,
    ⟨true, 1585267068834414592, [1, 3, 13, 29]⟩,
    ⟨true, 216172782113783808, [1, 3, 27]⟩,
    ⟨false, 1585267068834414592, [1, 4, 22]⟩,
    ⟨false, 1585267068834414592, [1, 7, 14]⟩,
    ⟨false, 1585267068834414592, [1, 7, 25]⟩,
    ⟨false, 1585267068834414592, [1, 9, 22]⟩,
    ⟨true, 144115188075855872, [1, 19]⟩]

/-- The integer polynomial `968 · 2 ^ 55 ·` component `2` of the part of the columns `l ≥ 1` and of
the swirl, at the scale `22` and the stored eigenvalue, as monomials. -/
def laterMonomials2 : List PairMonomial :=
  [⟨false, 144115188075855872, [0, 0, 1, 1, 30]⟩,
    ⟨true, 1585267068834414592, [0, 0, 1, 4, 29]⟩,
    ⟨true, 1585267068834414592, [0, 0, 1, 10, 14]⟩,
    ⟨true, 17437937757178560512, [0, 0, 30]⟩,
    ⟨false, 216172782113783808, [0, 1, 1, 1, 29]⟩,
    ⟨true, 72057594037927936, [0, 1, 1, 1, 31]⟩,
    ⟨false, 1585267068834414592, [0, 1, 1, 4, 30]⟩,
    ⟨false, 1585267068834414592, [0, 1, 1, 11, 14]⟩,
    ⟨true, 17437937757178560512, [0, 1, 29]⟩,
    ⟨false, 3946640886643839912, [0, 39]⟩,
    ⟨true, 144115188075855872, [1, 1, 1, 1, 30]⟩,
    ⟨false, 144115188075855872, [1, 2, 34]⟩,
    ⟨true, 72057594037927936, [1, 2, 36]⟩,
    ⟨false, 1585267068834414592, [1, 3, 7, 33]⟩,
    ⟨false, 1585267068834414592, [1, 3, 13, 22]⟩,
    ⟨true, 216172782113783808, [1, 3, 35]⟩,
    ⟨false, 1585267068834414592, [1, 4, 29]⟩,
    ⟨false, 1585267068834414592, [1, 7, 32]⟩,
    ⟨false, 1585267068834414592, [1, 10, 14]⟩,
    ⟨false, 1585267068834414592, [1, 12, 22]⟩]

/-- The integer polynomial `968 · 2 ^ 55 ·` component `0` of the velocity part of column 0, at the
scale `22` and the stored eigenvalue, as monomials. -/
def firstMonomials0 : List PairMonomial :=
  [⟨false, 144115188075855872, [0, 0, 1, 1, 3, 41]⟩,
    ⟨true, 3170534137668829184, [0, 0, 1, 3, 4, 40]⟩,
    ⟨true, 17437937757178560512, [0, 0, 3, 41]⟩,
    ⟨false, 216172782113783808, [0, 1, 1, 1, 3, 40]⟩,
    ⟨true, 72057594037927936, [0, 1, 1, 1, 3, 42]⟩,
    ⟨false, 1585267068834414592, [0, 1, 1, 3, 4, 41]⟩,
    ⟨false, 1585267068834414592, [0, 1, 1, 3, 5, 40]⟩,
    ⟨true, 17437937757178560512, [0, 1, 3, 40]⟩,
    ⟨false, 3946640886643839912, [0, 3, 48]⟩,
    ⟨true, 144115188075855872, [1, 1, 1, 1, 3, 41]⟩,
    ⟨false, 1585267068834414592, [1, 2, 6, 43]⟩,
    ⟨true, 1585267068834414592, [1, 2, 7, 40]⟩,
    ⟨true, 3170534137668829184, [1, 2, 7, 43]⟩,
    ⟨false, 288230376151711744, [1, 3, 46]⟩,
    ⟨false, 288230376151711744, [1, 3, 47]⟩]

/-- The integer polynomial `968 · 2 ^ 55 ·` component `1` of the velocity part of column 0, at the
scale `22` and the stored eigenvalue, as monomials. -/
def firstMonomials1 : List PairMonomial :=
  [⟨false, 144115188075855872, [0, 0, 1, 1, 2, 44]⟩,
    ⟨true, 1585267068834414592, [0, 0, 1, 2, 4, 43]⟩,
    ⟨true, 1585267068834414592, [0, 0, 1, 3, 7, 40]⟩,
    ⟨true, 17437937757178560512, [0, 0, 2, 44]⟩,
    ⟨false, 216172782113783808, [0, 1, 1, 1, 2, 43]⟩,
    ⟨true, 72057594037927936, [0, 1, 1, 1, 2, 45]⟩,
    ⟨false, 1585267068834414592, [0, 1, 1, 2, 4, 44]⟩,
    ⟨false, 1585267068834414592, [0, 1, 1, 3, 8, 40]⟩,
    ⟨true, 17437937757178560512, [0, 1, 2, 43]⟩,
    ⟨false, 3946640886643839912, [0, 2, 49]⟩,
    ⟨true, 144115188075855872, [1, 1, 1, 1, 2, 44]⟩,
    ⟨false, 1585267068834414592, [1, 2, 4, 43]⟩,
    ⟨false, 1585267068834414592, [1, 2, 9, 43]⟩,
    ⟨false, 144115188075855872, [1, 2, 46]⟩,
    ⟨false, 144115188075855872, [1, 2, 47]⟩,
    ⟨false, 1585267068834414592, [1, 3, 7, 40]⟩,
    ⟨false, 1585267068834414592, [1, 3, 7, 43]⟩]

/-- The integer polynomial `968 · 2 ^ 55 ·` component `2` of the velocity part of column 0, at the
scale `22` and the stored eigenvalue, as monomials. -/
def firstMonomials2 : List PairMonomial :=
  [⟨true, 1585267068834414592, [0, 0, 1, 3, 10, 40]⟩,
    ⟨false, 1585267068834414592, [0, 1, 1, 3, 11, 40]⟩,
    ⟨false, 1585267068834414592, [1, 2, 3, 13, 43]⟩,
    ⟨false, 1585267068834414592, [1, 2, 12, 43]⟩,
    ⟨false, 1585267068834414592, [1, 3, 10, 40]⟩]

/-- The integer polynomial `968 · 2 ^ 55 ·` component `0` of the pressure part, at the scale `22`
and the stored eigenvalue, as monomials. -/
def pressureMonomials0 : List PairMonomial :=
  [⟨false, 1585267068834414592, [0, 0, 50]⟩,
    ⟨true, 1585267068834414592, [0, 1, 51]⟩]

/-- The integer polynomial `968 · 2 ^ 55 ·` component `1` of the pressure part, at the scale `22`
and the stored eigenvalue, as monomials. -/
def pressureMonomials1 : List PairMonomial :=
  [⟨true, 1585267068834414592, [52]⟩]

/-- Straight-line pair code for `968 · 2 ^ 55 · 2 ^ 674` times component `0` of the part of the
columns `l ≥ 1` and of the swirl, with the variables on the scales `2 ^ eigenScale v`: the variables
that are constant along a row are read from `c`, the others from `x`. -/
def laterPair0 (c x : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let b0_0 : ℕ × ℕ := (144115188075855872 * 2 ^ 182, 0)
  let b0_0m0 := pairMul b0_0 (c 0)
  let b0_0m0m1 := pairMul b0_0m0 (c 0)
  let b0_0m0m1m2 := pairMul b0_0m0m1 (c 1)
  let b0_0m0m1m2m3 := pairMul b0_0m0m1m2 (c 1)
  let b0_1 : ℕ × ℕ := (0, 17437937757178560512 * 2 ^ 306)
  let b0_1m0 := pairMul b0_1 (c 0)
  let b0_1m0m1 := pairMul b0_1m0 (c 0)
  let b0_2 : ℕ × ℕ := (0, 144115188075855872 * 2 ^ 182)
  let b0_2m0 := pairMul b0_2 (c 1)
  let b0_2m0m1 := pairMul b0_2m0 (c 1)
  let b0_2m0m1m2 := pairMul b0_2m0m1 (c 1)
  let b0_2m0m1m2m3 := pairMul b0_2m0m1m2 (c 1)
  let b0s0 := pairAdd b0_0m0m1m2m3 b0_1m0m1
  let b0s1 := pairAdd b0s0 b0_2m0m1m2m3
  let t0 := pairMul b0s1 (x 15)
  let b1_0 : ℕ × ℕ := (0, 3170534137668829184 * 2 ^ 0)
  let b1_0m0 := pairMul b1_0 (c 0)
  let b1_0m0m1 := pairMul b1_0m0 (c 0)
  let b1_0m0m1m2 := pairMul b1_0m0m1 (c 1)
  let t1m0 := pairMul b1_0m0m1m2 (x 4)
  let t1 := pairMul t1m0 (x 14)
  let b2_0 : ℕ × ℕ := (216172782113783808 * 2 ^ 182, 0)
  let b2_0m0 := pairMul b2_0 (c 0)
  let b2_0m0m1 := pairMul b2_0m0 (c 1)
  let b2_0m0m1m2 := pairMul b2_0m0m1 (c 1)
  let b2_0m0m1m2m3 := pairMul b2_0m0m1m2 (c 1)
  let b2_1 : ℕ × ℕ := (0, 17437937757178560512 * 2 ^ 306)
  let b2_1m0 := pairMul b2_1 (c 0)
  let b2_1m0m1 := pairMul b2_1m0 (c 1)
  let b2s0 := pairAdd b2_0m0m1m2m3 b2_1m0m1
  let t2 := pairMul b2s0 (x 14)
  let b3_0 : ℕ × ℕ := (0, 72057594037927936 * 2 ^ 182)
  let b3_0m0 := pairMul b3_0 (c 0)
  let b3_0m0m1 := pairMul b3_0m0 (c 1)
  let b3_0m0m1m2 := pairMul b3_0m0m1 (c 1)
  let b3_0m0m1m2m3 := pairMul b3_0m0m1m2 (c 1)
  let t3 := pairMul b3_0m0m1m2m3 (x 16)
  let b4_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 0, 0)
  let b4_0m0 := pairMul b4_0 (c 0)
  let b4_0m0m1 := pairMul b4_0m0 (c 1)
  let b4_0m0m1m2 := pairMul b4_0m0m1 (c 1)
  let t4m0 := pairMul b4_0m0m1m2 (x 4)
  let t4 := pairMul t4m0 (x 15)
  let b5_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 0, 0)
  let b5_0m0 := pairMul b5_0 (c 0)
  let b5_0m0m1 := pairMul b5_0m0 (c 1)
  let b5_0m0m1m2 := pairMul b5_0m0m1 (c 1)
  let t5m0 := pairMul b5_0m0m1m2 (x 5)
  let t5 := pairMul t5m0 (x 14)
  let b6_0 : ℕ × ℕ := (3946640886643839912 * 2 ^ 368, 0)
  let b6_0m0 := pairMul b6_0 (c 0)
  let t6 := pairMul b6_0m0 (x 37)
  let b7_0 : ℕ × ℕ := (0, 72057594037927936 * 2 ^ 306)
  let b7_0m0 := pairMul b7_0 (c 1)
  let t7m0 := pairMul b7_0m0 (x 2)
  let t7 := pairMul t7m0 (x 21)
  let b8_0 : ℕ × ℕ := (144115188075855872 * 2 ^ 306, 0)
  let b8_0m0 := pairMul b8_0 (c 1)
  let t8m0 := pairMul b8_0m0 (x 2)
  let t8 := pairMul t8m0 (x 27)
  let b9_0 : ℕ × ℕ := (0, 144115188075855872 * 2 ^ 306)
  let b9_0m0 := pairMul b9_0 (c 1)
  let t9m0 := pairMul b9_0m0 (x 3)
  let t9 := pairMul t9m0 (x 20)
  let b10_0 : ℕ × ℕ := (288230376151711744 * 2 ^ 306, 0)
  let b10_0m0 := pairMul b10_0 (c 1)
  let t10m0 := pairMul b10_0m0 (x 3)
  let t10 := pairMul t10m0 (x 26)
  let b11_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b11_0m0 := pairMul b11_0 (c 1)
  let t11m0 := pairMul b11_0m0 (x 6)
  let t11 := pairMul t11m0 (x 22)
  let b12_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b12_0m0 := pairMul b12_0 (c 1)
  let t12m0 := pairMul b12_0m0 (x 7)
  let t12 := pairMul t12m0 (x 17)
  let b13_0 : ℕ × ℕ := (0, 3170534137668829184 * 2 ^ 124)
  let b13_0m0 := pairMul b13_0 (c 1)
  let t13m0 := pairMul b13_0m0 (x 7)
  let t13 := pairMul t13m0 (x 22)
  let b14_0 : ℕ × ℕ := (0, 3170534137668829184 * 2 ^ 124)
  let b14_0m0 := pairMul b14_0 (c 1)
  let t14m0 := pairMul b14_0m0 (x 10)
  let t14 := pairMul t14m0 (x 29)
  let b15_0 : ℕ × ℕ := (144115188075855872 * 2 ^ 368, 0)
  let b15_0m0 := pairMul b15_0 (c 1)
  let t15 := pairMul b15_0m0 (x 18)
  let s0 := pairAdd t0 t1
  let s1 := pairAdd s0 t2
  let s2 := pairAdd s1 t3
  let s3 := pairAdd s2 t4
  let s4 := pairAdd s3 t5
  let s5 := pairAdd s4 t6
  let s6 := pairAdd s5 t7
  let s7 := pairAdd s6 t8
  let s8 := pairAdd s7 t9
  let s9 := pairAdd s8 t10
  let s10 := pairAdd s9 t11
  let s11 := pairAdd s10 t12
  let s12 := pairAdd s11 t13
  let s13 := pairAdd s12 t14
  let s14 := pairAdd s13 t15
  s14

/-- Straight-line pair code for `968 · 2 ^ 55 · 2 ^ 674` times component `1` of the part of the
columns `l ≥ 1` and of the swirl, with the variables on the scales `2 ^ eigenScale v`: the variables
that are constant along a row are read from `c`, the others from `x`. -/
def laterPair1 (c x : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let b0_0 : ℕ × ℕ := (144115188075855872 * 2 ^ 182, 0)
  let b0_0m0 := pairMul b0_0 (c 0)
  let b0_0m0m1 := pairMul b0_0m0 (c 0)
  let b0_0m0m1m2 := pairMul b0_0m0m1 (c 1)
  let b0_0m0m1m2m3 := pairMul b0_0m0m1m2 (c 1)
  let b0_1 : ℕ × ℕ := (0, 17437937757178560512 * 2 ^ 306)
  let b0_1m0 := pairMul b0_1 (c 0)
  let b0_1m0m1 := pairMul b0_1m0 (c 0)
  let b0_2 : ℕ × ℕ := (0, 144115188075855872 * 2 ^ 182)
  let b0_2m0 := pairMul b0_2 (c 1)
  let b0_2m0m1 := pairMul b0_2m0 (c 1)
  let b0_2m0m1m2 := pairMul b0_2m0m1 (c 1)
  let b0_2m0m1m2m3 := pairMul b0_2m0m1m2 (c 1)
  let b0s0 := pairAdd b0_0m0m1m2m3 b0_1m0m1
  let b0s1 := pairAdd b0s0 b0_2m0m1m2m3
  let t0 := pairMul b0s1 (x 23)
  let b1_0 : ℕ × ℕ := (0, 1585267068834414592 * 2 ^ 0)
  let b1_0m0 := pairMul b1_0 (c 0)
  let b1_0m0m1 := pairMul b1_0m0 (c 0)
  let b1_0m0m1m2 := pairMul b1_0m0m1 (c 1)
  let b1_1 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b1_1m0 := pairMul b1_1 (c 1)
  let b1s0 := pairAdd b1_0m0m1m2 b1_1m0
  let t1m0 := pairMul b1s0 (x 4)
  let t1 := pairMul t1m0 (x 22)
  let b2_0 : ℕ × ℕ := (0, 1585267068834414592 * 2 ^ 0)
  let b2_0m0 := pairMul b2_0 (c 0)
  let b2_0m0m1 := pairMul b2_0m0 (c 0)
  let b2_0m0m1m2 := pairMul b2_0m0m1 (c 1)
  let b2_1 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b2_1m0 := pairMul b2_1 (c 1)
  let b2s0 := pairAdd b2_0m0m1m2 b2_1m0
  let t2m0 := pairMul b2s0 (x 7)
  let t2 := pairMul t2m0 (x 14)
  let b3_0 : ℕ × ℕ := (216172782113783808 * 2 ^ 182, 0)
  let b3_0m0 := pairMul b3_0 (c 0)
  let b3_0m0m1 := pairMul b3_0m0 (c 1)
  let b3_0m0m1m2 := pairMul b3_0m0m1 (c 1)
  let b3_0m0m1m2m3 := pairMul b3_0m0m1m2 (c 1)
  let b3_1 : ℕ × ℕ := (0, 17437937757178560512 * 2 ^ 306)
  let b3_1m0 := pairMul b3_1 (c 0)
  let b3_1m0m1 := pairMul b3_1m0 (c 1)
  let b3s0 := pairAdd b3_0m0m1m2m3 b3_1m0m1
  let t3 := pairMul b3s0 (x 22)
  let b4_0 : ℕ × ℕ := (0, 72057594037927936 * 2 ^ 182)
  let b4_0m0 := pairMul b4_0 (c 0)
  let b4_0m0m1 := pairMul b4_0m0 (c 1)
  let b4_0m0m1m2 := pairMul b4_0m0m1 (c 1)
  let b4_0m0m1m2m3 := pairMul b4_0m0m1m2 (c 1)
  let t4 := pairMul b4_0m0m1m2m3 (x 24)
  let b5_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 0, 0)
  let b5_0m0 := pairMul b5_0 (c 0)
  let b5_0m0m1 := pairMul b5_0m0 (c 1)
  let b5_0m0m1m2 := pairMul b5_0m0m1 (c 1)
  let t5m0 := pairMul b5_0m0m1m2 (x 4)
  let t5 := pairMul t5m0 (x 23)
  let b6_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 0, 0)
  let b6_0m0 := pairMul b6_0 (c 0)
  let b6_0m0m1 := pairMul b6_0m0 (c 1)
  let b6_0m0m1m2 := pairMul b6_0m0m1 (c 1)
  let t6m0 := pairMul b6_0m0m1m2 (x 8)
  let t6 := pairMul t6m0 (x 14)
  let b7_0 : ℕ × ℕ := (3946640886643839912 * 2 ^ 368, 0)
  let b7_0m0 := pairMul b7_0 (c 0)
  let t7 := pairMul b7_0m0 (x 38)
  let b8_0 : ℕ × ℕ := (144115188075855872 * 2 ^ 306, 0)
  let b8_0m0 := pairMul b8_0 (c 1)
  let t8m0 := pairMul b8_0m0 (x 2)
  let t8 := pairMul t8m0 (x 26)
  let b9_0 : ℕ × ℕ := (0, 72057594037927936 * 2 ^ 306)
  let b9_0m0 := pairMul b9_0 (c 1)
  let t9m0 := pairMul b9_0m0 (x 2)
  let t9 := pairMul t9m0 (x 28)
  let b10_0 : ℕ × ℕ := (0, 1585267068834414592 * 2 ^ 62)
  let b10_0m0 := pairMul b10_0 (c 1)
  let t10m0 := pairMul b10_0m0 (x 3)
  let t10m1 := pairMul t10m0 (x 10)
  let t10 := pairMul t10m1 (x 33)
  let b11_0 : ℕ × ℕ := (0, 1585267068834414592 * 2 ^ 62)
  let b11_0m0 := pairMul b11_0 (c 1)
  let t11m0 := pairMul b11_0m0 (x 3)
  let t11m1 := pairMul t11m0 (x 13)
  let t11 := pairMul t11m1 (x 29)
  let b12_0 : ℕ × ℕ := (0, 216172782113783808 * 2 ^ 306)
  let b12_0m0 := pairMul b12_0 (c 1)
  let t12m0 := pairMul b12_0m0 (x 3)
  let t12 := pairMul t12m0 (x 27)
  let b13_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b13_0m0 := pairMul b13_0 (c 1)
  let t13m0 := pairMul b13_0m0 (x 7)
  let t13 := pairMul t13m0 (x 25)
  let b14_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b14_0m0 := pairMul b14_0 (c 1)
  let t14m0 := pairMul b14_0m0 (x 9)
  let t14 := pairMul t14m0 (x 22)
  let b15_0 : ℕ × ℕ := (0, 144115188075855872 * 2 ^ 368)
  let b15_0m0 := pairMul b15_0 (c 1)
  let t15 := pairMul b15_0m0 (x 19)
  let s0 := pairAdd t0 t1
  let s1 := pairAdd s0 t2
  let s2 := pairAdd s1 t3
  let s3 := pairAdd s2 t4
  let s4 := pairAdd s3 t5
  let s5 := pairAdd s4 t6
  let s6 := pairAdd s5 t7
  let s7 := pairAdd s6 t8
  let s8 := pairAdd s7 t9
  let s9 := pairAdd s8 t10
  let s10 := pairAdd s9 t11
  let s11 := pairAdd s10 t12
  let s12 := pairAdd s11 t13
  let s13 := pairAdd s12 t14
  let s14 := pairAdd s13 t15
  s14

/-- Straight-line pair code for `968 · 2 ^ 55 · 2 ^ 674` times component `2` of the part of the
columns `l ≥ 1` and of the swirl, with the variables on the scales `2 ^ eigenScale v`: the variables
that are constant along a row are read from `c`, the others from `x`. -/
def laterPair2 (c x : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let b0_0 : ℕ × ℕ := (144115188075855872 * 2 ^ 182, 0)
  let b0_0m0 := pairMul b0_0 (c 0)
  let b0_0m0m1 := pairMul b0_0m0 (c 0)
  let b0_0m0m1m2 := pairMul b0_0m0m1 (c 1)
  let b0_0m0m1m2m3 := pairMul b0_0m0m1m2 (c 1)
  let b0_1 : ℕ × ℕ := (0, 17437937757178560512 * 2 ^ 306)
  let b0_1m0 := pairMul b0_1 (c 0)
  let b0_1m0m1 := pairMul b0_1m0 (c 0)
  let b0_2 : ℕ × ℕ := (0, 144115188075855872 * 2 ^ 182)
  let b0_2m0 := pairMul b0_2 (c 1)
  let b0_2m0m1 := pairMul b0_2m0 (c 1)
  let b0_2m0m1m2 := pairMul b0_2m0m1 (c 1)
  let b0_2m0m1m2m3 := pairMul b0_2m0m1m2 (c 1)
  let b0s0 := pairAdd b0_0m0m1m2m3 b0_1m0m1
  let b0s1 := pairAdd b0s0 b0_2m0m1m2m3
  let t0 := pairMul b0s1 (x 30)
  let b1_0 : ℕ × ℕ := (0, 1585267068834414592 * 2 ^ 0)
  let b1_0m0 := pairMul b1_0 (c 0)
  let b1_0m0m1 := pairMul b1_0m0 (c 0)
  let b1_0m0m1m2 := pairMul b1_0m0m1 (c 1)
  let b1_1 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b1_1m0 := pairMul b1_1 (c 1)
  let b1s0 := pairAdd b1_0m0m1m2 b1_1m0
  let t1m0 := pairMul b1s0 (x 4)
  let t1 := pairMul t1m0 (x 29)
  let b2_0 : ℕ × ℕ := (0, 1585267068834414592 * 2 ^ 0)
  let b2_0m0 := pairMul b2_0 (c 0)
  let b2_0m0m1 := pairMul b2_0m0 (c 0)
  let b2_0m0m1m2 := pairMul b2_0m0m1 (c 1)
  let b2_1 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b2_1m0 := pairMul b2_1 (c 1)
  let b2s0 := pairAdd b2_0m0m1m2 b2_1m0
  let t2m0 := pairMul b2s0 (x 10)
  let t2 := pairMul t2m0 (x 14)
  let b3_0 : ℕ × ℕ := (216172782113783808 * 2 ^ 182, 0)
  let b3_0m0 := pairMul b3_0 (c 0)
  let b3_0m0m1 := pairMul b3_0m0 (c 1)
  let b3_0m0m1m2 := pairMul b3_0m0m1 (c 1)
  let b3_0m0m1m2m3 := pairMul b3_0m0m1m2 (c 1)
  let b3_1 : ℕ × ℕ := (0, 17437937757178560512 * 2 ^ 306)
  let b3_1m0 := pairMul b3_1 (c 0)
  let b3_1m0m1 := pairMul b3_1m0 (c 1)
  let b3s0 := pairAdd b3_0m0m1m2m3 b3_1m0m1
  let t3 := pairMul b3s0 (x 29)
  let b4_0 : ℕ × ℕ := (0, 72057594037927936 * 2 ^ 182)
  let b4_0m0 := pairMul b4_0 (c 0)
  let b4_0m0m1 := pairMul b4_0m0 (c 1)
  let b4_0m0m1m2 := pairMul b4_0m0m1 (c 1)
  let b4_0m0m1m2m3 := pairMul b4_0m0m1m2 (c 1)
  let t4 := pairMul b4_0m0m1m2m3 (x 31)
  let b5_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 0, 0)
  let b5_0m0 := pairMul b5_0 (c 0)
  let b5_0m0m1 := pairMul b5_0m0 (c 1)
  let b5_0m0m1m2 := pairMul b5_0m0m1 (c 1)
  let t5m0 := pairMul b5_0m0m1m2 (x 4)
  let t5 := pairMul t5m0 (x 30)
  let b6_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 0, 0)
  let b6_0m0 := pairMul b6_0 (c 0)
  let b6_0m0m1 := pairMul b6_0m0 (c 1)
  let b6_0m0m1m2 := pairMul b6_0m0m1 (c 1)
  let t6m0 := pairMul b6_0m0m1m2 (x 11)
  let t6 := pairMul t6m0 (x 14)
  let b7_0 : ℕ × ℕ := (3946640886643839912 * 2 ^ 368, 0)
  let b7_0m0 := pairMul b7_0 (c 0)
  let t7 := pairMul b7_0m0 (x 39)
  let b8_0 : ℕ × ℕ := (144115188075855872 * 2 ^ 306, 0)
  let b8_0m0 := pairMul b8_0 (c 1)
  let t8m0 := pairMul b8_0m0 (x 2)
  let t8 := pairMul t8m0 (x 34)
  let b9_0 : ℕ × ℕ := (0, 72057594037927936 * 2 ^ 306)
  let b9_0m0 := pairMul b9_0 (c 1)
  let t9m0 := pairMul b9_0m0 (x 2)
  let t9 := pairMul t9m0 (x 36)
  let b10_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 62, 0)
  let b10_0m0 := pairMul b10_0 (c 1)
  let t10m0 := pairMul b10_0m0 (x 3)
  let t10m1 := pairMul t10m0 (x 7)
  let t10 := pairMul t10m1 (x 33)
  let b11_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 62, 0)
  let b11_0m0 := pairMul b11_0 (c 1)
  let t11m0 := pairMul b11_0m0 (x 3)
  let t11m1 := pairMul t11m0 (x 13)
  let t11 := pairMul t11m1 (x 22)
  let b12_0 : ℕ × ℕ := (0, 216172782113783808 * 2 ^ 306)
  let b12_0m0 := pairMul b12_0 (c 1)
  let t12m0 := pairMul b12_0m0 (x 3)
  let t12 := pairMul t12m0 (x 35)
  let b13_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b13_0m0 := pairMul b13_0 (c 1)
  let t13m0 := pairMul b13_0m0 (x 7)
  let t13 := pairMul t13m0 (x 32)
  let b14_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b14_0m0 := pairMul b14_0 (c 1)
  let t14m0 := pairMul b14_0m0 (x 12)
  let t14 := pairMul t14m0 (x 22)
  let s0 := pairAdd t0 t1
  let s1 := pairAdd s0 t2
  let s2 := pairAdd s1 t3
  let s3 := pairAdd s2 t4
  let s4 := pairAdd s3 t5
  let s5 := pairAdd s4 t6
  let s6 := pairAdd s5 t7
  let s7 := pairAdd s6 t8
  let s8 := pairAdd s7 t9
  let s9 := pairAdd s8 t10
  let s10 := pairAdd s9 t11
  let s11 := pairAdd s10 t12
  let s12 := pairAdd s11 t13
  let s13 := pairAdd s12 t14
  s13

/-- Straight-line pair code for `968 · 2 ^ 55 · 2 ^ 674` times component `0` of the velocity part of
column 0, with the variables on the scales `2 ^ eigenScale v`: the variables that are constant along
a row are read from `c`, the others from `x`. -/
def firstPair0 (c x : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let b0_0 : ℕ × ℕ := (144115188075855872 * 2 ^ 182, 0)
  let b0_0m0 := pairMul b0_0 (c 0)
  let b0_0m0m1 := pairMul b0_0m0 (c 0)
  let b0_0m0m1m2 := pairMul b0_0m0m1 (c 1)
  let b0_0m0m1m2m3 := pairMul b0_0m0m1m2 (c 1)
  let b0_0m0m1m2m3m4 := pairMul b0_0m0m1m2m3 (c 41)
  let b0_1 : ℕ × ℕ := (0, 17437937757178560512 * 2 ^ 306)
  let b0_1m0 := pairMul b0_1 (c 0)
  let b0_1m0m1 := pairMul b0_1m0 (c 0)
  let b0_1m0m1m2 := pairMul b0_1m0m1 (c 41)
  let b0_2 : ℕ × ℕ := (216172782113783808 * 2 ^ 182, 0)
  let b0_2m0 := pairMul b0_2 (c 0)
  let b0_2m0m1 := pairMul b0_2m0 (c 1)
  let b0_2m0m1m2 := pairMul b0_2m0m1 (c 1)
  let b0_2m0m1m2m3 := pairMul b0_2m0m1m2 (c 1)
  let b0_2m0m1m2m3m4 := pairMul b0_2m0m1m2m3 (c 40)
  let b0_3 : ℕ × ℕ := (0, 72057594037927936 * 2 ^ 182)
  let b0_3m0 := pairMul b0_3 (c 0)
  let b0_3m0m1 := pairMul b0_3m0 (c 1)
  let b0_3m0m1m2 := pairMul b0_3m0m1 (c 1)
  let b0_3m0m1m2m3 := pairMul b0_3m0m1m2 (c 1)
  let b0_3m0m1m2m3m4 := pairMul b0_3m0m1m2m3 (c 42)
  let b0_4 : ℕ × ℕ := (0, 17437937757178560512 * 2 ^ 306)
  let b0_4m0 := pairMul b0_4 (c 0)
  let b0_4m0m1 := pairMul b0_4m0 (c 1)
  let b0_4m0m1m2 := pairMul b0_4m0m1 (c 40)
  let b0_5 : ℕ × ℕ := (3946640886643839912 * 2 ^ 368, 0)
  let b0_5m0 := pairMul b0_5 (c 0)
  let b0_5m0m1 := pairMul b0_5m0 (c 48)
  let b0_6 : ℕ × ℕ := (0, 144115188075855872 * 2 ^ 182)
  let b0_6m0 := pairMul b0_6 (c 1)
  let b0_6m0m1 := pairMul b0_6m0 (c 1)
  let b0_6m0m1m2 := pairMul b0_6m0m1 (c 1)
  let b0_6m0m1m2m3 := pairMul b0_6m0m1m2 (c 1)
  let b0_6m0m1m2m3m4 := pairMul b0_6m0m1m2m3 (c 41)
  let b0_7 : ℕ × ℕ := (288230376151711744 * 2 ^ 368, 0)
  let b0_7m0 := pairMul b0_7 (c 1)
  let b0_7m0m1 := pairMul b0_7m0 (c 46)
  let b0_8 : ℕ × ℕ := (288230376151711744 * 2 ^ 368, 0)
  let b0_8m0 := pairMul b0_8 (c 1)
  let b0_8m0m1 := pairMul b0_8m0 (c 47)
  let b0s0 := pairAdd b0_0m0m1m2m3m4 b0_1m0m1m2
  let b0s1 := pairAdd b0s0 b0_2m0m1m2m3m4
  let b0s2 := pairAdd b0s1 b0_3m0m1m2m3m4
  let b0s3 := pairAdd b0s2 b0_4m0m1m2
  let b0s4 := pairAdd b0s3 b0_5m0m1
  let b0s5 := pairAdd b0s4 b0_6m0m1m2m3m4
  let b0s6 := pairAdd b0s5 b0_7m0m1
  let b0s7 := pairAdd b0s6 b0_8m0m1
  let t0 := pairMul b0s7 (x 3)
  let b1_0 : ℕ × ℕ := (0, 3170534137668829184 * 2 ^ 0)
  let b1_0m0 := pairMul b1_0 (c 0)
  let b1_0m0m1 := pairMul b1_0m0 (c 0)
  let b1_0m0m1m2 := pairMul b1_0m0m1 (c 1)
  let b1_0m0m1m2m3 := pairMul b1_0m0m1m2 (c 40)
  let b1_1 : ℕ × ℕ := (1585267068834414592 * 2 ^ 0, 0)
  let b1_1m0 := pairMul b1_1 (c 0)
  let b1_1m0m1 := pairMul b1_1m0 (c 1)
  let b1_1m0m1m2 := pairMul b1_1m0m1 (c 1)
  let b1_1m0m1m2m3 := pairMul b1_1m0m1m2 (c 41)
  let b1s0 := pairAdd b1_0m0m1m2m3 b1_1m0m1m2m3
  let t1m0 := pairMul b1s0 (x 3)
  let t1 := pairMul t1m0 (x 4)
  let b2_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 0, 0)
  let b2_0m0 := pairMul b2_0 (c 0)
  let b2_0m0m1 := pairMul b2_0m0 (c 1)
  let b2_0m0m1m2 := pairMul b2_0m0m1 (c 1)
  let b2_0m0m1m2m3 := pairMul b2_0m0m1m2 (c 40)
  let t2m0 := pairMul b2_0m0m1m2m3 (x 3)
  let t2 := pairMul t2m0 (x 5)
  let b3_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b3_0m0 := pairMul b3_0 (c 1)
  let b3_0m0m1 := pairMul b3_0m0 (c 43)
  let t3m0 := pairMul b3_0m0m1 (x 2)
  let t3 := pairMul t3m0 (x 6)
  let b4_0 : ℕ × ℕ := (0, 1585267068834414592 * 2 ^ 124)
  let b4_0m0 := pairMul b4_0 (c 1)
  let b4_0m0m1 := pairMul b4_0m0 (c 40)
  let b4_1 : ℕ × ℕ := (0, 3170534137668829184 * 2 ^ 124)
  let b4_1m0 := pairMul b4_1 (c 1)
  let b4_1m0m1 := pairMul b4_1m0 (c 43)
  let b4s0 := pairAdd b4_0m0m1 b4_1m0m1
  let t4m0 := pairMul b4s0 (x 2)
  let t4 := pairMul t4m0 (x 7)
  let s0 := pairAdd t0 t1
  let s1 := pairAdd s0 t2
  let s2 := pairAdd s1 t3
  let s3 := pairAdd s2 t4
  s3

/-- Straight-line pair code for `968 · 2 ^ 55 · 2 ^ 674` times component `1` of the velocity part of
column 0, with the variables on the scales `2 ^ eigenScale v`: the variables that are constant along
a row are read from `c`, the others from `x`. -/
def firstPair1 (c x : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let b0_0 : ℕ × ℕ := (144115188075855872 * 2 ^ 182, 0)
  let b0_0m0 := pairMul b0_0 (c 0)
  let b0_0m0m1 := pairMul b0_0m0 (c 0)
  let b0_0m0m1m2 := pairMul b0_0m0m1 (c 1)
  let b0_0m0m1m2m3 := pairMul b0_0m0m1m2 (c 1)
  let b0_0m0m1m2m3m4 := pairMul b0_0m0m1m2m3 (c 44)
  let b0_1 : ℕ × ℕ := (0, 17437937757178560512 * 2 ^ 306)
  let b0_1m0 := pairMul b0_1 (c 0)
  let b0_1m0m1 := pairMul b0_1m0 (c 0)
  let b0_1m0m1m2 := pairMul b0_1m0m1 (c 44)
  let b0_2 : ℕ × ℕ := (216172782113783808 * 2 ^ 182, 0)
  let b0_2m0 := pairMul b0_2 (c 0)
  let b0_2m0m1 := pairMul b0_2m0 (c 1)
  let b0_2m0m1m2 := pairMul b0_2m0m1 (c 1)
  let b0_2m0m1m2m3 := pairMul b0_2m0m1m2 (c 1)
  let b0_2m0m1m2m3m4 := pairMul b0_2m0m1m2m3 (c 43)
  let b0_3 : ℕ × ℕ := (0, 72057594037927936 * 2 ^ 182)
  let b0_3m0 := pairMul b0_3 (c 0)
  let b0_3m0m1 := pairMul b0_3m0 (c 1)
  let b0_3m0m1m2 := pairMul b0_3m0m1 (c 1)
  let b0_3m0m1m2m3 := pairMul b0_3m0m1m2 (c 1)
  let b0_3m0m1m2m3m4 := pairMul b0_3m0m1m2m3 (c 45)
  let b0_4 : ℕ × ℕ := (0, 17437937757178560512 * 2 ^ 306)
  let b0_4m0 := pairMul b0_4 (c 0)
  let b0_4m0m1 := pairMul b0_4m0 (c 1)
  let b0_4m0m1m2 := pairMul b0_4m0m1 (c 43)
  let b0_5 : ℕ × ℕ := (3946640886643839912 * 2 ^ 368, 0)
  let b0_5m0 := pairMul b0_5 (c 0)
  let b0_5m0m1 := pairMul b0_5m0 (c 49)
  let b0_6 : ℕ × ℕ := (0, 144115188075855872 * 2 ^ 182)
  let b0_6m0 := pairMul b0_6 (c 1)
  let b0_6m0m1 := pairMul b0_6m0 (c 1)
  let b0_6m0m1m2 := pairMul b0_6m0m1 (c 1)
  let b0_6m0m1m2m3 := pairMul b0_6m0m1m2 (c 1)
  let b0_6m0m1m2m3m4 := pairMul b0_6m0m1m2m3 (c 44)
  let b0_7 : ℕ × ℕ := (144115188075855872 * 2 ^ 368, 0)
  let b0_7m0 := pairMul b0_7 (c 1)
  let b0_7m0m1 := pairMul b0_7m0 (c 46)
  let b0_8 : ℕ × ℕ := (144115188075855872 * 2 ^ 368, 0)
  let b0_8m0 := pairMul b0_8 (c 1)
  let b0_8m0m1 := pairMul b0_8m0 (c 47)
  let b0s0 := pairAdd b0_0m0m1m2m3m4 b0_1m0m1m2
  let b0s1 := pairAdd b0s0 b0_2m0m1m2m3m4
  let b0s2 := pairAdd b0s1 b0_3m0m1m2m3m4
  let b0s3 := pairAdd b0s2 b0_4m0m1m2
  let b0s4 := pairAdd b0s3 b0_5m0m1
  let b0s5 := pairAdd b0s4 b0_6m0m1m2m3m4
  let b0s6 := pairAdd b0s5 b0_7m0m1
  let b0s7 := pairAdd b0s6 b0_8m0m1
  let t0 := pairMul b0s7 (x 2)
  let b1_0 : ℕ × ℕ := (0, 1585267068834414592 * 2 ^ 0)
  let b1_0m0 := pairMul b1_0 (c 0)
  let b1_0m0m1 := pairMul b1_0m0 (c 0)
  let b1_0m0m1m2 := pairMul b1_0m0m1 (c 1)
  let b1_0m0m1m2m3 := pairMul b1_0m0m1m2 (c 43)
  let b1_1 : ℕ × ℕ := (1585267068834414592 * 2 ^ 0, 0)
  let b1_1m0 := pairMul b1_1 (c 0)
  let b1_1m0m1 := pairMul b1_1m0 (c 1)
  let b1_1m0m1m2 := pairMul b1_1m0m1 (c 1)
  let b1_1m0m1m2m3 := pairMul b1_1m0m1m2 (c 44)
  let b1_2 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b1_2m0 := pairMul b1_2 (c 1)
  let b1_2m0m1 := pairMul b1_2m0 (c 43)
  let b1s0 := pairAdd b1_0m0m1m2m3 b1_1m0m1m2m3
  let b1s1 := pairAdd b1s0 b1_2m0m1
  let t1m0 := pairMul b1s1 (x 2)
  let t1 := pairMul t1m0 (x 4)
  let b2_0 : ℕ × ℕ := (0, 1585267068834414592 * 2 ^ 0)
  let b2_0m0 := pairMul b2_0 (c 0)
  let b2_0m0m1 := pairMul b2_0m0 (c 0)
  let b2_0m0m1m2 := pairMul b2_0m0m1 (c 1)
  let b2_0m0m1m2m3 := pairMul b2_0m0m1m2 (c 40)
  let b2_1 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b2_1m0 := pairMul b2_1 (c 1)
  let b2_1m0m1 := pairMul b2_1m0 (c 40)
  let b2_2 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b2_2m0 := pairMul b2_2 (c 1)
  let b2_2m0m1 := pairMul b2_2m0 (c 43)
  let b2s0 := pairAdd b2_0m0m1m2m3 b2_1m0m1
  let b2s1 := pairAdd b2s0 b2_2m0m1
  let t2m0 := pairMul b2s1 (x 3)
  let t2 := pairMul t2m0 (x 7)
  let b3_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 0, 0)
  let b3_0m0 := pairMul b3_0 (c 0)
  let b3_0m0m1 := pairMul b3_0m0 (c 1)
  let b3_0m0m1m2 := pairMul b3_0m0m1 (c 1)
  let b3_0m0m1m2m3 := pairMul b3_0m0m1m2 (c 40)
  let t3m0 := pairMul b3_0m0m1m2m3 (x 3)
  let t3 := pairMul t3m0 (x 8)
  let b4_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b4_0m0 := pairMul b4_0 (c 1)
  let b4_0m0m1 := pairMul b4_0m0 (c 43)
  let t4m0 := pairMul b4_0m0m1 (x 2)
  let t4 := pairMul t4m0 (x 9)
  let s0 := pairAdd t0 t1
  let s1 := pairAdd s0 t2
  let s2 := pairAdd s1 t3
  let s3 := pairAdd s2 t4
  s3

/-- Straight-line pair code for `968 · 2 ^ 55 · 2 ^ 674` times component `2` of the velocity part of
column 0, with the variables on the scales `2 ^ eigenScale v`: the variables that are constant along
a row are read from `c`, the others from `x`. -/
def firstPair2 (c x : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let b0_0 : ℕ × ℕ := (0, 1585267068834414592 * 2 ^ 0)
  let b0_0m0 := pairMul b0_0 (c 0)
  let b0_0m0m1 := pairMul b0_0m0 (c 0)
  let b0_0m0m1m2 := pairMul b0_0m0m1 (c 1)
  let b0_0m0m1m2m3 := pairMul b0_0m0m1m2 (c 40)
  let b0_1 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b0_1m0 := pairMul b0_1 (c 1)
  let b0_1m0m1 := pairMul b0_1m0 (c 40)
  let b0s0 := pairAdd b0_0m0m1m2m3 b0_1m0m1
  let t0m0 := pairMul b0s0 (x 3)
  let t0 := pairMul t0m0 (x 10)
  let b1_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 0, 0)
  let b1_0m0 := pairMul b1_0 (c 0)
  let b1_0m0m1 := pairMul b1_0m0 (c 1)
  let b1_0m0m1m2 := pairMul b1_0m0m1 (c 1)
  let b1_0m0m1m2m3 := pairMul b1_0m0m1m2 (c 40)
  let t1m0 := pairMul b1_0m0m1m2m3 (x 3)
  let t1 := pairMul t1m0 (x 11)
  let b2_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 62, 0)
  let b2_0m0 := pairMul b2_0 (c 1)
  let b2_0m0m1 := pairMul b2_0m0 (c 43)
  let t2m0 := pairMul b2_0m0m1 (x 2)
  let t2m1 := pairMul t2m0 (x 3)
  let t2 := pairMul t2m1 (x 13)
  let b3_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 124, 0)
  let b3_0m0 := pairMul b3_0 (c 1)
  let b3_0m0m1 := pairMul b3_0m0 (c 43)
  let t3m0 := pairMul b3_0m0m1 (x 2)
  let t3 := pairMul t3m0 (x 12)
  let s0 := pairAdd t0 t1
  let s1 := pairAdd s0 t2
  let s2 := pairAdd s1 t3
  s2

/-- Straight-line pair code for `968 · 2 ^ 55 · 2 ^ 674` times component `0` of the pressure part,
with the variables on the scales `2 ^ eigenScale v`: the variables that are constant along a row are
read from `c`, the others from `x`. -/
def pressurePair0 (c x : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let b0_0 : ℕ × ℕ := (1585267068834414592 * 2 ^ 306, 0)
  let b0_0m0 := pairMul b0_0 (c 0)
  let b0_0m0m1 := pairMul b0_0m0 (c 0)
  let t0 := pairMul b0_0m0m1 (x 50)
  let b1_0 : ℕ × ℕ := (0, 1585267068834414592 * 2 ^ 306)
  let b1_0m0 := pairMul b1_0 (c 0)
  let b1_0m0m1 := pairMul b1_0m0 (c 1)
  let t1 := pairMul b1_0m0m1 (x 51)
  let s0 := pairAdd t0 t1
  s0

/-- Straight-line pair code for `968 · 2 ^ 55 · 2 ^ 674` times component `1` of the pressure part,
with the variables on the scales `2 ^ eigenScale v`: the variables that are constant along a row are
read from `c`, the others from `x`. -/
def pressurePair1 (_c x : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let b0_0 : ℕ × ℕ := (0, 1585267068834414592 * 2 ^ 430)
  let t0 := pairMul b0_0 (x 52)
  t0

/-- The monomial list of component `0` of the part of the columns `l ≥ 1` and of the swirl evaluates
to `968 · 2 ^ 55` times its formula at the inverse scales `1/22`, `1/484` and the stored eigenvalue,
for all values of the variables. -/
theorem pairPolyValue_laterMonomials0 (y : ℕ → ℝ) :
    pairPolyValue laterMonomials0 y =
      968 * 2 ^ 55 * laterFormula0 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y := by
  simp only [pairPolyValue, laterMonomials0, laterFormula0, PairMonomial.sign, List.map,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_false, Bool.cond_true]
  push_cast
  ring

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- The pair code of component `0` of the part of the columns `l ≥ 1` and of the swirl evaluates the
integer polynomial: its value is `968 · 2 ^ 55 · 2 ^ 674` times the component at the scaled
variables of `eigenPick c x`, for all maps `c` and `x`. -/
theorem pairValue_laterPair0 (c x : ℕ → ℕ × ℕ) :
    ((pairValue (laterPair0 c x) : ℤ) : ℝ) =
      968 * 2 ^ 55 * 2 ^ 674 * laterFormula0 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55)
        (fun v ↦ (pairValue (eigenPick c x v) : ℝ) / 2 ^ eigenScale v) := by
  simp only [laterPair0, pairValue_pairAdd, pairValue_pairMul]
  simp only [laterFormula0, pairValue, eigenScale, eigenPick]
  norm_num
  ring

/-- Every variable of the monomials of component `0` of the part of the columns `l ≥ 1` and of the
swirl is one of the 53 node variables. -/
theorem laterMonomials0_vars_lt : ∀ μ ∈ laterMonomials0, ∀ v ∈ μ.vars, v < 53 := by
  decide

/-- The monomial list of component `1` of the part of the columns `l ≥ 1` and of the swirl evaluates
to `968 · 2 ^ 55` times its formula at the inverse scales `1/22`, `1/484` and the stored eigenvalue,
for all values of the variables. -/
theorem pairPolyValue_laterMonomials1 (y : ℕ → ℝ) :
    pairPolyValue laterMonomials1 y =
      968 * 2 ^ 55 * laterFormula1 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y := by
  simp only [pairPolyValue, laterMonomials1, laterFormula1, PairMonomial.sign, List.map,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_false, Bool.cond_true]
  push_cast
  ring

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- The pair code of component `1` of the part of the columns `l ≥ 1` and of the swirl evaluates the
integer polynomial: its value is `968 · 2 ^ 55 · 2 ^ 674` times the component at the scaled
variables of `eigenPick c x`, for all maps `c` and `x`. -/
theorem pairValue_laterPair1 (c x : ℕ → ℕ × ℕ) :
    ((pairValue (laterPair1 c x) : ℤ) : ℝ) =
      968 * 2 ^ 55 * 2 ^ 674 * laterFormula1 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55)
        (fun v ↦ (pairValue (eigenPick c x v) : ℝ) / 2 ^ eigenScale v) := by
  simp only [laterPair1, pairValue_pairAdd, pairValue_pairMul]
  simp only [laterFormula1, pairValue, eigenScale, eigenPick]
  norm_num
  ring

/-- Every variable of the monomials of component `1` of the part of the columns `l ≥ 1` and of the
swirl is one of the 53 node variables. -/
theorem laterMonomials1_vars_lt : ∀ μ ∈ laterMonomials1, ∀ v ∈ μ.vars, v < 53 := by
  decide

/-- The monomial list of component `2` of the part of the columns `l ≥ 1` and of the swirl evaluates
to `968 · 2 ^ 55` times its formula at the inverse scales `1/22`, `1/484` and the stored eigenvalue,
for all values of the variables. -/
theorem pairPolyValue_laterMonomials2 (y : ℕ → ℝ) :
    pairPolyValue laterMonomials2 y =
      968 * 2 ^ 55 * laterFormula2 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y := by
  simp only [pairPolyValue, laterMonomials2, laterFormula2, PairMonomial.sign, List.map,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_false, Bool.cond_true]
  push_cast
  ring

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- The pair code of component `2` of the part of the columns `l ≥ 1` and of the swirl evaluates the
integer polynomial: its value is `968 · 2 ^ 55 · 2 ^ 674` times the component at the scaled
variables of `eigenPick c x`, for all maps `c` and `x`. -/
theorem pairValue_laterPair2 (c x : ℕ → ℕ × ℕ) :
    ((pairValue (laterPair2 c x) : ℤ) : ℝ) =
      968 * 2 ^ 55 * 2 ^ 674 * laterFormula2 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55)
        (fun v ↦ (pairValue (eigenPick c x v) : ℝ) / 2 ^ eigenScale v) := by
  simp only [laterPair2, pairValue_pairAdd, pairValue_pairMul]
  simp only [laterFormula2, pairValue, eigenScale, eigenPick]
  norm_num
  ring

/-- Every variable of the monomials of component `2` of the part of the columns `l ≥ 1` and of the
swirl is one of the 53 node variables. -/
theorem laterMonomials2_vars_lt : ∀ μ ∈ laterMonomials2, ∀ v ∈ μ.vars, v < 53 := by
  decide

/-- The monomial list of component `0` of the velocity part of column 0 evaluates to `968 · 2 ^ 55`
times its formula at the inverse scales `1/22`, `1/484` and the stored eigenvalue, for all values of
the variables. -/
theorem pairPolyValue_firstMonomials0 (y : ℕ → ℝ) :
    pairPolyValue firstMonomials0 y =
      968 * 2 ^ 55 * firstFormula0 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y := by
  simp only [pairPolyValue, firstMonomials0, firstFormula0, PairMonomial.sign, List.map,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_false, Bool.cond_true]
  push_cast
  ring

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- The pair code of component `0` of the velocity part of column 0 evaluates the integer
polynomial: its value is `968 · 2 ^ 55 · 2 ^ 674` times the component at the scaled variables of
`eigenPick c x`, for all maps `c` and `x`. -/
theorem pairValue_firstPair0 (c x : ℕ → ℕ × ℕ) :
    ((pairValue (firstPair0 c x) : ℤ) : ℝ) =
      968 * 2 ^ 55 * 2 ^ 674 * firstFormula0 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55)
        (fun v ↦ (pairValue (eigenPick c x v) : ℝ) / 2 ^ eigenScale v) := by
  simp only [firstPair0, pairValue_pairAdd, pairValue_pairMul]
  simp only [firstFormula0, pairValue, eigenScale, eigenPick]
  norm_num
  ring

/-- Every variable of the monomials of component `0` of the velocity part of column 0 is one of the
53 node variables. -/
theorem firstMonomials0_vars_lt : ∀ μ ∈ firstMonomials0, ∀ v ∈ μ.vars, v < 53 := by
  decide

/-- The monomial list of component `1` of the velocity part of column 0 evaluates to `968 · 2 ^ 55`
times its formula at the inverse scales `1/22`, `1/484` and the stored eigenvalue, for all values of
the variables. -/
theorem pairPolyValue_firstMonomials1 (y : ℕ → ℝ) :
    pairPolyValue firstMonomials1 y =
      968 * 2 ^ 55 * firstFormula1 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y := by
  simp only [pairPolyValue, firstMonomials1, firstFormula1, PairMonomial.sign, List.map,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_false, Bool.cond_true]
  push_cast
  ring

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- The pair code of component `1` of the velocity part of column 0 evaluates the integer
polynomial: its value is `968 · 2 ^ 55 · 2 ^ 674` times the component at the scaled variables of
`eigenPick c x`, for all maps `c` and `x`. -/
theorem pairValue_firstPair1 (c x : ℕ → ℕ × ℕ) :
    ((pairValue (firstPair1 c x) : ℤ) : ℝ) =
      968 * 2 ^ 55 * 2 ^ 674 * firstFormula1 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55)
        (fun v ↦ (pairValue (eigenPick c x v) : ℝ) / 2 ^ eigenScale v) := by
  simp only [firstPair1, pairValue_pairAdd, pairValue_pairMul]
  simp only [firstFormula1, pairValue, eigenScale, eigenPick]
  norm_num
  ring

/-- Every variable of the monomials of component `1` of the velocity part of column 0 is one of the
53 node variables. -/
theorem firstMonomials1_vars_lt : ∀ μ ∈ firstMonomials1, ∀ v ∈ μ.vars, v < 53 := by
  decide

/-- The monomial list of component `2` of the velocity part of column 0 evaluates to `968 · 2 ^ 55`
times its formula at the inverse scales `1/22`, `1/484` and the stored eigenvalue, for all values of
the variables. -/
theorem pairPolyValue_firstMonomials2 (y : ℕ → ℝ) :
    pairPolyValue firstMonomials2 y =
      968 * 2 ^ 55 * firstFormula2 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y := by
  simp only [pairPolyValue, firstMonomials2, firstFormula2, PairMonomial.sign, List.map,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_false, Bool.cond_true]
  push_cast
  ring

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- The pair code of component `2` of the velocity part of column 0 evaluates the integer
polynomial: its value is `968 · 2 ^ 55 · 2 ^ 674` times the component at the scaled variables of
`eigenPick c x`, for all maps `c` and `x`. -/
theorem pairValue_firstPair2 (c x : ℕ → ℕ × ℕ) :
    ((pairValue (firstPair2 c x) : ℤ) : ℝ) =
      968 * 2 ^ 55 * 2 ^ 674 * firstFormula2 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55)
        (fun v ↦ (pairValue (eigenPick c x v) : ℝ) / 2 ^ eigenScale v) := by
  simp only [firstPair2, pairValue_pairAdd, pairValue_pairMul]
  simp only [firstFormula2, pairValue, eigenScale, eigenPick]
  norm_num
  ring

/-- Every variable of the monomials of component `2` of the velocity part of column 0 is one of the
53 node variables. -/
theorem firstMonomials2_vars_lt : ∀ μ ∈ firstMonomials2, ∀ v ∈ μ.vars, v < 53 := by
  decide

/-- The monomial list of component `0` of the pressure part evaluates to `968 · 2 ^ 55` times its
formula at the inverse scales `1/22`, `1/484` and the stored eigenvalue, for all values of the
variables. -/
theorem pairPolyValue_pressureMonomials0 (y : ℕ → ℝ) :
    pairPolyValue pressureMonomials0 y =
      968 * 2 ^ 55 * pressureFormula0 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y := by
  simp only [pairPolyValue, pressureMonomials0, pressureFormula0, PairMonomial.sign, List.map,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_false, Bool.cond_true]
  push_cast
  ring

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- The pair code of component `0` of the pressure part evaluates the integer polynomial: its value
is `968 · 2 ^ 55 · 2 ^ 674` times the component at the scaled variables of `eigenPick c x`, for all
maps `c` and `x`. -/
theorem pairValue_pressurePair0 (c x : ℕ → ℕ × ℕ) :
    ((pairValue (pressurePair0 c x) : ℤ) : ℝ) =
      968 * 2 ^ 55 * 2 ^ 674 * pressureFormula0 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55)
        (fun v ↦ (pairValue (eigenPick c x v) : ℝ) / 2 ^ eigenScale v) := by
  simp only [pressurePair0, pairValue_pairAdd, pairValue_pairMul]
  simp only [pressureFormula0, pairValue, eigenScale, eigenPick]
  norm_num
  ring

/-- Every variable of the monomials of component `0` of the pressure part is one of the 53 node
variables. -/
theorem pressureMonomials0_vars_lt : ∀ μ ∈ pressureMonomials0, ∀ v ∈ μ.vars, v < 53 := by
  decide

/-- The monomial list of component `1` of the pressure part evaluates to `968 · 2 ^ 55` times its
formula at the inverse scales `1/22`, `1/484` and the stored eigenvalue, for all values of the
variables. -/
theorem pairPolyValue_pressureMonomials1 (y : ℕ → ℝ) :
    pairPolyValue pressureMonomials1 y =
      968 * 2 ^ 55 * pressureFormula1 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y := by
  simp only [pairPolyValue, pressureMonomials1, pressureFormula1, PairMonomial.sign, List.map,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_true]
  push_cast
  ring

-- The units of the node formula and of the row sums are powers of two with exponents above 256,
-- the default limit up to which a power of natural numbers is evaluated during elaboration.
set_option exponentiation.threshold 1024 in
/-- The pair code of component `1` of the pressure part evaluates the integer polynomial: its value
is `968 · 2 ^ 55 · 2 ^ 674` times the component at the scaled variables of `eigenPick c x`, for all
maps `c` and `x`. -/
theorem pairValue_pressurePair1 (c x : ℕ → ℕ × ℕ) :
    ((pairValue (pressurePair1 c x) : ℤ) : ℝ) =
      968 * 2 ^ 55 * 2 ^ 674 * pressureFormula1 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55)
        (fun v ↦ (pairValue (eigenPick c x v) : ℝ) / 2 ^ eigenScale v) := by
  simp only [pressurePair1, pairValue_pairMul]
  simp only [pressureFormula1, pairValue, eigenScale, eigenPick]
  norm_num
  ring

/-- Every variable of the monomials of component `1` of the pressure part is one of the 53 node
variables. -/
theorem pressureMonomials1_vars_lt : ∀ μ ∈ pressureMonomials1, ∀ v ∈ μ.vars, v < 53 := by
  decide

end NavierStokes.Nonuniqueness.Exact.EigenResidual
