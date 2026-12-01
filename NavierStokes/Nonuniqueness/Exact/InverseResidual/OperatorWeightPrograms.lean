/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorTotal
public import CAS.Numerics.SinWeightBounds

/-!
# Integer coefficients of the three forms in the sum over the mesh rows

## Motivation

`integral_sq_fieldOperator_sub_le_sq_of_opTotal` bounds the energy of the operator part of a
residual less its table by the kernel program `opTotal` of the stored forms of the mesh rows
and four tables of natural numbers: upper bounds of the coefficients of the forms `V` and `G`
and two-sided bounds of the coefficient of the form `C`, over fixed denominators. For the
polarized bound of a row with the parameter `c = 1` these coefficients are
`τ + τ² + M²`, `P + P² + M²` and `2 M (1 + τ + P)` in the three weights of the split rule. Which
natural numbers does the kernel take for them?

## The idea

The three weights have enclosures by quotients of natural numbers: `τ_i = π d_i / (4 N)` with
`d_i = 1` at the two ends of the mesh and `2` inside, from two rational bounds of `π`;
`P_i = τ_i cos² β_i`, from the word of `cos β_i`, which is within one unit of `2^62 cos β_i`;
`M_i`, the sine weight at the reversed node, between the stored upper bound less
`2^(q-60) + 4N` and the stored upper bound, over `N 2^q`. The coefficients are polynomials in
the weights with nonnegative coefficients, so upper numerators give upper numerators and lower
give lower, over the products of the denominators.

## Main results

Definitions only (scope: all meshes, stored weights, words and bounds of `π`).

* `WeightKernel`: the record: mesh, grid of the sine weights, stored sine weights, cosine
  words, bounds of `π`.
* `WeightKernel.tauH`, `tauL`, `dTau`, `pressH`, `pressL`, `dPress`, `mixH`, `mixL`, `dMix`: the
  numerators and denominators of the enclosures of the three weights.
* `WeightKernel.coefV`, `dV`, `coefG`, `dG`, `coefCH`, `coefCL`, `dC`: the numerators and
  denominators of the coefficients of the three forms.

## Relations

`opTotal`, `integral_sq_fieldOperator_sub_le_sq_of_opTotal` (`OperatorTotal.lean`) take these
tables; `polar_program_row_le` (`OperatorRowProgram.lean`) has the coefficients with `c = 1`.
The enclosures of the weights are `splitTau_mem`, `splitPress_one_eq`,
`splitMix_one_mem_of_wordsSound` (`OperatorRowWeights.lean`) and SymLean's `sinWeightUpper`.
The instance for the mesh `1410` is in `ExactCert/OperatorRows/TotalCheck.lean`.

## What stays open

Nothing is proved here. That these numbers bound the coefficients (the hypotheses `haV`,
`haG`, `haCl`, `haCh` of `integral_sq_fieldOperator_sub_le_sq_of_opTotal`) is not proved.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics

/-- The record of the integer weights of a mesh. -/
structure WeightKernel where
  /-- The mesh `β_i = iπ/(2N)`, `i ≤ N`. -/
  N : ℕ
  /-- The stored sine weights are numerators over `N 2^q`. -/
  q : ℕ
  /-- The stored upper bounds of the sine weights at the nodes. -/
  W : ℕ → ℕ
  /-- The words of `cos β_i`, with the offset `2^63`, on the grid `2^-62`. -/
  cw : ℕ → ℕ
  /-- A lower bound of `π` is `pl / pd`. -/
  pl : ℕ
  /-- An upper bound of `π` is `ph / pd`. -/
  ph : ℕ
  /-- The denominator of the two bounds of `π`. -/
  pd : ℕ

namespace WeightKernel

variable (K : WeightKernel)

/-- The denominator of the first weight: `τ_i` lies between `tauL i / dTau` and
`tauH i / dTau`. -/
def dTau : ℕ := Nat.mul K.pd (Nat.mul 4 K.N)

/-- The upper numerator of the first weight `τ_i = π d_i / (4N)`, with SymLean's factor
`d_i = trapezoidDouble N i` of the trapezoid rule (`1` at the two ends, `2` inside). -/
def tauH (i : ℕ) : ℕ := Nat.mul K.ph (trapezoidDouble K.N i)

/-- The lower numerator of the first weight. -/
def tauL (i : ℕ) : ℕ := Nat.mul K.pl (trapezoidDouble K.N i)

/-- The upper numerator of `cos β_i` over `2^62`: the word without its offset, plus one. -/
def cosH (i : ℕ) : ℕ := Nat.sub (Nat.add (K.cw i) 1) (Nat.pow 2 63)

/-- The lower numerator of `cos β_i` over `2^62`: the word without its offset, less one, and
`0` if that is negative. -/
def cosL (i : ℕ) : ℕ := Nat.sub (K.cw i) (Nat.add (Nat.pow 2 63) 1)

/-- The denominator of the second weight `P_i = τ_i cos² β_i`. -/
def dPress : ℕ := Nat.mul K.dTau (Nat.pow 2 124)

/-- The upper numerator of the second weight. -/
def pressH (i : ℕ) : ℕ := Nat.mul (K.tauH i) (Nat.pow (K.cosH i) 2)

/-- The lower numerator of the second weight. -/
def pressL (i : ℕ) : ℕ := Nat.mul (K.tauL i) (Nat.pow (K.cosL i) 2)

/-- The denominator of the third weight, the sine weight at the reversed node. -/
def dMix : ℕ := Nat.mul K.N (Nat.pow 2 K.q)

/-- The upper numerator of the third weight: the stored bound at the node `N - i`. -/
def mixH (i : ℕ) : ℕ := K.W (Nat.sub K.N i)

/-- The lower numerator of the third weight: the stored bound less `2^(q-60) + 4N`, and `0` if
that is negative. -/
def mixL (i : ℕ) : ℕ :=
  Nat.sub (K.W (Nat.sub K.N i)) (Nat.add (Nat.pow 2 (Nat.sub K.q 60)) (Nat.mul 4 K.N))

/-- The denominator of the coefficient of the form `V`. -/
def dV : ℕ := Nat.mul (Nat.pow K.dTau 2) (Nat.pow K.dMix 2)

/-- The upper numerator of the coefficient `τ + τ² + M²` of the form `V`, over `dV`. -/
def coefV (i : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (K.tauH i) K.dTau) (Nat.pow (K.tauH i) 2))
    (Nat.pow K.dMix 2)) (Nat.mul (Nat.pow (K.mixH i) 2) (Nat.pow K.dTau 2))

/-- The denominator of the coefficient of the form `G`. -/
def dG : ℕ := Nat.mul (Nat.pow K.dPress 2) (Nat.pow K.dMix 2)

/-- The upper numerator of the coefficient `P + P² + M²` of the form `G`, over `dG`. -/
def coefG (i : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (K.pressH i) K.dPress) (Nat.pow (K.pressH i) 2))
    (Nat.pow K.dMix 2)) (Nat.mul (Nat.pow (K.mixH i) 2) (Nat.pow K.dPress 2))

/-- The denominator of the coefficient of the form `C`. -/
def dC : ℕ := Nat.mul K.dMix (Nat.mul K.dTau K.dPress)

/-- The upper numerator of the coefficient `2 M (1 + τ + P)` of the form `C`, over `dC`. -/
def coefCH (i : ℕ) : ℕ :=
  Nat.mul (Nat.mul 2 (K.mixH i)) (Nat.add (Nat.add (Nat.mul K.dTau K.dPress)
    (Nat.mul (K.tauH i) K.dPress)) (Nat.mul (K.pressH i) K.dTau))

/-- The lower numerator of the coefficient `2 M (1 + τ + P)` of the form `C`, over `dC`. -/
def coefCL (i : ℕ) : ℕ :=
  Nat.mul (Nat.mul 2 (K.mixL i)) (Nat.add (Nat.add (Nat.mul K.dTau K.dPress)
    (Nat.mul (K.tauL i) K.dPress)) (Nat.mul (K.pressL i) K.dTau))

end WeightKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual
