/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows0
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows1
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows2
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows3
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows4
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows5
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows6
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows7
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows8
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows9
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows10
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows11
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows12
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows13
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows14
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows15
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows16
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows17
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows18
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows19
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows20
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows21
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows22
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows23
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows24
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows25
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows26
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows27
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows28
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows29
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows30
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows31

/-!
# The stored enclosures of the weights of the period rule: the pairs of a node

## Motivation

The enclosures of the 8032 weights are stored in 32 blocks of at most 251 nodes. Which stored pairs
belong to the node `i`, and which integers bound its weight?

## The idea

`eigenWeightUpperPair i` and `eigenWeightLowerPair i` select the block by comparing `i` with the
first node of each block and read four slots of it. The weight of the node lies between the values
of the pairs `eigenWeightLowerIntPair i` and `eigenWeightUpperIntPair i` over
`eigenWeightDen = 4 · 10^20 · 4016 · 2^103`: the stored pairs times `4 · 10^20`, plus the 20
decimals of `π` from below and from above times `2^103`. `eigenWeightTest i` is the kernel test that
the stored pairs are the two ends of the enclosure of the node.

## Main results

All for one example, the rule with 8032 nodes and the table of mesh 2008.

* `eigenWeightUpperPair`, `eigenWeightLowerPair`: the stored pairs.
* `eigenWeightTest`: the test of a node.
* `eigenWeightUpperIntPair`, `eigenWeightLowerIntPair`, `eigenWeightDen`, `eigenWeightDen_pos`,
  `eigenWeightUpper`, `eigenWeightLower`: the bounds of a weight as integers over one denominator,
  and as real numbers.

## Relations

The enclosure is `quarterPeriodWeight_mem_enclosure` (`EigenResidual.PeriodWeights`); the stored
form, the test of a node and what a passing test gives are in `EigenResidual.PeriodWeightStore`. The
(4.65) certificate stores its sine weights the same way (`Residual.weightLit`, checked in
`Residual.WeightChecks`). `EigenResidual.PeriodWeightBounds` proves the two bounds from the tests of
all nodes; `EigenResidual.FinalSums` adds the stored numbers and needs no test.

## What stays open

Nothing is proved here about the weights; the tests are in the modules `PeriodWeights*`.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile

/-- The stored upper end of the enclosure of the weight of the node `i < 8032`. -/
def eigenWeightUpperPair (i : ℕ) : ℕ × ℕ :=
  cond (Nat.blt i 251) (periodBlockUpper 0 periodWeightLit0 i)
    (cond (Nat.blt i 502) (periodBlockUpper 251 periodWeightLit1 i)
    (cond (Nat.blt i 753) (periodBlockUpper 502 periodWeightLit2 i)
    (cond (Nat.blt i 1004) (periodBlockUpper 753 periodWeightLit3 i)
    (cond (Nat.blt i 1255) (periodBlockUpper 1004 periodWeightLit4 i)
    (cond (Nat.blt i 1506) (periodBlockUpper 1255 periodWeightLit5 i)
    (cond (Nat.blt i 1757) (periodBlockUpper 1506 periodWeightLit6 i)
    (cond (Nat.blt i 2008) (periodBlockUpper 1757 periodWeightLit7 i)
    (cond (Nat.blt i 2259) (periodBlockUpper 2008 periodWeightLit8 i)
    (cond (Nat.blt i 2510) (periodBlockUpper 2259 periodWeightLit9 i)
    (cond (Nat.blt i 2761) (periodBlockUpper 2510 periodWeightLit10 i)
    (cond (Nat.blt i 3012) (periodBlockUpper 2761 periodWeightLit11 i)
    (cond (Nat.blt i 3263) (periodBlockUpper 3012 periodWeightLit12 i)
    (cond (Nat.blt i 3514) (periodBlockUpper 3263 periodWeightLit13 i)
    (cond (Nat.blt i 3765) (periodBlockUpper 3514 periodWeightLit14 i)
    (cond (Nat.blt i 4016) (periodBlockUpper 3765 periodWeightLit15 i)
    (cond (Nat.blt i 4267) (periodBlockUpper 4016 periodWeightLit16 i)
    (cond (Nat.blt i 4518) (periodBlockUpper 4267 periodWeightLit17 i)
    (cond (Nat.blt i 4769) (periodBlockUpper 4518 periodWeightLit18 i)
    (cond (Nat.blt i 5020) (periodBlockUpper 4769 periodWeightLit19 i)
    (cond (Nat.blt i 5271) (periodBlockUpper 5020 periodWeightLit20 i)
    (cond (Nat.blt i 5522) (periodBlockUpper 5271 periodWeightLit21 i)
    (cond (Nat.blt i 5773) (periodBlockUpper 5522 periodWeightLit22 i)
    (cond (Nat.blt i 6024) (periodBlockUpper 5773 periodWeightLit23 i)
    (cond (Nat.blt i 6275) (periodBlockUpper 6024 periodWeightLit24 i)
    (cond (Nat.blt i 6526) (periodBlockUpper 6275 periodWeightLit25 i)
    (cond (Nat.blt i 6777) (periodBlockUpper 6526 periodWeightLit26 i)
    (cond (Nat.blt i 7028) (periodBlockUpper 6777 periodWeightLit27 i)
    (cond (Nat.blt i 7279) (periodBlockUpper 7028 periodWeightLit28 i)
    (cond (Nat.blt i 7530) (periodBlockUpper 7279 periodWeightLit29 i)
    (cond (Nat.blt i 7781) (periodBlockUpper 7530 periodWeightLit30 i)
    (periodBlockUpper 7781 periodWeightLit31 i)))))))))))))))))))))))))))))))

/-- The stored lower end of the enclosure of the weight of the node `i < 8032`. -/
def eigenWeightLowerPair (i : ℕ) : ℕ × ℕ :=
  cond (Nat.blt i 251) (periodBlockLower 0 periodWeightLit0 i)
    (cond (Nat.blt i 502) (periodBlockLower 251 periodWeightLit1 i)
    (cond (Nat.blt i 753) (periodBlockLower 502 periodWeightLit2 i)
    (cond (Nat.blt i 1004) (periodBlockLower 753 periodWeightLit3 i)
    (cond (Nat.blt i 1255) (periodBlockLower 1004 periodWeightLit4 i)
    (cond (Nat.blt i 1506) (periodBlockLower 1255 periodWeightLit5 i)
    (cond (Nat.blt i 1757) (periodBlockLower 1506 periodWeightLit6 i)
    (cond (Nat.blt i 2008) (periodBlockLower 1757 periodWeightLit7 i)
    (cond (Nat.blt i 2259) (periodBlockLower 2008 periodWeightLit8 i)
    (cond (Nat.blt i 2510) (periodBlockLower 2259 periodWeightLit9 i)
    (cond (Nat.blt i 2761) (periodBlockLower 2510 periodWeightLit10 i)
    (cond (Nat.blt i 3012) (periodBlockLower 2761 periodWeightLit11 i)
    (cond (Nat.blt i 3263) (periodBlockLower 3012 periodWeightLit12 i)
    (cond (Nat.blt i 3514) (periodBlockLower 3263 periodWeightLit13 i)
    (cond (Nat.blt i 3765) (periodBlockLower 3514 periodWeightLit14 i)
    (cond (Nat.blt i 4016) (periodBlockLower 3765 periodWeightLit15 i)
    (cond (Nat.blt i 4267) (periodBlockLower 4016 periodWeightLit16 i)
    (cond (Nat.blt i 4518) (periodBlockLower 4267 periodWeightLit17 i)
    (cond (Nat.blt i 4769) (periodBlockLower 4518 periodWeightLit18 i)
    (cond (Nat.blt i 5020) (periodBlockLower 4769 periodWeightLit19 i)
    (cond (Nat.blt i 5271) (periodBlockLower 5020 periodWeightLit20 i)
    (cond (Nat.blt i 5522) (periodBlockLower 5271 periodWeightLit21 i)
    (cond (Nat.blt i 5773) (periodBlockLower 5522 periodWeightLit22 i)
    (cond (Nat.blt i 6024) (periodBlockLower 5773 periodWeightLit23 i)
    (cond (Nat.blt i 6275) (periodBlockLower 6024 periodWeightLit24 i)
    (cond (Nat.blt i 6526) (periodBlockLower 6275 periodWeightLit25 i)
    (cond (Nat.blt i 6777) (periodBlockLower 6526 periodWeightLit26 i)
    (cond (Nat.blt i 7028) (periodBlockLower 6777 periodWeightLit27 i)
    (cond (Nat.blt i 7279) (periodBlockLower 7028 periodWeightLit28 i)
    (cond (Nat.blt i 7530) (periodBlockLower 7279 periodWeightLit29 i)
    (cond (Nat.blt i 7781) (periodBlockLower 7530 periodWeightLit30 i)
    (periodBlockLower 7781 periodWeightLit31 i)))))))))))))))))))))))))))))))

/-- The kernel test of the node `i`: the stored pairs are the two ends of the enclosure of its
weight, computed from the table of mesh 2008 with 40 guard bits. -/
def eigenWeightTest (i : ℕ) : Bool :=
  periodWeightTest 2008 trigTableLiteral2008 40 eigenWeightUpperPair eigenWeightLowerPair i

/-- The integer of the upper bound of the weight of the node `i`, as a pair, over `eigenWeightDen`.
-/
def eigenWeightUpperIntPair (i : ℕ) : ℕ × ℕ :=
  weightIntPair (314159265358979323847 * 2 ^ (63 + 40)) (eigenWeightUpperPair i)

/-- The integer of the lower bound of the weight of the node `i`, as a pair, over `eigenWeightDen`.
-/
def eigenWeightLowerIntPair (i : ℕ) : ℕ × ℕ :=
  weightIntPair (314159265358979323846 * 2 ^ (63 + 40)) (eigenWeightLowerPair i)

/-- The denominator of the bounds of the weights: `4 · 10^20 · 4016 · 2^103`. -/
noncomputable def eigenWeightDen : ℝ :=
  4 * 10 ^ 20 * (((2 * 2008 : ℕ) : ℝ) * 2 ^ (63 + 40))

/-- The denominator of the bounds of the weights is positive. -/
theorem eigenWeightDen_pos : 0 < eigenWeightDen := by
  unfold eigenWeightDen
  positivity

/-- The upper bound of the weight of the node `i`, as a real number. -/
noncomputable def eigenWeightUpper (i : ℕ) : ℝ :=
  ((pairValue (eigenWeightUpperIntPair i) : ℤ) : ℝ) / eigenWeightDen

/-- The lower bound of the weight of the node `i`, as a real number. -/
noncomputable def eigenWeightLower (i : ℕ) : ℝ :=
  ((pairValue (eigenWeightLowerIntPair i) : ℤ) : ℝ) / eigenWeightDen

end NavierStokes.Nonuniqueness.Exact.EigenResidual
