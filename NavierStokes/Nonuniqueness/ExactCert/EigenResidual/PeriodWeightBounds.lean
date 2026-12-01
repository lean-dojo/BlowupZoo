/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights0
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights1
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights2
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights3
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights4
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights5
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights6
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights7
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights8
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights9
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights10
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights11
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights12
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights13
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights14
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights15
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights16
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights17
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights18
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights19
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights20
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights21
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights22
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights23
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights24
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights25
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights26
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights27
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights28
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights29
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights30
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights31
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TrigTable2008

/-!
# The 8032 weights of the period rule between stored integers

## Motivation

The two theorems of `EigenResidual.Assembly` ask for an upper bound and a lower bound of each of the
8032 weights `quarterPeriodWeight 4016 i` of the period rule. Which numbers are they for the
certificate of the November eigenpair?

## The idea

The stored pairs of every node pass the kernel test of the modules `PeriodWeights0` to
`PeriodWeights31`, and `CAS.Numerics.rangeAll_append` joins their blocks. The table of mesh 2008
holds `trigTable 2008 62` (`trigTableWords2008_eq`). So every weight lies between
`eigenWeightLower i` and `eigenWeightUpper i`, two integers over `eigenWeightDen`
(`quarterPeriodWeight_mem_of_test`). The enclosures are `2.03 · 10⁻²¹` wide.

## Main results

All for one example, the rule with 8032 nodes.

* `eigenWeights_check`: every node passes the test.
* `quarterPeriodWeight_le_eigenWeightUpper`, `eigenWeightLower_le_quarterPeriodWeight`: the two
  bounds, in the forms of the hypotheses `hW` of `integral_inner_rawResidual_le_of_rowChecks` and
  `le_integral_inner_cartesianVelocity_of_rowChecks`.

## Relations

The enclosure is `quarterPeriodWeight_mem_enclosure` (`EigenResidual.PeriodWeights`); the stored
form, the test of a node and what a passing test gives are in `EigenResidual.PeriodWeightStore`. The
(4.65) certificate stores its sine weights the same way (`Residual.weightLit`, checked in
`Residual.WeightChecks`). The check of the table is `EigenResidual.TrigTable2008`.

## What stays open

Nothing here. The weights are symmetric under `i ↦ 2008 - i` modulo `8032`, and the two ends of an
enclosure differ by twice `periodErr`, by the width of the enclosure of `π` and by at most one unit
for each rounded quotient; with these two facts a quarter of the kernel work would do. They are not
used.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile

/-- **Every stored enclosure is checked**: for all 8032 nodes of the period rule the stored pairs
are the two ends of the enclosure of the weight. -/
theorem eigenWeights_check : ∀ i : Fin 8032, eigenWeightTest i = true := by
  have h0 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      0 502 := rangeAll_append eigenWeights_block0 eigenWeights_block251
  have h1 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      502 502 := rangeAll_append eigenWeights_block502 eigenWeights_block753
  have h2 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      0 1004 := rangeAll_append h0 h1
  have h3 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1004 502 := rangeAll_append eigenWeights_block1004 eigenWeights_block1255
  have h4 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1506 502 := rangeAll_append eigenWeights_block1506 eigenWeights_block1757
  have h5 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      1004 1004 := rangeAll_append h3 h4
  have h6 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      0 2008 := rangeAll_append h2 h5
  have h7 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2008 502 := rangeAll_append eigenWeights_block2008 eigenWeights_block2259
  have h8 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2510 502 := rangeAll_append eigenWeights_block2510 eigenWeights_block2761
  have h9 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2008 1004 := rangeAll_append h7 h8
  have h10 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3012 502 := rangeAll_append eigenWeights_block3012 eigenWeights_block3263
  have h11 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3514 502 := rangeAll_append eigenWeights_block3514 eigenWeights_block3765
  have h12 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      3012 1004 := rangeAll_append h10 h11
  have h13 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      2008 2008 := rangeAll_append h9 h12
  have h14 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      0 4016 := rangeAll_append h6 h13
  have h15 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4016 502 := rangeAll_append eigenWeights_block4016 eigenWeights_block4267
  have h16 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4518 502 := rangeAll_append eigenWeights_block4518 eigenWeights_block4769
  have h17 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4016 1004 := rangeAll_append h15 h16
  have h18 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5020 502 := rangeAll_append eigenWeights_block5020 eigenWeights_block5271
  have h19 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5522 502 := rangeAll_append eigenWeights_block5522 eigenWeights_block5773
  have h20 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      5020 1004 := rangeAll_append h18 h19
  have h21 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4016 2008 := rangeAll_append h17 h20
  have h22 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6024 502 := rangeAll_append eigenWeights_block6024 eigenWeights_block6275
  have h23 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6526 502 := rangeAll_append eigenWeights_block6526 eigenWeights_block6777
  have h24 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6024 1004 := rangeAll_append h22 h23
  have h25 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7028 502 := rangeAll_append eigenWeights_block7028 eigenWeights_block7279
  have h26 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7530 502 := rangeAll_append eigenWeights_block7530 eigenWeights_block7781
  have h27 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      7028 1004 := rangeAll_append h25 h26
  have h28 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      6024 2008 := rangeAll_append h24 h27
  have h29 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      4016 4016 := rangeAll_append h21 h28
  have h30 : RangeAll (fun i : Fin 8032 ↦ eigenWeightTest i = true)
      0 8032 := rangeAll_append h14 h29
  exact forall_of_rangeAll h30

/-- **The upper bounds of the weights**, in the form of the hypothesis `hW` of
`integral_inner_rawResidual_le_of_rowChecks`: for every node `i < 8032`,
`quarterPeriodWeight 4016 i ≤ eigenWeightUpper i`. -/
theorem quarterPeriodWeight_le_eigenWeightUpper : ∀ i < 2 * (2 * 2008),
    quarterPeriodWeight (2 * 2008) i ≤ eigenWeightUpper i := fun i hi ↦
  (quarterPeriodWeight_mem_of_test (NB := 2008) (lit := trigTableLiteral2008) (g := 40)
    (up := eigenWeightUpperPair) (lo := eigenWeightLowerPair) (i := i) (by norm_num)
    trigTableWords2008_ofPacked trigTableWords2008_eq (eigenWeights_check ⟨i, hi⟩)).2

/-- **The lower bounds of the weights**, in the form of the hypothesis `hW` of
`le_integral_inner_cartesianVelocity_of_rowChecks`: for every node `i < 8032`,
`eigenWeightLower i ≤ quarterPeriodWeight 4016 i`. -/
theorem eigenWeightLower_le_quarterPeriodWeight : ∀ i < 2 * (2 * 2008),
    eigenWeightLower i ≤ quarterPeriodWeight (2 * 2008) i := fun i hi ↦
  (quarterPeriodWeight_mem_of_test (NB := 2008) (lit := trigTableLiteral2008) (g := 40)
    (up := eigenWeightUpperPair) (lo := eigenWeightLowerPair) (i := i) (by norm_num)
    trigTableWords2008_ofPacked trigTableWords2008_eq (eigenWeights_check ⟨i, hi⟩)).1

end NavierStokes.Nonuniqueness.Exact.EigenResidual
