/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColCheck00
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColCheck01
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColCheck02
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColCheck03
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColCheck04
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColCheck05
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColCheck06
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColCheck07
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColCheck08
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColCheck09
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradColCheck10
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradSinWeightsCheck

/-!
# The stored columns of the gradient rows are the rounded angular Gram matrices

## Motivation

The 302 row checks of the gradient Gram matrix of the even inverse fields (`GradRows00.lean` to
`GradRows75.lean`) are statements about bilinear forms of stored columns, which compiled code
computed. Are the stored columns sound, in the sense that the bound of the gradient form needs
(`FiniteRank.GradColumnsSound`)?

## The idea

The eleven modules `GradColCheck00.lean` to `GradColCheck10.lean` let the kernel test the 150
columns of each stored matrix against the weighted Gram entries of level 8's angular rows at the
613 nodes of the rule in `θ`, with the node weights read from a stored row. That row holds the
upper sine weights (`GradSinWeightsCheck.lean`), which are at most `612 · 2¹⁰⁰ + 2⁴⁹ ≤ 2¹¹⁰`. So
`gradColumnsSound_of_checks` applies.

## Main results

All for one example, the November data with level 8's angular rows and words.

* `trialGradColumns_check`: the 33 tests (eleven matrices, three ranges of 50 columns) pass.
* `trialGradColumnsSound`: the stored columns `trialGradCol` are sound for the angular rows
  `EvenInteraction.thetaRow` and the weights `gradAngularWeight 612 trigTableLiteral612`.

## Relations

`gradColumnsSound_of_checks`, `GradColumnsSound` (`Exact/Trial/GradColumnSound.lean`);
`trialGradWeight_eq`, `sinWeightUpper_le` (`GradSinWeightsCheck.lean`); `trialGradCol`
(`GradColumns.lean`). `trialGradColumnsSound` is the hypothesis on the columns of the bound of
the gradient form (`Exact/Trial/GradFinal.lean`), used in `GradBound.lean`.

## What stays open

Nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile (trigTableLiteral612)

/-- **The tests of the stored columns of the eleven angular Gram matrices pass**: for every
matrix `m < 11` and each of the three ranges of 50 columns. -/
theorem trialGradColumns_check : ∀ m < 11, ∀ k < 3,
    gradColumnsCheckOf trialGradWeight EvenInteraction.thetaRow trialGradCol m (50 * k) 50 =
      true := by
  intro m hm
  interval_cases m
  · exact trialGradColumns_check00
  · exact trialGradColumns_check01
  · exact trialGradColumns_check02
  · exact trialGradColumns_check03
  · exact trialGradColumns_check04
  · exact trialGradColumns_check05
  · exact trialGradColumns_check06
  · exact trialGradColumns_check07
  · exact trialGradColumns_check08
  · exact trialGradColumns_check09
  · exact trialGradColumns_check10

/-- **The stored columns of the gradient rows are sound**: each column of the eleven matrices is
a row of 150 slots of 368 bits, its entries are at most `2²¹⁶` in absolute value, and each is
within half a unit of the weighted Gram entry of level 8's angular rows over `2⁹⁴` (`2²¹⁸` for
the matrix `9`), with the weights of the gradient rule. From the 33 kernel tests. -/
theorem trialGradColumnsSound :
    GradColumnsSound (gradAngularWeight 612 trigTableLiteral612) EvenInteraction.thetaRow
      trialGradCol :=
  gradColumnsSound_of_checks (ω := 612 * 2 ^ 100 + 2 ^ 49) (fun _ hb ↦ sinWeightUpper_le hb)
    (by norm_num) (fun m _ _ hb ↦ trialGradWeight_eq m hb) (by norm_num) (by norm_num)
    trialGradColumns_check

end NavierStokes.Nonuniqueness.Exact.November
