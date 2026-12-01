/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows00
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows01
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows02
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows03
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows04
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows05
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows06
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows07
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows08
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows09
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows10
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows11
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows12
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows13
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows14
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows15
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows16
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows17
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows18
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows19
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows20
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows21
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows22
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows23
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows24
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows25
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows26
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows27
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows28
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows29
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows30
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows31
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows32
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows33
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows34
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows35
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows36
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows37
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows38
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows39
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows40
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows41
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows42
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows43
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows44
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows45
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows46
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows47
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows48
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows49
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Rows50

/-!
# All rows of the interaction program of the November even inverse fields

## Motivation

Does every one of the 607 rows of the program of (4.85) pass its check?

## The idea

Yes: the 51 modules of 12 rows each cover `0 ≤ a ≤ 606`, and consecutive ranges join.

## Main results

* `rows_check` (one example, the November data): every row `a ≤ 606` passes
  `kernel.rowCheck` with its bound `rowBound a`.

## Relations

The ranges are `rows_0`, `rows_12`, and so on, of `Rows00.lean` to `Rows50.lean`; they join by
`CAS.Numerics.rangeAll_append`.

## What stays open

Nothing beyond the join. Written by `Computation/Exact/generate-interaction.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank.Laurent

/-- Every row of the program passes its check. -/
theorem rows_check : ∀ a ≤ 606, kernel.rowCheck guard stageGuard
    (sinW 606 trigTableLiteral606 a) (cosW 606 trigTableLiteral606 a) a
      (rowBound a) = true := by
  have h0_0 := rangeAll_append rows_0 rows_12
  have h0_1 := rangeAll_append rows_24 rows_36
  have h0_2 := rangeAll_append rows_48 rows_60
  have h0_3 := rangeAll_append rows_72 rows_84
  have h0_4 := rangeAll_append rows_96 rows_108
  have h0_5 := rangeAll_append rows_120 rows_132
  have h0_6 := rangeAll_append rows_144 rows_156
  have h0_7 := rangeAll_append rows_168 rows_180
  have h0_8 := rangeAll_append rows_192 rows_204
  have h0_9 := rangeAll_append rows_216 rows_228
  have h0_10 := rangeAll_append rows_240 rows_252
  have h0_11 := rangeAll_append rows_264 rows_276
  have h0_12 := rangeAll_append rows_288 rows_300
  have h0_13 := rangeAll_append rows_312 rows_324
  have h0_14 := rangeAll_append rows_336 rows_348
  have h0_15 := rangeAll_append rows_360 rows_372
  have h0_16 := rangeAll_append rows_384 rows_396
  have h0_17 := rangeAll_append rows_408 rows_420
  have h0_18 := rangeAll_append rows_432 rows_444
  have h0_19 := rangeAll_append rows_456 rows_468
  have h0_20 := rangeAll_append rows_480 rows_492
  have h0_21 := rangeAll_append rows_504 rows_516
  have h0_22 := rangeAll_append rows_528 rows_540
  have h0_23 := rangeAll_append rows_552 rows_564
  have h0_24 := rangeAll_append rows_576 rows_588
  have h1_0 := rangeAll_append h0_0 h0_1
  have h1_1 := rangeAll_append h0_2 h0_3
  have h1_2 := rangeAll_append h0_4 h0_5
  have h1_3 := rangeAll_append h0_6 h0_7
  have h1_4 := rangeAll_append h0_8 h0_9
  have h1_5 := rangeAll_append h0_10 h0_11
  have h1_6 := rangeAll_append h0_12 h0_13
  have h1_7 := rangeAll_append h0_14 h0_15
  have h1_8 := rangeAll_append h0_16 h0_17
  have h1_9 := rangeAll_append h0_18 h0_19
  have h1_10 := rangeAll_append h0_20 h0_21
  have h1_11 := rangeAll_append h0_22 h0_23
  have h1_12 := rangeAll_append h0_24 rows_600
  have h2_0 := rangeAll_append h1_0 h1_1
  have h2_1 := rangeAll_append h1_2 h1_3
  have h2_2 := rangeAll_append h1_4 h1_5
  have h2_3 := rangeAll_append h1_6 h1_7
  have h2_4 := rangeAll_append h1_8 h1_9
  have h2_5 := rangeAll_append h1_10 h1_11
  have h3_0 := rangeAll_append h2_0 h2_1
  have h3_1 := rangeAll_append h2_2 h2_3
  have h3_2 := rangeAll_append h2_4 h2_5
  have h4_0 := rangeAll_append h3_0 h3_1
  have h4_1 := rangeAll_append h3_2 h1_12
  have h5_0 := rangeAll_append h4_0 h4_1
  intro a ha
  exact forall_of_rangeAll h5_0 ⟨a, by omega⟩

end NavierStokes.Nonuniqueness.Exact.Interaction
