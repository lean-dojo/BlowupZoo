/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide00
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil00
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide01
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil01
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide02
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil02
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide03
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil03
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide04
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil04
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide05
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil05
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide06
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil06
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide07
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil07
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide08
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil08
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide09
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil09
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide10
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil10
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide11
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil11
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide12
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil12
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide13
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil13
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide14
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil14
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide15
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil15
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide16
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil16
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldWide17
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.FieldStencil17

/-!
# The data rows of the November even inverse fields are their coefficients

## Motivation

Do the rows that the interaction program reads belong to the fields `Φ_j` of the authors' files?

## The idea

For each of the 18 fields two kernel checks have passed: the radial and swirl rows hold the exact
numerators of the stored words, and the polar rows are the stencil of the radial rows. Together they
are the hypothesis `FieldRows` of level 8's interaction certificate, for the field
`November.rawInverseEven j`.

## Main results

* `fieldRows` (one example, the 18 fields of the November data): `FieldRows` on the grid
  `2^103`, in slots of 186 bits, with the bound `dataBound`.
* `coeffSum`: the weighted coefficient sums are at most `coeffBound`.

## Relations

The general step is `fieldRows_decaying` of `WordRows.lean`, which is level 8's
`FiniteRank.fieldRows_storedEvenField` for tables of binary64 words.

## What stays open

Nothing beyond these two facts. Written by `Computation/Exact/generate-interaction.py`; do not edit.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

open CAS.Numerics NavierStokes.Nonuniqueness.Exact NavierStokes.Nonuniqueness.FiniteRank

/-- Every even inverse field of the November data is represented by its radial, polar and swirl rows
on the grid `2^103`, in 186-bit slots with absolute numerator bound `dataBound`. -/
theorem fieldRows (j : Fin 18) :
    FieldRows (November.rawInverseEven j) 103 186 dataBound (rad j) (pol j) (sw j) := by
  fin_cases j
  · exact fieldRows_decaying fieldWords_check00 fieldRows_check00
  · exact fieldRows_decaying fieldWords_check01 fieldRows_check01
  · exact fieldRows_decaying fieldWords_check02 fieldRows_check02
  · exact fieldRows_decaying fieldWords_check03 fieldRows_check03
  · exact fieldRows_decaying fieldWords_check04 fieldRows_check04
  · exact fieldRows_decaying fieldWords_check05 fieldRows_check05
  · exact fieldRows_decaying fieldWords_check06 fieldRows_check06
  · exact fieldRows_decaying fieldWords_check07 fieldRows_check07
  · exact fieldRows_decaying fieldWords_check08 fieldRows_check08
  · exact fieldRows_decaying fieldWords_check09 fieldRows_check09
  · exact fieldRows_decaying fieldWords_check10 fieldRows_check10
  · exact fieldRows_decaying fieldWords_check11 fieldRows_check11
  · exact fieldRows_decaying fieldWords_check12 fieldRows_check12
  · exact fieldRows_decaying fieldWords_check13 fieldRows_check13
  · exact fieldRows_decaying fieldWords_check14 fieldRows_check14
  · exact fieldRows_decaying fieldWords_check15 fieldRows_check15
  · exact fieldRows_decaying fieldWords_check16 fieldRows_check16
  · exact fieldRows_decaying fieldWords_check17 fieldRows_check17

/-- Every even inverse field of the November data has radial, polar and swirl weighted absolute
numerator sums at most `coeffBound`, with the weights `2m + 2`. -/
theorem coeffSum (j : Fin 18) :
    coeffSumCheck 300 150 186 coeffBound (rad j) (pol j) (sw j) = true := by
  fin_cases j
  · exact coeffSum_check00
  · exact coeffSum_check01
  · exact coeffSum_check02
  · exact coeffSum_check03
  · exact coeffSum_check04
  · exact coeffSum_check05
  · exact coeffSum_check06
  · exact coeffSum_check07
  · exact coeffSum_check08
  · exact coeffSum_check09
  · exact coeffSum_check10
  · exact coeffSum_check11
  · exact coeffSum_check12
  · exact coeffSum_check13
  · exact coeffSum_check14
  · exact coeffSum_check15
  · exact coeffSum_check16
  · exact coeffSum_check17

end NavierStokes.Nonuniqueness.Exact.Interaction
