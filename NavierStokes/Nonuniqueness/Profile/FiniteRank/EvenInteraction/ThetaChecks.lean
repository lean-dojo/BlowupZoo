/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks00
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks01
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks02
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks03
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks04
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks05
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks06
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks07
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks08
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks09
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks10
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks11
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks12
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks13
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.ThetaChecks14

/-!
# The checks of all angular rows

The ranges of the angular row checks join to all `7 · 150` rows.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile

/-- All 1050 angular rows of the seven kinds on 613 θ nodes satisfy their slot and coefficient
budgets and the two-unit approximation test at scale `2^82`. -/
theorem thetaRows_check : ∀ i : Fin 1050, angularRowCheck 150 612 352 400 (2 ^ 230)
    (angularT (i / 150)) 82 233 (2 ^ 99) (i / 150) (i % 150)
    (thetaRow (i / 150) (i % 150)) thetaNodeRow = true := by
  have h0_0 := rangeAll_append thetaRows_range00 thetaRows_range01
  have h0_1 := rangeAll_append thetaRows_range02 thetaRows_range03
  have h0_2 := rangeAll_append thetaRows_range04 thetaRows_range05
  have h0_3 := rangeAll_append thetaRows_range06 thetaRows_range07
  have h0_4 := rangeAll_append thetaRows_range08 thetaRows_range09
  have h0_5 := rangeAll_append thetaRows_range10 thetaRows_range11
  have h0_6 := rangeAll_append thetaRows_range12 thetaRows_range13
  have h1_0 := rangeAll_append h0_0 h0_1
  have h1_1 := rangeAll_append h0_2 h0_3
  have h1_2 := rangeAll_append h0_4 h0_5
  have h1_3 := rangeAll_append h0_6 thetaRows_range14
  have h2_0 := rangeAll_append h1_0 h1_1
  have h2_1 := rangeAll_append h1_2 h1_3
  have h3_0 := rangeAll_append h2_0 h2_1
  exact forall_of_rangeAll h3_0

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
