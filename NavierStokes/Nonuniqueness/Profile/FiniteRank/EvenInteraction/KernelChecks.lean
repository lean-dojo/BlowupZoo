/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Kernel

/-!
# The data rows and the moment row of the even interaction program

Every data row of the literals is the row `evenCat` of the wide rows (`evenCatLit0_check`,
`evenCatLit1_check`, `evenCatLit2_check`), and the moment literal is the packed moment row
(`evenMomentLit_check`), all by `decide +kernel`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- All 300 literal radial program rows equal the concatenated rows of the 19 stored fields. -/
theorem evenCatLit0_check : ∀ m < 300, evenKernel.data 0 m = evenCat 0 m := by
  decide +kernel

/-- All 301 literal polar program rows equal the concatenated rows of the 19 stored fields. -/
theorem evenCatLit1_check : ∀ m < 301, evenKernel.data 1 m = evenCat 1 m := by
  decide +kernel

/-- All 300 literal swirl program rows equal the concatenated rows of the 19 stored fields. -/
theorem evenCatLit2_check : ∀ m < 300, evenKernel.data 2 m = evenCat 2 m := by
  decide +kernel

/-- The literal moment row equals the packed Laurent moments at scale `2^100` over the full
`2 * qp - 1` window. -/
theorem evenMomentLit_check :
    evenKernel.moment = packSlots evenKernel.Wp (2 * evenKernel.qp - 1)
      (laurentMoment 100 evenKernel.qp) := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
