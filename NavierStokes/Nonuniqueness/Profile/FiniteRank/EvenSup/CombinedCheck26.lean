/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.Combined

/-!
# The check of rows 288 to 299 of array 2 of the combined fields

Every stored row is the combination of the rows of the fields (kernel reduction).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

set_option maxRecDepth 100000 in
/-- For all 19 combined fields, stored rows `288 ≤ m < 300` of array `2` equal `supCombinedRow`, in
175-bit slots at scale `2^76`. -/
theorem supRows26_check : natAll 19 (fun k ↦ natAll 12 (fun i ↦
    Nat.beq (supRow k 2 (288 + i)) (supCombinedRow k 2 (288 + i)))) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
