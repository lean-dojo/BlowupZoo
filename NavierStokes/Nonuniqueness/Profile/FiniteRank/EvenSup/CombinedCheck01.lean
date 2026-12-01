/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.Combined

/-!
# The check of rows 48 to 95 of array 0 of the combined fields

Every stored row is the combination of the rows of the fields (kernel reduction).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

set_option maxRecDepth 100000 in
/-- For all 19 combined fields, stored rows `48 ≤ m < 96` of array `0` equal `supCombinedRow`, in
175-bit slots at scale `2^76`. -/
theorem supRows01_check : natAll 19 (fun k ↦ natAll 48 (fun i ↦
    Nat.beq (supRow k 0 (48 + i)) (supCombinedRow k 0 (48 + i)))) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
