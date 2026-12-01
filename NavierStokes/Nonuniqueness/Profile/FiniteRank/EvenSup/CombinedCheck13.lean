/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.Combined

/-!
# The check of rows 144 to 191 of array 1 of the combined fields

Every stored row is the combination of the rows of the fields (kernel reduction).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

set_option maxRecDepth 100000 in
/-- For all 19 combined fields, stored rows `144 ≤ m < 192` of array `1` equal `supCombinedRow`, in
175-bit slots at scale `2^76`. -/
theorem supRows13_check : natAll 19 (fun k ↦ natAll 48 (fun i ↦
    Nat.beq (supRow k 1 (144 + i)) (supCombinedRow k 1 (144 + i)))) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
