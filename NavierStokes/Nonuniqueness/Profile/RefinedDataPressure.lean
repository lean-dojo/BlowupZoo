/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.PackedSlots

/-!
# Pressure words of the refined candidate

The pressure frequency coefficients of the refined stationary candidate, with `1200` radial and
`150` angular modes, as binary64 words in row-major order: once as a flat word tree
(`refinedPressureWords`, read by the candidate) and once in rows of `150` words
(`refinedPressureWordRows`), so that one lookup returns a whole radial row. Both are built from the
same hexadecimal file and hold the same words (`refinedPressureWords_get`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Row-major binary64 words of the refined pressure frequency coefficients. -/
def refinedPressureWords : Binary64WordTree (1200 * 150) :=
  binary64_words% (include_str "../Computation/RefinedProfile/Data/p.hex")

/-- The refined pressure words, one row of `150` words per radial index. -/
def refinedPressureWordRows : Binary64WordTree 1200 :=
  binary64_word_rows% 150 (include_str "../Computation/RefinedProfile/Data/p.hex")

/-- Word `150 m + l` of the pressure table is word `l` of row `m`. -/
theorem refinedPressureWords_get (m : Fin 1200) (l : Fin 150) :
    refinedPressureWords.get ⟨150 * m.val + l.val, by omega⟩ =
      slot 64 l (refinedPressureWordRows.get m) := by
  delta refinedPressureWords refinedPressureWords._binary64Words_1
  rw [Binary64WordTree.get_ofPacked]
  delta refinedPressureWordRows
  rw [Binary64WordTree.get_ofPackedSlots, slot_slot_mul l.isLt]
  congr 1
  decide +kernel

end NavierStokes.SpectralProfile
