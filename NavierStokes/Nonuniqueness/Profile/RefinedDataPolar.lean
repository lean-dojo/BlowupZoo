/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.PackedSlots

/-!
# Polar words of the refined candidate

The stored polar input of the refined stationary candidate: `1201 × 150` binary64 words in
row-major order, the polar overwrite of the radial words evaluated in binary64. The candidate
reconstructs its polar velocity exactly from the radial words; these words fill the stored polar
field of the coefficient structure.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Row-major binary64 words of the refined stored polar input. -/
def refinedPolarWords : Binary64WordTree (1201 * 150) :=
  binary64_words% (include_str "../Computation/RefinedProfile/Data/u2.hex")

end NavierStokes.SpectralProfile
