/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.TrigTableWords

/-!
# The stored table at the `β` nodes of the odd-field energy rules

The odd fields of the determinant route (`300 × 150` coefficients) pair their energies with the
trapezoid rule on the nodes `j π / 608`, `j ≤ 304`, exact since the weighted derivative tables
have degree `2M + 6 = 606 < 608` in `β` (`gradientNodeSum_eq_laurentGram`). The table
`trigTableWords304` stores `trigTable 304 62`, written by the generator in `Computation/Trig`
(`Data/Trig/trig-pi-304.hex`, hash in `Data/Trig/provenance.json`): entry `k` holds `2 ^ 62`
times the cosine and sine of `k π / 608`, so the phase of frequency `n` at node `j` is entry
`n j mod 1216`. `TrigTableLiteral304` names its packed literal and `Certificates.TrigTable304`
checks every entry.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The stored values of `trigTable 304 62`. -/
def trigTableWords304 : Binary64WordTree (2 * (4 * 304 + 1)) :=
  binary64_words% (include_str "Data/Trig/trig-pi-304.hex")

end NavierStokes.SpectralProfile
