/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.TrigTableWords

/-!
# The stored table at the `β` nodes of the odd-field residual rules

The odd fields of the determinant route (`300 × 150` coefficients on the `M = 1200` candidate) pair
their residuals with the trapezoid rule and the cosine-weighted sine rule on the nodes `j π / 3612`,
`j ≤ 1806`. The table `trigTableWords1806` stores `trigTable 1806 62`, written by the generator in
`Computation/Trig` (`Data/Trig/trig-pi-1806.hex`, hash in `Data/Trig/provenance.json`): entry `k`
holds `2 ^ 62` times the cosine and sine of `k π / 3612`, so the phase of frequency `n` at node `j`
is entry `n j mod 7224`. `TrigTableLiteral1806` names its packed literal and
`Certificates.TrigTable1806` checks every entry.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The stored values of `trigTable 1806 62`. -/
def trigTableWords1806 : Binary64WordTree (2 * (4 * 1806 + 1)) :=
  binary64_words% (include_str "Data/Trig/trig-pi-1806.hex")

end NavierStokes.SpectralProfile
