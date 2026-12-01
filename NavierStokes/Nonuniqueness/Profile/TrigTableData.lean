/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.TrigTableWords

/-!
# Stored sine and cosine tables of the profile certificates

These tables give the trigonometric basis of the profile on uniform grids. On the grid of
spacing `π / (2 N)` the phase of frequency `n` at node `j` is the table index `n j` modulo `4 N`,
so one table of `4 N + 1` entries serves every basis function.
Each table stores `2 ^ 62` times cosine and sine, rounded as in `trigTable`.
An entry is two 64-bit words, cosine then sine, each holding the integer plus `2 ^ 63`: the
words are offset integers, not binary64 encodings, and `binary64_words%` only packs them into
a lookup tree. The files are written by the generator in `Computation/Trig`, with their
hashes in `Data/Trig/provenance.json`; the modules `Certificates.TrigTable*` check every entry
against the computed table.

* `N = 606`: the nodes `j π / 1212` in `β` of the exact rule for the stationary residual of
  a candidate with `M = 300` radial modes. The rule has `2 M + 6` intervals in `β`, so that it
  integrates the square of the residual, of degree `4 M + 10` in `β`, exactly.
* `N = 2406`: the nodes `j π / 4812` in `β` of the same rule for `M = 1200`.
* `N = 612`: the nodes `j π / 1224` in `θ` of the same rule, for `L = 150` angular modes.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The stored values of `trigTable 606 62`. -/
def trigTableWords606 : Binary64WordTree (2 * (4 * 606 + 1)) :=
  binary64_words% (include_str "Data/Trig/trig-pi-606.hex")

/-- The stored values of `trigTable 612 62`. -/
def trigTableWords612 : Binary64WordTree (2 * (4 * 612 + 1)) :=
  binary64_words% (include_str "Data/Trig/trig-pi-612.hex")

/-- The stored values of `trigTable 2406 62`. -/
def trigTableWords2406 : Binary64WordTree (2 * (4 * 2406 + 1)) :=
  binary64_words% (include_str "Data/Trig/trig-pi-2406.hex")

end NavierStokes.SpectralProfile
