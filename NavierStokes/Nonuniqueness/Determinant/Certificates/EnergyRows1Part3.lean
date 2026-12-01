/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.EnergyRows1
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Determinant.Data.EnergyRows1 -- shake: keep

/-!
# The stored angular rows of family 1, indices 90 to 119

Every stored row of family `1` in this range is its packed definition, every entry is at most
`2 ^ 72` in absolute value and the absolute values sum to at most `301 * 2 ^ 64`.
Written by `Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

set_option maxHeartbeats 1000000 in
-- `cega` charges the kernel evaluation of these rows to the declaration, about `2.5 * 10^5`.
/-- For energy family `1` and angular indices `90 ≤ l < 120`, the stored rows equal
`energyRowPack` with `601` slots of `496` bits at scale `2^64`. Every integer entry has absolute
value at most `2^72`, and their absolute values sum to at most `301 * 2^64`. -/
theorem energyRows1_check3 (j : Fin 30) :
    energyRows1At (90 + j) = energyRowPack 496 150 64 1 (90 + j) ∧
      energyRowBound 150 64 (2 ^ 72) (301 * 2 ^ 64) 1 (90 + j) = true := by
  revert j
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Determinant
