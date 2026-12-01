/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.EnergyRows0
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Determinant.Data.EnergyRows0 -- shake: keep

/-!
# The stored angular rows of family 0, indices 120 to 149

Every stored row of family `0` in this range is its packed definition, every entry is at most
`2 ^ 72` in absolute value and the absolute values sum to at most `301 * 2 ^ 64`.
Written by `Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- For energy family `0` and angular indices `120 ≤ l < 150`, the stored rows equal
`energyRowPack` with `601` slots of `496` bits at scale `2^64`. Every integer entry has absolute
value at most `2^72`, and their absolute values sum to at most `301 * 2^64`. -/
theorem energyRows0_check4 (j : Fin 30) :
    energyRows0At (120 + j) = energyRowPack 496 150 64 0 (120 + j) ∧
      energyRowBound 150 64 (2 ^ 72) (301 * 2 ^ 64) 0 (120 + j) = true := by
  revert j
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Determinant
