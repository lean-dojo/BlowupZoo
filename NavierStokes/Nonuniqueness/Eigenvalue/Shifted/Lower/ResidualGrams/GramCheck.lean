/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualGrams.Centers
public import CAS.Numerics.Tactic

/-!
# The Gram enclosures of the lower family

Every Gram center encloses its kernel sum to `2^-49`, as a rational inequality with
`π ∈ [piLower, piUpper]`, checked with `cega`. Written by `Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open Determinant (gramEntryOk defEntryOk defAbsOk gramTotal gramBlockV gramBlockP
  gramBlockX gramBlockEP gramBlockEX gramBlockQ gramBlockEQ gramBlockRP pairSlot gramRad defRad)

/-- The Gram enclosures pass their rational checks. -/
theorem gramEntries_check : ∀ p : Fin 625, (p : ℕ) % 25 ≤ p / 25 →
    gramEntryOk (gramTotal gramBlockLitN fun l ↦ gramBlockV l (p % 25) (p / 25))
      (gramTotal gramBlockLitN fun l ↦ gramBlockP l (p % 25) (p / 25))
      (gramTotal gramBlockLitN fun l ↦ gramBlockX l (p % 25) (p / 25))
      (gramTotal gramBlockLitN fun l ↦ gramBlockEP l (p % 25) (p / 25))
      (gramTotal gramBlockLitN fun l ↦ gramBlockEX l (p % 25) (p / 25))
      (signedSlot 128 (pairSlot (p % 25) (p / 25)) gramCenterLit) gramRad = true := by
  cega [batch := 25]

end NavierStokes.Nonuniqueness.Shifted.Lower
