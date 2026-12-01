/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams.Centers
public import CAS.Numerics.Tactic

/-!
# The defect enclosures of the upper family

Every defect center and absolute defect bound encloses its kernel sum to `2^-49`, as a rational
inequality with `π ∈ [piLower, piUpper]`, checked with `cega`. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open Determinant (gramEntryOk defEntryOk defAbsOk gramTotal gramBlockV gramBlockP
  gramBlockX gramBlockEP gramBlockEX gramBlockQ gramBlockEQ gramBlockRP pairSlot gramRad defRad)

/-- The defect enclosures and the absolute defect bounds pass their rational checks. -/
theorem defEntries_check : ∀ a : Fin 25,
    defEntryOk (gramTotal gramBlockLitN fun l ↦ gramBlockP l a a)
      (gramTotal gramBlockLitN fun l ↦ gramBlockQ l a)
      (gramTotal gramBlockLitN fun l ↦ gramBlockEP l a a)
      (gramTotal gramBlockLitN fun l ↦ gramBlockEQ l a) (signedSlot 128 a defCenterLit) defRad =
        true ∧
    defAbsOk (gramTotal gramBlockLitN fun l ↦ gramBlockRP l a)
      (signedSlot 128 (25 + a) defCenterLit) = true := by
  cega [batch := 5]

end NavierStokes.Nonuniqueness.Shifted.Upper
