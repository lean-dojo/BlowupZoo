/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.MagnitudeSums
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.Tactic

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.EvenResidual.MagnitudeSums -- shake: keep

/-!
# The absolute sums of the family rows of the even kernel

The sums of the absolute rounded integers of the rows of the 12 kernel families (`evFamAbsLit`),
computed during elaboration, and their check against the stored rows, family by family, with
`cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

/-- The sums of the absolute rounded integers of the family rows, slot `150 f + l`. -/
def evFamAbsLit : ℕ := nat_literal% evFamAbsPack

/-- For each of the twelve even kernel families, all 150 unsigned 128-bit literal slots reproduce
the compact-row sums of absolute rounded coefficients checked by `evFamCheck`. -/
theorem evFamAbsLit_check : ∀ f : Fin 12, evFamCheck evFamAbsLit f = true := by
  cega [fast, batch := 3]

end NavierStokes.Nonuniqueness.EvenResidual
