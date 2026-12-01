/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualMagnitudeSums
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Determinant.ResidualMagnitudeSums -- shake: keep

/-!
# The absolute sums and the counts of the stored family rows: the stored literals

The sums of the absolute rounded integers of the 18 stored families (`resFamAbsLit`) and the counts
of their nonzero numerators (`resFamNnzLit`), computed during elaboration, and their check against
the stored rows and the numerators, family by family, with `cega [fast]`. The checks are in
`ResidualFamilySumsPart*` and are collected in `ResidualFamilySums`. Written by
`Computation/Determinant/kernel-split-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The sums of the absolute rounded integers of the family rows, slot `150 F + l`. -/
def resFamAbsLit : ℕ := nat_literal% resFamAbsPack

/-- The counts of the nonzero numerators of the family rows, slot `150 F + l`. -/
def resFamNnzLit : ℕ := nat_literal% resFamNnzPack

end NavierStokes.Nonuniqueness.Determinant
