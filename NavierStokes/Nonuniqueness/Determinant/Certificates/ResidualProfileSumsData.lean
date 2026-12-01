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
# The weighted absolute columns of the profile data: the stored literal

The weighted absolute columns of the three profile data sources, computed during elaboration
(`resProfLit`), and their check against the stored rows, source by source, with `cega [fast]`. The
checks are in `ResidualProfileSumsPart*` and are collected in `ResidualProfileSums`. Written by
`Computation/Determinant/kernel-split-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The weighted absolute columns of the profile data sources. -/
def resProfLit : ℕ := nat_literal% resProfPack

end NavierStokes.Nonuniqueness.Determinant
