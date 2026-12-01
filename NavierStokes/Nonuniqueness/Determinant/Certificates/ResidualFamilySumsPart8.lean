/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilySumsData
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilySumsData -- shake: keep

/-!
# The absolute sums and the counts of the stored family rows, familys 16 and 17

The check of the stored literals in this range, with `cega [fast]`. Written by
`Computation/Determinant/kernel-split-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- For families `16 ≤ F < 18` and angular indices `l < 150`, slots `150 * F + l` of `resFamAbsLit`
and `resFamNnzLit` store the absolute sums of the rounded coefficient integers at scale `2^52` and
the counts of nonzero numerators, in 128 and 16 bits respectively. -/
theorem resFamLit_check_part8 : ∀ F : Fin 18, 16 ≤ F.val → F.val < 18 →
    resFamCheck resFamAbsLit resFamNnzLit F = true := by
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Determinant
