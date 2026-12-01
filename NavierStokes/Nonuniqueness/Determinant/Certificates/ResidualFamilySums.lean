/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilySumsPart0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilySumsPart1
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilySumsPart2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilySumsPart3
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilySumsPart4
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilySumsPart5
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilySumsPart6
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilySumsPart7
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualFamilySumsPart8

/-!
# The absolute sums and the counts of the stored family rows

The sums of the absolute rounded integers of the 18 stored families (`resFamAbsLit`) and the counts
of their nonzero numerators (`resFamNnzLit`), computed during elaboration, and their check against
the stored rows and the numerators, family by family, with `cega [fast]`. The kernel checks them in
9 ranges of familys (`ResidualFamilySumsPart*`). Written by
`Computation/Determinant/kernel-split-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- For families `0 ≤ F < 18` and angular indices `l < 150`, slots `150 * F + l` of `resFamAbsLit`
and `resFamNnzLit` store the absolute sums of the rounded coefficient integers at scale `2^52` and
the counts of nonzero numerators, in 128 and 16 bits respectively. -/
theorem resFamLit_check : ∀ F : Fin 18, resFamCheck resFamAbsLit resFamNnzLit F = true := by
  intro F
  by_cases h0 : F.val < 2
  · exact resFamLit_check_part0 F (by omega) h0
  by_cases h1 : F.val < 4
  · exact resFamLit_check_part1 F (by omega) h1
  by_cases h2 : F.val < 6
  · exact resFamLit_check_part2 F (by omega) h2
  by_cases h3 : F.val < 8
  · exact resFamLit_check_part3 F (by omega) h3
  by_cases h4 : F.val < 10
  · exact resFamLit_check_part4 F (by omega) h4
  by_cases h5 : F.val < 12
  · exact resFamLit_check_part5 F (by omega) h5
  by_cases h6 : F.val < 14
  · exact resFamLit_check_part6 F (by omega) h6
  by_cases h7 : F.val < 16
  · exact resFamLit_check_part7 F (by omega) h7
  · exact resFamLit_check_part8 F (by omega) (by omega)

end NavierStokes.Nonuniqueness.Determinant
