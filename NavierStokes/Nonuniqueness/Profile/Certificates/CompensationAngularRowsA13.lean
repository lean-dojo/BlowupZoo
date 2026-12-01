/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA13Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA13Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA13Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA13Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA13Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA13Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA13Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA13Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA13Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA13Block9
import CAS.Numerics.BinaryGridShards

/-!
# Angular second-moment rows: A13

All 45,000 exact source coefficients enter these 300 checked weighted row sums,
in ten blocks of thirty rows. The angular frequency is squared before taking the
row sum; the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-frequency moments of the source rows for A13. -/
def publishedCompensationAngularRowSumA13 (m : Fin 300) : ℚ :=
  ![publishedCompensationAngularRowBlockA13_0, publishedCompensationAngularRowBlockA13_1,
    publishedCompensationAngularRowBlockA13_2, publishedCompensationAngularRowBlockA13_3,
    publishedCompensationAngularRowBlockA13_4, publishedCompensationAngularRowBlockA13_5,
    publishedCompensationAngularRowBlockA13_6, publishedCompensationAngularRowBlockA13_7,
    publishedCompensationAngularRowBlockA13_8, publishedCompensationAngularRowBlockA13_9]
      ⟨m.val / 30, by have := m.isLt; omega⟩ ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩

-- Reindex the checked rows without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient
  publishedCompensationAngularRowBlockA13_0
  publishedCompensationAngularRowBlockA13_1
  publishedCompensationAngularRowBlockA13_2
  publishedCompensationAngularRowBlockA13_3
  publishedCompensationAngularRowBlockA13_4
  publishedCompensationAngularRowBlockA13_5
  publishedCompensationAngularRowBlockA13_6
  publishedCompensationAngularRowBlockA13_7
  publishedCompensationAngularRowBlockA13_8
  publishedCompensationAngularRowBlockA13_9

/-- Each A13 weighted row uses every exact source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A13 (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient 2 m l| *
      (compensationAngularFrequencyNat 2 l : ℚ) ^ 2) =
        publishedCompensationAngularRowSumA13 m := by
  fin_cases_blocks m 30 publishedCompensation_angular_row_sum_A13Block

end NavierStokes.SpectralProfile
