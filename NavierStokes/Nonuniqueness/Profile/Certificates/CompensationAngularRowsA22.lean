/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA22Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA22Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA22Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA22Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA22Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA22Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA22Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA22Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA22Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA22Block9
import CAS.Numerics.BinaryGridShards

/-!
# Angular second-moment rows: A22

All 45,000 exact source coefficients enter these 300 checked weighted row sums,
in ten blocks of thirty rows. The angular frequency is squared before taking the
row sum; the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-frequency moments of the source rows for A22. -/
def publishedCompensationAngularRowSumA22 (m : Fin 300) : ℚ :=
  ![publishedCompensationAngularRowBlockA22_0, publishedCompensationAngularRowBlockA22_1,
    publishedCompensationAngularRowBlockA22_2, publishedCompensationAngularRowBlockA22_3,
    publishedCompensationAngularRowBlockA22_4, publishedCompensationAngularRowBlockA22_5,
    publishedCompensationAngularRowBlockA22_6, publishedCompensationAngularRowBlockA22_7,
    publishedCompensationAngularRowBlockA22_8, publishedCompensationAngularRowBlockA22_9]
      ⟨m.val / 30, by have := m.isLt; omega⟩ ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩

-- Reindex the checked rows without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient
  publishedCompensationAngularRowBlockA22_0
  publishedCompensationAngularRowBlockA22_1
  publishedCompensationAngularRowBlockA22_2
  publishedCompensationAngularRowBlockA22_3
  publishedCompensationAngularRowBlockA22_4
  publishedCompensationAngularRowBlockA22_5
  publishedCompensationAngularRowBlockA22_6
  publishedCompensationAngularRowBlockA22_7
  publishedCompensationAngularRowBlockA22_8
  publishedCompensationAngularRowBlockA22_9

/-- Each A22 weighted row uses every exact source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A22 (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient 3 m l| *
      (compensationAngularFrequencyNat 3 l : ℚ) ^ 2) =
        publishedCompensationAngularRowSumA22 m := by
  fin_cases_blocks m 30 publishedCompensation_angular_row_sum_A22Block

end NavierStokes.SpectralProfile
