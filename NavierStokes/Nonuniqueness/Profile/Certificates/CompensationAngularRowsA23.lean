/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA23Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA23Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA23Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA23Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA23Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA23Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA23Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA23Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA23Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA23Block9
import CAS.Numerics.BinaryGridShards

/-!
# Angular second-moment rows: A23

All 45,000 exact source coefficients enter these 300 checked weighted row sums,
in ten blocks of thirty rows. The angular frequency is squared before taking the
row sum; the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-frequency moments of the source rows for A23. -/
def publishedCompensationAngularRowSumA23 (m : Fin 300) : ℚ :=
  ![publishedCompensationAngularRowBlockA23_0, publishedCompensationAngularRowBlockA23_1,
    publishedCompensationAngularRowBlockA23_2, publishedCompensationAngularRowBlockA23_3,
    publishedCompensationAngularRowBlockA23_4, publishedCompensationAngularRowBlockA23_5,
    publishedCompensationAngularRowBlockA23_6, publishedCompensationAngularRowBlockA23_7,
    publishedCompensationAngularRowBlockA23_8, publishedCompensationAngularRowBlockA23_9]
      ⟨m.val / 30, by have := m.isLt; omega⟩ ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩

-- Reindex the checked rows without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient
  publishedCompensationAngularRowBlockA23_0
  publishedCompensationAngularRowBlockA23_1
  publishedCompensationAngularRowBlockA23_2
  publishedCompensationAngularRowBlockA23_3
  publishedCompensationAngularRowBlockA23_4
  publishedCompensationAngularRowBlockA23_5
  publishedCompensationAngularRowBlockA23_6
  publishedCompensationAngularRowBlockA23_7
  publishedCompensationAngularRowBlockA23_8
  publishedCompensationAngularRowBlockA23_9

/-- Each A23 weighted row uses every exact source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A23 (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient 4 m l| *
      (compensationAngularFrequencyNat 4 l : ℚ) ^ 2) =
        publishedCompensationAngularRowSumA23 m := by
  fin_cases_blocks m 30 publishedCompensation_angular_row_sum_A23Block

end NavierStokes.SpectralProfile
