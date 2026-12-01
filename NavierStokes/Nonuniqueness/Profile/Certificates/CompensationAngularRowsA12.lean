/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA12Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA12Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA12Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA12Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA12Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA12Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA12Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA12Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA12Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA12Block9
import CAS.Numerics.BinaryGridShards

/-!
# Angular second-moment rows: A12

All 45,000 exact source coefficients enter these 300 checked weighted row sums,
in ten blocks of thirty rows. The angular frequency is squared before taking the
row sum; the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-frequency moments of the source rows for A12. -/
def publishedCompensationAngularRowSumA12 (m : Fin 300) : ℚ :=
  ![publishedCompensationAngularRowBlockA12_0, publishedCompensationAngularRowBlockA12_1,
    publishedCompensationAngularRowBlockA12_2, publishedCompensationAngularRowBlockA12_3,
    publishedCompensationAngularRowBlockA12_4, publishedCompensationAngularRowBlockA12_5,
    publishedCompensationAngularRowBlockA12_6, publishedCompensationAngularRowBlockA12_7,
    publishedCompensationAngularRowBlockA12_8, publishedCompensationAngularRowBlockA12_9]
      ⟨m.val / 30, by have := m.isLt; omega⟩ ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩

-- Reindex the checked rows without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient
  publishedCompensationAngularRowBlockA12_0
  publishedCompensationAngularRowBlockA12_1
  publishedCompensationAngularRowBlockA12_2
  publishedCompensationAngularRowBlockA12_3
  publishedCompensationAngularRowBlockA12_4
  publishedCompensationAngularRowBlockA12_5
  publishedCompensationAngularRowBlockA12_6
  publishedCompensationAngularRowBlockA12_7
  publishedCompensationAngularRowBlockA12_8
  publishedCompensationAngularRowBlockA12_9

/-- Each A12 weighted row uses every exact source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A12 (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient 1 m l| *
      (compensationAngularFrequencyNat 1 l : ℚ) ^ 2) =
        publishedCompensationAngularRowSumA12 m := by
  fin_cases_blocks m 30 publishedCompensation_angular_row_sum_A12Block

end NavierStokes.SpectralProfile
