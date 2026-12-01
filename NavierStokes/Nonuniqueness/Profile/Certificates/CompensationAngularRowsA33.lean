/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA33Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA33Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA33Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA33Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA33Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA33Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA33Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA33Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA33Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA33Block9
import CAS.Numerics.BinaryGridShards

/-!
# Angular second-moment rows: A33

All 45,000 exact source coefficients enter these 300 checked weighted row sums,
in ten blocks of thirty rows. The angular frequency is squared before taking the
row sum; the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-frequency moments of the source rows for A33. -/
def publishedCompensationAngularRowSumA33 (m : Fin 300) : ℚ :=
  ![publishedCompensationAngularRowBlockA33_0, publishedCompensationAngularRowBlockA33_1,
    publishedCompensationAngularRowBlockA33_2, publishedCompensationAngularRowBlockA33_3,
    publishedCompensationAngularRowBlockA33_4, publishedCompensationAngularRowBlockA33_5,
    publishedCompensationAngularRowBlockA33_6, publishedCompensationAngularRowBlockA33_7,
    publishedCompensationAngularRowBlockA33_8, publishedCompensationAngularRowBlockA33_9]
      ⟨m.val / 30, by have := m.isLt; omega⟩ ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩

-- Reindex the checked rows without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient
  publishedCompensationAngularRowBlockA33_0
  publishedCompensationAngularRowBlockA33_1
  publishedCompensationAngularRowBlockA33_2
  publishedCompensationAngularRowBlockA33_3
  publishedCompensationAngularRowBlockA33_4
  publishedCompensationAngularRowBlockA33_5
  publishedCompensationAngularRowBlockA33_6
  publishedCompensationAngularRowBlockA33_7
  publishedCompensationAngularRowBlockA33_8
  publishedCompensationAngularRowBlockA33_9

/-- Each A33 weighted row uses every exact source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A33 (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient 5 m l| *
      (compensationAngularFrequencyNat 5 l : ℚ) ^ 2) =
        publishedCompensationAngularRowSumA33 m := by
  fin_cases_blocks m 30 publishedCompensation_angular_row_sum_A33Block

end NavierStokes.SpectralProfile
