/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA11Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA11Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA11Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA11Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA11Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA11Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA11Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA11Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA11Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationAngularRowsA11Block9
import CAS.Numerics.BinaryGridShards

/-!
# Angular second-moment rows: A11

All 45,000 exact source coefficients enter these 300 checked weighted row sums,
in ten blocks of thirty rows. The angular frequency is squared before taking the
row sum; the radial frequency remains available for mixed derivative budgets.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact angular second-frequency moments of the source rows for A11. -/
def publishedCompensationAngularRowSumA11 (m : Fin 300) : ℚ :=
  ![publishedCompensationAngularRowBlockA11_0, publishedCompensationAngularRowBlockA11_1,
    publishedCompensationAngularRowBlockA11_2, publishedCompensationAngularRowBlockA11_3,
    publishedCompensationAngularRowBlockA11_4, publishedCompensationAngularRowBlockA11_5,
    publishedCompensationAngularRowBlockA11_6, publishedCompensationAngularRowBlockA11_7,
    publishedCompensationAngularRowBlockA11_8, publishedCompensationAngularRowBlockA11_9]
      ⟨m.val / 30, by have := m.isLt; omega⟩ ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩

-- Reindex the checked rows without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient
  publishedCompensationAngularRowBlockA11_0
  publishedCompensationAngularRowBlockA11_1
  publishedCompensationAngularRowBlockA11_2
  publishedCompensationAngularRowBlockA11_3
  publishedCompensationAngularRowBlockA11_4
  publishedCompensationAngularRowBlockA11_5
  publishedCompensationAngularRowBlockA11_6
  publishedCompensationAngularRowBlockA11_7
  publishedCompensationAngularRowBlockA11_8
  publishedCompensationAngularRowBlockA11_9

/-- Each A11 weighted row uses every exact source coefficient in that row. -/
theorem publishedCompensation_angular_row_sum_A11 (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient 0 m l| *
      (compensationAngularFrequencyNat 0 l : ℚ) ^ 2) =
        publishedCompensationAngularRowSumA11 m := by
  fin_cases_blocks m 30 publishedCompensation_angular_row_sum_A11Block

end NavierStokes.SpectralProfile
