/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA23Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA23Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA23Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA23Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA23Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA23Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA23Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA23Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA23Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA23Block9
import CAS.Numerics.BinaryGridShards

/-!
# Exact compensation coefficient row sums: A23

Ten blocks of thirty rows check every generated exact dyadic row sum against the
full decoded source row. The fourth frequency moment is bounded using these row
sums. No floating-point computation occurs in the proofs.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact absolute coefficient row sums for the A23 entry. -/
def publishedCompensationRowSumA23 (m : Fin 300) : ℚ :=
  ![publishedCompensationRowBlockA23_0, publishedCompensationRowBlockA23_1,
    publishedCompensationRowBlockA23_2, publishedCompensationRowBlockA23_3,
    publishedCompensationRowBlockA23_4, publishedCompensationRowBlockA23_5,
    publishedCompensationRowBlockA23_6, publishedCompensationRowBlockA23_7,
    publishedCompensationRowBlockA23_8, publishedCompensationRowBlockA23_9]
      ⟨m.val / 30, by have := m.isLt; omega⟩ ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩

-- Reindex the checked rows without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient
  publishedCompensationRowBlockA23_0
  publishedCompensationRowBlockA23_1
  publishedCompensationRowBlockA23_2
  publishedCompensationRowBlockA23_3
  publishedCompensationRowBlockA23_4
  publishedCompensationRowBlockA23_5
  publishedCompensationRowBlockA23_6
  publishedCompensationRowBlockA23_7
  publishedCompensationRowBlockA23_8
  publishedCompensationRowBlockA23_9

/-- Every A23 row sum agrees exactly with the full decoded source row. -/
theorem publishedCompensation_row_sum_A23 (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient 4 m l|) =
      publishedCompensationRowSumA23 m := by
  fin_cases_blocks m 30 publishedCompensation_row_sum_A23Block

end NavierStokes.SpectralProfile
