/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA22Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA22Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA22Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA22Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA22Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA22Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA22Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA22Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA22Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA22Block9
import CAS.Numerics.BinaryGridShards

/-!
# Exact compensation coefficient row sums: A22

Ten blocks of thirty rows check every generated exact dyadic row sum against the
full decoded source row. The fourth frequency moment is bounded using these row
sums. No floating-point computation occurs in the proofs.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact absolute coefficient row sums for the A22 entry. -/
def publishedCompensationRowSumA22 (m : Fin 300) : ℚ :=
  ![publishedCompensationRowBlockA22_0, publishedCompensationRowBlockA22_1,
    publishedCompensationRowBlockA22_2, publishedCompensationRowBlockA22_3,
    publishedCompensationRowBlockA22_4, publishedCompensationRowBlockA22_5,
    publishedCompensationRowBlockA22_6, publishedCompensationRowBlockA22_7,
    publishedCompensationRowBlockA22_8, publishedCompensationRowBlockA22_9]
      ⟨m.val / 30, by have := m.isLt; omega⟩ ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩

-- Reindex the checked rows without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient
  publishedCompensationRowBlockA22_0
  publishedCompensationRowBlockA22_1
  publishedCompensationRowBlockA22_2
  publishedCompensationRowBlockA22_3
  publishedCompensationRowBlockA22_4
  publishedCompensationRowBlockA22_5
  publishedCompensationRowBlockA22_6
  publishedCompensationRowBlockA22_7
  publishedCompensationRowBlockA22_8
  publishedCompensationRowBlockA22_9

/-- Every A22 row sum agrees exactly with the full decoded source row. -/
theorem publishedCompensation_row_sum_A22 (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient 3 m l|) =
      publishedCompensationRowSumA22 m := by
  fin_cases_blocks m 30 publishedCompensation_row_sum_A22Block

end NavierStokes.SpectralProfile
