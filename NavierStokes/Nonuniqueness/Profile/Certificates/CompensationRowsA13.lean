/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA13Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA13Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA13Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA13Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA13Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA13Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA13Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA13Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA13Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA13Block9
import CAS.Numerics.BinaryGridShards

/-!
# Exact compensation coefficient row sums: A13

Ten blocks of thirty rows check every generated exact dyadic row sum against the
full decoded source row. The fourth frequency moment is bounded using these row
sums. No floating-point computation occurs in the proofs.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact absolute coefficient row sums for the A13 entry. -/
def publishedCompensationRowSumA13 (m : Fin 300) : ℚ :=
  ![publishedCompensationRowBlockA13_0, publishedCompensationRowBlockA13_1,
    publishedCompensationRowBlockA13_2, publishedCompensationRowBlockA13_3,
    publishedCompensationRowBlockA13_4, publishedCompensationRowBlockA13_5,
    publishedCompensationRowBlockA13_6, publishedCompensationRowBlockA13_7,
    publishedCompensationRowBlockA13_8, publishedCompensationRowBlockA13_9]
      ⟨m.val / 30, by have := m.isLt; omega⟩ ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩

-- Reindex the checked rows without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient
  publishedCompensationRowBlockA13_0
  publishedCompensationRowBlockA13_1
  publishedCompensationRowBlockA13_2
  publishedCompensationRowBlockA13_3
  publishedCompensationRowBlockA13_4
  publishedCompensationRowBlockA13_5
  publishedCompensationRowBlockA13_6
  publishedCompensationRowBlockA13_7
  publishedCompensationRowBlockA13_8
  publishedCompensationRowBlockA13_9

/-- Every A13 row sum agrees exactly with the full decoded source row. -/
theorem publishedCompensation_row_sum_A13 (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient 2 m l|) =
      publishedCompensationRowSumA13 m := by
  fin_cases_blocks m 30 publishedCompensation_row_sum_A13Block

end NavierStokes.SpectralProfile
