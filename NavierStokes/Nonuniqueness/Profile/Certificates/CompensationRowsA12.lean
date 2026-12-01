/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA12Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA12Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA12Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA12Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA12Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA12Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA12Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA12Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA12Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA12Block9
import CAS.Numerics.BinaryGridShards

/-!
# Exact compensation coefficient row sums: A12

Ten blocks of thirty rows check every generated exact dyadic row sum against the
full decoded source row. The fourth frequency moment is bounded using these row
sums. No floating-point computation occurs in the proofs.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact absolute coefficient row sums for the A12 entry. -/
def publishedCompensationRowSumA12 (m : Fin 300) : ℚ :=
  ![publishedCompensationRowBlockA12_0, publishedCompensationRowBlockA12_1,
    publishedCompensationRowBlockA12_2, publishedCompensationRowBlockA12_3,
    publishedCompensationRowBlockA12_4, publishedCompensationRowBlockA12_5,
    publishedCompensationRowBlockA12_6, publishedCompensationRowBlockA12_7,
    publishedCompensationRowBlockA12_8, publishedCompensationRowBlockA12_9]
      ⟨m.val / 30, by have := m.isLt; omega⟩ ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩

-- Reindex the checked rows without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient
  publishedCompensationRowBlockA12_0
  publishedCompensationRowBlockA12_1
  publishedCompensationRowBlockA12_2
  publishedCompensationRowBlockA12_3
  publishedCompensationRowBlockA12_4
  publishedCompensationRowBlockA12_5
  publishedCompensationRowBlockA12_6
  publishedCompensationRowBlockA12_7
  publishedCompensationRowBlockA12_8
  publishedCompensationRowBlockA12_9

/-- Every A12 row sum agrees exactly with the full decoded source row. -/
theorem publishedCompensation_row_sum_A12 (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient 1 m l|) =
      publishedCompensationRowSumA12 m := by
  fin_cases_blocks m 30 publishedCompensation_row_sum_A12Block

end NavierStokes.SpectralProfile
