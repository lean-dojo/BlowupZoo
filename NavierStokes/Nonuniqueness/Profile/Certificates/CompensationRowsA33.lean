/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA33Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA33Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA33Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA33Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA33Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA33Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA33Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA33Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA33Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA33Block9
import CAS.Numerics.BinaryGridShards

/-!
# Exact compensation coefficient row sums: A33

Ten blocks of thirty rows check every generated exact dyadic row sum against the
full decoded source row. The fourth frequency moment is bounded using these row
sums. No floating-point computation occurs in the proofs.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact absolute coefficient row sums for the A33 entry. -/
def publishedCompensationRowSumA33 (m : Fin 300) : ℚ :=
  ![publishedCompensationRowBlockA33_0, publishedCompensationRowBlockA33_1,
    publishedCompensationRowBlockA33_2, publishedCompensationRowBlockA33_3,
    publishedCompensationRowBlockA33_4, publishedCompensationRowBlockA33_5,
    publishedCompensationRowBlockA33_6, publishedCompensationRowBlockA33_7,
    publishedCompensationRowBlockA33_8, publishedCompensationRowBlockA33_9]
      ⟨m.val / 30, by have := m.isLt; omega⟩ ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩

-- Reindex the checked rows without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient
  publishedCompensationRowBlockA33_0
  publishedCompensationRowBlockA33_1
  publishedCompensationRowBlockA33_2
  publishedCompensationRowBlockA33_3
  publishedCompensationRowBlockA33_4
  publishedCompensationRowBlockA33_5
  publishedCompensationRowBlockA33_6
  publishedCompensationRowBlockA33_7
  publishedCompensationRowBlockA33_8
  publishedCompensationRowBlockA33_9

/-- Every A33 row sum agrees exactly with the full decoded source row. -/
theorem publishedCompensation_row_sum_A33 (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient 5 m l|) =
      publishedCompensationRowSumA33 m := by
  fin_cases_blocks m 30 publishedCompensation_row_sum_A33Block

end NavierStokes.SpectralProfile
