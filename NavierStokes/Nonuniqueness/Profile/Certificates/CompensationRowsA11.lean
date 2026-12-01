/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA11Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA11Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA11Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA11Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA11Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA11Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA11Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA11Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA11Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRowsA11Block9
import CAS.Numerics.BinaryGridShards

/-!
# Exact compensation coefficient row sums: A11

Ten blocks of thirty rows check every generated exact dyadic row sum against the
full decoded source row. The fourth frequency moment is bounded using these row
sums. No floating-point computation occurs in the proofs.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open scoped BigOperators

/-- Exact absolute coefficient row sums for the A11 entry. -/
def publishedCompensationRowSumA11 (m : Fin 300) : ℚ :=
  ![publishedCompensationRowBlockA11_0, publishedCompensationRowBlockA11_1,
    publishedCompensationRowBlockA11_2, publishedCompensationRowBlockA11_3,
    publishedCompensationRowBlockA11_4, publishedCompensationRowBlockA11_5,
    publishedCompensationRowBlockA11_6, publishedCompensationRowBlockA11_7,
    publishedCompensationRowBlockA11_8, publishedCompensationRowBlockA11_9]
      ⟨m.val / 30, by have := m.isLt; omega⟩ ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩

-- Reindex the checked rows without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient
  publishedCompensationRowBlockA11_0
  publishedCompensationRowBlockA11_1
  publishedCompensationRowBlockA11_2
  publishedCompensationRowBlockA11_3
  publishedCompensationRowBlockA11_4
  publishedCompensationRowBlockA11_5
  publishedCompensationRowBlockA11_6
  publishedCompensationRowBlockA11_7
  publishedCompensationRowBlockA11_8
  publishedCompensationRowBlockA11_9

/-- Every A11 row sum agrees exactly with the full decoded source row. -/
theorem publishedCompensation_row_sum_A11 (m : Fin 300) :
    (∑ l : Fin 150, |publishedCompensationCoefficient 0 m l|) =
      publishedCompensationRowSumA11 m := by
  fin_cases_blocks m 30 publishedCompensation_row_sum_A11Block

end NavierStokes.SpectralProfile
