/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA12Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA12Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA12Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA12Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA12Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA12Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA12Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA12Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA12Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA12Block9
import CAS.Numerics.BinaryGridShards

/-!
# Exact integer-grid compensation coefficients: A12

Ten independently checked thirty-row shards cover the complete source array.
The aggregate retains the original 300-by-150 indexing and supplies exact
point intervals for signed, cancellation-preserving spectral evaluation.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open FloatLib.Numerics FloatLib.Numerics.Interval

/-- The exact source numerator reconstructed from ten thirty-row shards. -/
def publishedCompensationGridNumeratorA12 (m : Fin 300) (l : Fin 150) : Int :=
  ![publishedCompensationGridNumeratorA12Block0,
    publishedCompensationGridNumeratorA12Block1,
    publishedCompensationGridNumeratorA12Block2,
    publishedCompensationGridNumeratorA12Block3,
    publishedCompensationGridNumeratorA12Block4,
    publishedCompensationGridNumeratorA12Block5,
    publishedCompensationGridNumeratorA12Block6,
    publishedCompensationGridNumeratorA12Block7,
    publishedCompensationGridNumeratorA12Block8,
    publishedCompensationGridNumeratorA12Block9] ⟨m.val / 30, by have := m.isLt; omega⟩
      ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩ l

-- Reindex the checked data without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient BinaryGrid.toRat
  publishedCompensationGridNumeratorA12Block0
  publishedCompensationGridNumeratorA12Block1
  publishedCompensationGridNumeratorA12Block2
  publishedCompensationGridNumeratorA12Block3
  publishedCompensationGridNumeratorA12Block4
  publishedCompensationGridNumeratorA12Block5
  publishedCompensationGridNumeratorA12Block6
  publishedCompensationGridNumeratorA12Block7
  publishedCompensationGridNumeratorA12Block8
  publishedCompensationGridNumeratorA12Block9

/-- Every exact numerator agrees with its original decoded source coefficient. -/
theorem publishedCompensation_grid_coefficient_A12 (m : Fin 300) (l : Fin 150) :
    publishedCompensationCoefficient 1 m l =
      BinaryGrid.toRat 128 (publishedCompensationGridNumeratorA12 m l) := by
  fin_cases_blocks m 30 publishedCompensation_grid_coefficient_A12Block l

end NavierStokes.SpectralProfile
