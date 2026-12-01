/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA13Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA13Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA13Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA13Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA13Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA13Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA13Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA13Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA13Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA13Block9
import CAS.Numerics.BinaryGridShards

/-!
# Exact integer-grid compensation coefficients: A13

Ten independently checked thirty-row shards cover the complete source array.
The aggregate retains the original 300-by-150 indexing and supplies exact
point intervals for signed, cancellation-preserving spectral evaluation.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open FloatLib.Numerics FloatLib.Numerics.Interval

/-- The exact source numerator reconstructed from ten thirty-row shards. -/
def publishedCompensationGridNumeratorA13 (m : Fin 300) (l : Fin 150) : Int :=
  ![publishedCompensationGridNumeratorA13Block0,
    publishedCompensationGridNumeratorA13Block1,
    publishedCompensationGridNumeratorA13Block2,
    publishedCompensationGridNumeratorA13Block3,
    publishedCompensationGridNumeratorA13Block4,
    publishedCompensationGridNumeratorA13Block5,
    publishedCompensationGridNumeratorA13Block6,
    publishedCompensationGridNumeratorA13Block7,
    publishedCompensationGridNumeratorA13Block8,
    publishedCompensationGridNumeratorA13Block9] ⟨m.val / 30, by have := m.isLt; omega⟩
      ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩ l

-- Reindex the checked data without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient BinaryGrid.toRat
  publishedCompensationGridNumeratorA13Block0
  publishedCompensationGridNumeratorA13Block1
  publishedCompensationGridNumeratorA13Block2
  publishedCompensationGridNumeratorA13Block3
  publishedCompensationGridNumeratorA13Block4
  publishedCompensationGridNumeratorA13Block5
  publishedCompensationGridNumeratorA13Block6
  publishedCompensationGridNumeratorA13Block7
  publishedCompensationGridNumeratorA13Block8
  publishedCompensationGridNumeratorA13Block9

/-- Every exact numerator agrees with its original decoded source coefficient. -/
theorem publishedCompensation_grid_coefficient_A13 (m : Fin 300) (l : Fin 150) :
    publishedCompensationCoefficient 2 m l =
      BinaryGrid.toRat 128 (publishedCompensationGridNumeratorA13 m l) := by
  fin_cases_blocks m 30 publishedCompensation_grid_coefficient_A13Block l

end NavierStokes.SpectralProfile
