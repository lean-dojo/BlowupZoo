/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA11Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA11Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA11Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA11Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA11Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA11Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA11Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA11Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA11Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA11Block9
import CAS.Numerics.BinaryGridShards

/-!
# Exact integer-grid compensation coefficients: A11

Ten independently checked thirty-row shards cover the complete source array.
The aggregate retains the original 300-by-150 indexing and supplies exact
point intervals for signed, cancellation-preserving spectral evaluation.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open FloatLib.Numerics FloatLib.Numerics.Interval

/-- The exact source numerator reconstructed from ten thirty-row shards. -/
def publishedCompensationGridNumeratorA11 (m : Fin 300) (l : Fin 150) : Int :=
  ![publishedCompensationGridNumeratorA11Block0,
    publishedCompensationGridNumeratorA11Block1,
    publishedCompensationGridNumeratorA11Block2,
    publishedCompensationGridNumeratorA11Block3,
    publishedCompensationGridNumeratorA11Block4,
    publishedCompensationGridNumeratorA11Block5,
    publishedCompensationGridNumeratorA11Block6,
    publishedCompensationGridNumeratorA11Block7,
    publishedCompensationGridNumeratorA11Block8,
    publishedCompensationGridNumeratorA11Block9] ⟨m.val / 30, by have := m.isLt; omega⟩
      ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩ l

-- Reindex the checked data without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient BinaryGrid.toRat
  publishedCompensationGridNumeratorA11Block0
  publishedCompensationGridNumeratorA11Block1
  publishedCompensationGridNumeratorA11Block2
  publishedCompensationGridNumeratorA11Block3
  publishedCompensationGridNumeratorA11Block4
  publishedCompensationGridNumeratorA11Block5
  publishedCompensationGridNumeratorA11Block6
  publishedCompensationGridNumeratorA11Block7
  publishedCompensationGridNumeratorA11Block8
  publishedCompensationGridNumeratorA11Block9

/-- Every exact numerator agrees with its original decoded source coefficient. -/
theorem publishedCompensation_grid_coefficient_A11 (m : Fin 300) (l : Fin 150) :
    publishedCompensationCoefficient 0 m l =
      BinaryGrid.toRat 128 (publishedCompensationGridNumeratorA11 m l) := by
  fin_cases_blocks m 30 publishedCompensation_grid_coefficient_A11Block l

end NavierStokes.SpectralProfile
