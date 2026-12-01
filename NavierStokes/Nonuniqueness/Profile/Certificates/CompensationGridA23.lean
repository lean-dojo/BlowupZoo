/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA23Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA23Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA23Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA23Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA23Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA23Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA23Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA23Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA23Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA23Block9
import CAS.Numerics.BinaryGridShards

/-!
# Exact integer-grid compensation coefficients: A23

Ten independently checked thirty-row shards cover the complete source array.
The aggregate retains the original 300-by-150 indexing and supplies exact
point intervals for signed, cancellation-preserving spectral evaluation.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open FloatLib.Numerics FloatLib.Numerics.Interval

/-- The exact source numerator reconstructed from ten thirty-row shards. -/
def publishedCompensationGridNumeratorA23 (m : Fin 300) (l : Fin 150) : Int :=
  ![publishedCompensationGridNumeratorA23Block0,
    publishedCompensationGridNumeratorA23Block1,
    publishedCompensationGridNumeratorA23Block2,
    publishedCompensationGridNumeratorA23Block3,
    publishedCompensationGridNumeratorA23Block4,
    publishedCompensationGridNumeratorA23Block5,
    publishedCompensationGridNumeratorA23Block6,
    publishedCompensationGridNumeratorA23Block7,
    publishedCompensationGridNumeratorA23Block8,
    publishedCompensationGridNumeratorA23Block9] ⟨m.val / 30, by have := m.isLt; omega⟩
      ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩ l

-- Reindex the checked data without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient BinaryGrid.toRat
  publishedCompensationGridNumeratorA23Block0
  publishedCompensationGridNumeratorA23Block1
  publishedCompensationGridNumeratorA23Block2
  publishedCompensationGridNumeratorA23Block3
  publishedCompensationGridNumeratorA23Block4
  publishedCompensationGridNumeratorA23Block5
  publishedCompensationGridNumeratorA23Block6
  publishedCompensationGridNumeratorA23Block7
  publishedCompensationGridNumeratorA23Block8
  publishedCompensationGridNumeratorA23Block9

/-- Every exact numerator agrees with its original decoded source coefficient. -/
theorem publishedCompensation_grid_coefficient_A23 (m : Fin 300) (l : Fin 150) :
    publishedCompensationCoefficient 4 m l =
      BinaryGrid.toRat 128 (publishedCompensationGridNumeratorA23 m l) := by
  fin_cases_blocks m 30 publishedCompensation_grid_coefficient_A23Block l

end NavierStokes.SpectralProfile
