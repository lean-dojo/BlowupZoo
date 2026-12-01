/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA22Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA22Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA22Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA22Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA22Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA22Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA22Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA22Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA22Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA22Block9
import CAS.Numerics.BinaryGridShards

/-!
# Exact integer-grid compensation coefficients: A22

Ten independently checked thirty-row shards cover the complete source array.
The aggregate retains the original 300-by-150 indexing and supplies exact
point intervals for signed, cancellation-preserving spectral evaluation.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open FloatLib.Numerics FloatLib.Numerics.Interval

/-- The exact source numerator reconstructed from ten thirty-row shards. -/
def publishedCompensationGridNumeratorA22 (m : Fin 300) (l : Fin 150) : Int :=
  ![publishedCompensationGridNumeratorA22Block0,
    publishedCompensationGridNumeratorA22Block1,
    publishedCompensationGridNumeratorA22Block2,
    publishedCompensationGridNumeratorA22Block3,
    publishedCompensationGridNumeratorA22Block4,
    publishedCompensationGridNumeratorA22Block5,
    publishedCompensationGridNumeratorA22Block6,
    publishedCompensationGridNumeratorA22Block7,
    publishedCompensationGridNumeratorA22Block8,
    publishedCompensationGridNumeratorA22Block9] ⟨m.val / 30, by have := m.isLt; omega⟩
      ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩ l

-- Reindex the checked data without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient BinaryGrid.toRat
  publishedCompensationGridNumeratorA22Block0
  publishedCompensationGridNumeratorA22Block1
  publishedCompensationGridNumeratorA22Block2
  publishedCompensationGridNumeratorA22Block3
  publishedCompensationGridNumeratorA22Block4
  publishedCompensationGridNumeratorA22Block5
  publishedCompensationGridNumeratorA22Block6
  publishedCompensationGridNumeratorA22Block7
  publishedCompensationGridNumeratorA22Block8
  publishedCompensationGridNumeratorA22Block9

/-- Every exact numerator agrees with its original decoded source coefficient. -/
theorem publishedCompensation_grid_coefficient_A22 (m : Fin 300) (l : Fin 150) :
    publishedCompensationCoefficient 3 m l =
      BinaryGrid.toRat 128 (publishedCompensationGridNumeratorA22 m l) := by
  fin_cases_blocks m 30 publishedCompensation_grid_coefficient_A22Block l

end NavierStokes.SpectralProfile
