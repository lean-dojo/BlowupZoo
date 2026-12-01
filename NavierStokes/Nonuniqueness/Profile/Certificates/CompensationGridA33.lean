/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA33Block0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA33Block1
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA33Block2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA33Block3
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA33Block4
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA33Block5
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA33Block6
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA33Block7
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA33Block8
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA33Block9
import CAS.Numerics.BinaryGridShards

/-!
# Exact integer-grid compensation coefficients: A33

Ten independently checked thirty-row shards cover the complete source array.
The aggregate retains the original 300-by-150 indexing and supplies exact
point intervals for signed, cancellation-preserving spectral evaluation.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open FloatLib.Numerics FloatLib.Numerics.Interval

/-- The exact source numerator reconstructed from ten thirty-row shards. -/
def publishedCompensationGridNumeratorA33 (m : Fin 300) (l : Fin 150) : Int :=
  ![publishedCompensationGridNumeratorA33Block0,
    publishedCompensationGridNumeratorA33Block1,
    publishedCompensationGridNumeratorA33Block2,
    publishedCompensationGridNumeratorA33Block3,
    publishedCompensationGridNumeratorA33Block4,
    publishedCompensationGridNumeratorA33Block5,
    publishedCompensationGridNumeratorA33Block6,
    publishedCompensationGridNumeratorA33Block7,
    publishedCompensationGridNumeratorA33Block8,
    publishedCompensationGridNumeratorA33Block9] ⟨m.val / 30, by have := m.isLt; omega⟩
      ⟨m.val % 30, Nat.mod_lt _ (by decide)⟩ l

-- Reindex the checked data without normalizing coefficient values during elaboration.
attribute [local irreducible] publishedCompensationCoefficient BinaryGrid.toRat
  publishedCompensationGridNumeratorA33Block0
  publishedCompensationGridNumeratorA33Block1
  publishedCompensationGridNumeratorA33Block2
  publishedCompensationGridNumeratorA33Block3
  publishedCompensationGridNumeratorA33Block4
  publishedCompensationGridNumeratorA33Block5
  publishedCompensationGridNumeratorA33Block6
  publishedCompensationGridNumeratorA33Block7
  publishedCompensationGridNumeratorA33Block8
  publishedCompensationGridNumeratorA33Block9

/-- Every exact numerator agrees with its original decoded source coefficient. -/
theorem publishedCompensation_grid_coefficient_A33 (m : Fin 300) (l : Fin 150) :
    publishedCompensationCoefficient 5 m l =
      BinaryGrid.toRat 128 (publishedCompensationGridNumeratorA33 m l) := by
  fin_cases_blocks m 30 publishedCompensation_grid_coefficient_A33Block l

end NavierStokes.SpectralProfile
