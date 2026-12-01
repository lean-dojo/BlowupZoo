/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.Integrability
public import CAS.Continuum.Interval.Rational.FiniteSum
public import CAS.Continuum.Quadrature.CellRange

/-!
# Curvature ranges over evaluation cells

For a panel separated from the evaluation cell, integrate the product of the
polynomial range and the logarithm range. This avoids subtracting two large,
dependent primitive ranges. Panels meeting the cell retain the continuous
logarithmic primitive enclosure, including its singular endpoint cases.

The reflected second-jet sum controls the derivative of the principal value.
Its support slope term must still be added before dividing by π.
-/

@[expose] public section

open MeasureTheory Set PDE.Analysis CAS.Continuum
open RationalInterval
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- The exact rational integration interval of a paper panel. -/
def referencePanelCell (i : Fin 8000) : RationalInterval where
  lo := panelLeftQ i
  hi := panelRightQ i
  hle := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [panelLeftQ_cast, panelRightQ_cast]
    exact (referenceMesh.panelLeft_lt_panelRight i).le

end DeGregorio.Certificates.Residual
