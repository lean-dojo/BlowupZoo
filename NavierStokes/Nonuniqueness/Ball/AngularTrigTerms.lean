/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.ModeIntegrals
public import NavierStokes.Nonuniqueness.Ball.ZonalCosineSeries
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigTerms
public import CAS.Continuum.Interval.Rational.Arithmetic

/-!
# The angular modes of the compensation pairing in the trigonometric basis

The angular mode `n` of a stored entry of the compensation matrix is a single term of a sparse
trigonometric sum (`compensationModeTerm`, `compensationAngularMode_eq_term`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open Real
open PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile
open CAS.Continuum

/-- The angular mode `n` of the stored entry `slot` as one term. -/
def compensationModeTerm (slot : Fin 6) (n : ℕ) : TrigTerm :=
  ![⟨1, 2 * n, false⟩, ⟨1, 2 * n + 2, true⟩, ⟨1, 2 * n + 1, true⟩, ⟨1, 2 * n, false⟩,
    ⟨1, 2 * n + 2, true⟩, ⟨1, 2 * n, false⟩] slot

/-- Each compensation angular mode is the evaluation of its corresponding unit-coefficient
trigonometric term. -/
theorem compensationAngularMode_eq_term (slot : Fin 6) (n : ℕ) (θ : ℝ) :
    compensationAngularMode slot n θ = (compensationModeTerm slot n).eval θ := by
  fin_cases slot <;>
    simp [compensationAngularMode, compensationModeTerm, TrigTerm.eval]

end NavierStokes.Nonuniqueness.Ball
