/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PressureIntegrability
public import PDE.Spaces.Sobolev.Calculus.IsolatedPoint
public import PDE.Spaces.Sobolev.GraphSpace.Representatives.FirstOrder
public import PDE.Fluid.Incompressible.LerayProjection
public import PDE.FDeriv.Operators
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Whole-space Sobolev pressure and its Leray projection

Local integrability and smoothness along almost every coordinate line identify
the pressure's classical derivative as its global weak derivative through the
origin. Finite pressure and gradient energy then give an `H¹` realization whose
gradient is annihilated by the Leray projection.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal Sobolev Topology

/-- The classical pressure partial derivative represents its global weak derivative. -/
theorem CandidateCoefficients.hasWeakDerivativeOn_cartesianPressure {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (i : Fin 3) :
    HasWeakDerivativeOn Set.univ [i] B.cartesianPressure
      (PDE.partialDeriv i B.cartesianPressure) := by
  apply hasWeakDerivativeOn_partialDeriv_of_contDiffAt_off_zero
    (n := 2) (fun x hx ↦ (B.contDiffAt_cartesianPressure hx).of_le (by simp))
  · exact ((B.memLp_two_cartesianPressure hscale).locallyIntegrable
      (by norm_num)).locallyIntegrableOn Set.univ
  · exact ((B.memLp_two_partialDeriv_cartesianPressure hscale i).locallyIntegrable
      (by norm_num)).locallyIntegrableOn Set.univ

/-- The pressure gradient has a whole-space `L²` representative. -/
theorem CandidateCoefficients.memLp_two_gradient_cartesianPressure {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    MemLp (gradient B.cartesianPressure) 2 (domainMeasure 3 Set.univ) := by
  apply memLp_piLp_iff.mpr
  intro i
  simpa only [gradient_apply_eq_partialDeriv, domainMeasure, Measure.restrict_univ] using
    B.memLp_two_partialDeriv_cartesianPressure hscale i

end NavierStokes.SpectralProfile
