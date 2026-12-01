/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Candidate
public import NavierStokes.Nonuniqueness.Profile.PressureSobolev

/-!
# Stored pressure of decaying finite-rank fields

Boundary index three stores the pressure in the profile's basis: odd radial cosines
`cos((2m+1)β)` with the compactification factor `cos β`, and even angular cosines. The profile
pressure theory therefore applies to the coefficient arrays that keep the pressure and scale and
set the velocity arrays to zero. The Cartesian pressure is smooth off the origin, has
inverse-square decay and finite energy, and its classical gradient is a global weak gradient in
`L²`, so it has an H¹ realization whose gradient the Leray projection annihilates. The stored
pressure is `-π` for the pressure `π` in the sign of Assumption 1, as `PressureConvention.lean`
records for the profile.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

namespace DecayingCoefficients

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-- Profile-layout coefficient arrays carrying the scale and pressure of `B`, with zero
velocity arrays. Both layouts store the pressure in the same basis. -/
def pressureCoefficients : SpectralProfile.CandidateCoefficients M L where
  scale := B.scale
  radial := 0
  storedPolar := 0
  swirl := 0
  pressure := B.pressure

/-- The Cartesian stored pressure, `-π` for the pressure `π` in the sign of Assumption 1. -/
def cartesianPressure (x : ℝ^3) : ℝ := B.pressureCoefficients.cartesianPressure x

/-- The pressure has finite whole-space energy. -/
theorem memLp_two_cartesianPressure (hscale : 0 < B.scale) :
    MemLp B.cartesianPressure 2 volume :=
  B.pressureCoefficients.memLp_two_cartesianPressure hscale

/-- The pressure is smooth away from the origin, including on the symmetry axis. -/
theorem contDiffAt_cartesianPressure {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) B.cartesianPressure x :=
  B.pressureCoefficients.contDiffAt_cartesianPressure hx

/-- Each pressure partial derivative has finite whole-space energy. -/
theorem memLp_two_partialDeriv_cartesianPressure (hscale : 0 < B.scale) (i : Fin 3) :
    MemLp (PDE.partialDeriv i B.cartesianPressure) 2 volume :=
  B.pressureCoefficients.memLp_two_partialDeriv_cartesianPressure hscale i

/-- The classical pressure partial derivative represents its global weak derivative. -/
theorem hasWeakDerivativeOn_cartesianPressure (hscale : 0 < B.scale) (i : Fin 3) :
    HasWeakDerivativeOn Set.univ [i] B.cartesianPressure
      (PDE.partialDeriv i B.cartesianPressure) :=
  B.pressureCoefficients.hasWeakDerivativeOn_cartesianPressure hscale i

/-- The pressure gradient has a whole-space `L²` representative. -/
theorem memLp_two_gradient_cartesianPressure (hscale : 0 < B.scale) :
    MemLp (gradient B.cartesianPressure) 2 (domainMeasure 3 Set.univ) :=
  B.pressureCoefficients.memLp_two_gradient_cartesianPressure hscale

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
