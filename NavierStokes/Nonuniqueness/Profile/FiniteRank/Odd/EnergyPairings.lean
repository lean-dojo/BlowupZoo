/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.SobolevRegularity
public import PDE.Fluid.NavierStokes.Selfsimilar.PairingIntegrals

/-!
# Energy pairings of the odd finite-rank fields

For odd finite-rank fields `B`, `B'` with positive scales the mass pairing and the gradient
pairing of their elements `velocityH1` of `H¹(ℝ³)³` are the integrals `∫ B·B'` and
`∫ Σᵢⱼ ∂ⱼBᵢ ∂ⱼB'ᵢ` of the Cartesian fields and their classical partial derivatives, and the
squared norm is the kinetic energy plus the gradient energy. With the energy weight `c` these
are the entries `gradientForm + c · massForm` of the energy Gram matrix of the fields.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory
open scoped RealInnerProductSpace SobolevSpace.WholeSpaceHilbert

namespace OddCoefficients

variable {M L M' L' : ℕ} (B : OddCoefficients M L) (B' : OddCoefficients M' L')
  (hscale : 0 < B.scale) (hscale' : 0 < B'.scale)

/-- The mass pairing of two odd fields is the integral of the inner product of the fields. -/
theorem massPairing_velocityH1 :
    Stationary.massPairing (B.velocityH1 hscale) (B'.velocityH1 hscale') =
      ∫ x, ⟪B.cartesianVelocity x, B'.cartesianVelocity x⟫ :=
  Selfsimilar.massPairing_eq_integral_of_ae (B.representative_velocityH1 hscale)
    (B'.representative_velocityH1 hscale')

/-- The gradient pairing of two odd fields is the integral of the Frobenius product of their
classical derivatives. -/
theorem gradientForm_velocityH1 :
    Selfsimilar.gradientForm (B.velocityH1 hscale) (B'.velocityH1 hscale') =
      ∫ x, ∑ i, ∑ j, PDE.partialDeriv j (fun y ↦ B.cartesianVelocity y i) x *
        PDE.partialDeriv j (fun y ↦ B'.cartesianVelocity y i) x :=
  Selfsimilar.gradientForm_eq_integral_of_ae (B.gradientCLM_velocityH1_ae hscale)
    (B'.gradientCLM_velocityH1_ae hscale')

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
